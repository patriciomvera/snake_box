import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
def prevDec (w : Nat) : Nat := (List.range 42).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x420104040c10204040ff03ac0e803700db03680d603540d403400cf03380c803140b702c00af02b80a702980a502880a1028009f026809502500930248091024008a022008701b4059015c056014804b0128049011c046011004100fc03b00bc02e00b002b006c01a00640180058014 else 0x7681cd072c1c907201c707181bf06f41b906c01ae06a01a6069419a0660197065819506501930648191063818d063018b06081810590163058415e057415c055c14d04ec13a04e413804dc13504d013104c012f04b812d04b012a04a4127049812504901220474110043410b0428109) else (if page < 3 then 0xa602960a542930a3427009bc26e09b026a09a426809902630988260097c25e097425b096825909502530948250093823f08e423808dc23508c823108a4225087421c086c2180858211083820d082c20a080c20208041ff07f81fc07e41f807d81f307b81ed07b01eb07a81e8078c1e0 else 0xdb436b0d443500d3834d0d003330cc83310ca03270c983250c903130c143030c083010c002fd0bf02fb0be82f90bdc2f40bc82f00bac2e50b842dc0b502d10b3c2cd0b2c2c90b182c00af82bb0ae42b40acc2b20ac42b00abc2ae0ab42aa0aa02a70a982a40a8c2a10a8029f0a7829d)) else (if page < 6 then (if page < 5 then 0x11d847511d047311c8466118c45b1168459114844c112844810e843810cc42f10ac41e107041b105840d103040b102840910203fb0fe43f80fdc3f60fd03f00fac3e50f883e10f783dc0f383c80ee43b70ed83b40ecc3b00ebc3ac0eac3aa0e7439c0e683990e5038a0e243880e1c386 else 0x153854d1528546150454014fc53e14f453c14ec53a14e453814dc5231484520147851d1460517143c50c14284ee13b44ec13ac4ea13a44e8139c4e413884d8132c4c913084bc12e84b812d84b512cc4b212a84a812984a0126849812584941224488120c47e11f447c11ec47a11e4478) else (if page < 7 then 0x18c062f18b862d18ac62a18a4628189c625188c621186460e183460117f45fc17ec5f317c85ee17a85e517905e217445d0171c5c216ec5b416cc5b216c45af16b85ad16b05aa16a45a8169c5a3168059f1650590163c584160457e15f457815cc56a159c5651590561158055f157855d else (if page < 8 then 0x1cc87271c907221c8471e1c7071b1c647181c5c7141c4c7121c4470d1c3070a1c247081c1c6f01bbc6ee1bb46e91ba06e51b486cc1b006bf1af86bd1ae86b91ae06b71ad06b21ac46b01aac6a81a9c6951a4868e1a2468319f067319bc66e19a06671994664198c662198463318c8631 else 0x1f4c7d21f447d01f3c7ce1f347cc1f2c7ca1f247c71f187c51f107c31f047bd1ef07bb1ee87b91ec07a91e5c7961e547941e4c7901e3c78e1e3478c1e2c78a1e207861e0c77f1df877d1df07721dc076f1d9c7641d8475f1d587551d3074b1d107431d087411cfc73e1cf47381cd0733)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x22d88ac22ac8aa22a48a82264898225c895224488b221088322088812188861217c8572158848211884520dc83520d082b20a8828209c8262094824208c8222084820207c819204080920188041ff87fb1fe07f61fd07f21fc07ed1fac7ea1f987dd1f707db1f687d81f5c7d61f547d4 else 0x26d89b526c09a5267897c25ec97a25d897325c4970259896525909602578958254094f253493e24f492f24b892d24b092b24a891d247091b246891924609162454914244c91223e88f923e08ee23ac8e923a08e423888e123808da235c8d4234c8d0233c8ce23308cb22f48bc22ec8ba) else (if page < 12 then 0x2960a512940a4d2904a4028eca3a28e0a3728d4a3328c8a3128c0a2f28b8a2c28aca2a28a4a28289ca22287ca1e2874a1c2848a11283ca0e2834a0c2828a092820a0728189fe27b49eb278c9e227849e027789dd27709db27649d8275c9d627549d427489d0273c9cd270c9c226f89b9 else 0x2c6cb152c4cb102c38b0b2c24b052c0caff2bf4af82bd8af32bc4ac52b0cabd2aeca8f2a38a8d2a30a8b2a28a872a18a852a10a832a08a8029fca7e29f4a7c29eca7929dca7629d0a7329c8a7129c0a6f29b8a6d29b0a6b29a8a6929a0a662990a632988a612980a5e2970a5b2968a59)) else (if page < 15 then (if page < 14 then 0x3bccef23bb8eec3ba4ee73b8cedf3b70eda3b5ced535d0d7335c8d6e3594d64358cd5f3578d59355cd543548d4f3534d49351cd443508d3f34f4d3a34e0d053410d0333fccf633d4cf033bcceb33a4ce63390cde336ccd93358cd43344ccf3294ca32cc4b302cbcb2b2c88b212c80b1c else 0x3f40fcf3f38fca3f24fc53f0cfc03ef8fb13eb4fa43e8cfa23e78f9d3e60f963e48f903e38f7f3df8f7d3de4f703dbcf6e3da8f693d8cf613d74f5b3d60f563d4cf513d10f433d08f3e3cd4f343cccf2f3cb8f2a3ca0f253c8cf203c78f1b3c64f163c50f083c1cf063c08ef93be0ef7) else (if page < 16 then 0x50694185055410503540c502d40a5025408501d40650154044ff13fb4fe93f64fd53f34fc93f14fb53ec4f9d0a14281087421908541e507841dd058415d05641290494121044410d04240f9028409d0264065018405d0124015004400cfff3fd8ff53fd0ff03fbcfeb3fa4fdf3f78fd9 else (if page < 17 then 0x527d49e527549c526d49a522d48a5225488520147f51f947d51b546c51ad46951a1467519946551914635189461517d45c516d45a5161457515945551514535149451514144f513944d510143d50f143a50e543850dd43650d543450cd43250c542f50b942c50ad42a508541e507541c else 0x56ed5ad56955a356895a1568159f566559755e9569557d543550954054e153554cd52a548d518543d50e54114f453cd4f253ad4e953914e353854e053694d653354cc532d4c953214c753154c4530d4c253054c052fd4be52f54bc52ed4ba52e54b852d54b352c94b052bd4ae52b54a1))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x5cc57305cb572c5c8971f5c6d7105c3d7065bf96f95bb56ea5b616d75b496cc5b296c85b0d6be5add6b55ac16af5ab16a85a5d6965a4168b5a1167b59e567659cd66f59b5669599d6655989660597965258e9639586d60d58155ff57bd5ee57a95e657895dd57655d357295c157015bd else 0x61f987161a18666185860617585c616d85a6159854614584f613984d61318486119842610583c60818145ff57f75fd17f35fc97ef5f857dd5f297c85f1d7c65f0d7bf5ee97b45ec17ac5ea57995e617945e3578c5e257835e057805dd97745db17655d7d75c5d5174f5d357475d0973a) else (if page < 21 then 0x6821a0668119fe67ed9f967d99f567c59e8679d9e0675d9d667519d0673d9cd67099c167019bb66c19a7667999d6651991660597e65e597465bd96c65a596265799586511935649991a643d90664158f663c18ef63a98e863758d663558c963198c062fd8ba62e18a5629189f6271885 else 0x6d35b4c6cddb356cd1b296c9db1a6c61b056ba9ae96b99ae56b8dae26b75adc6b6dada6b65ad86b51ad36b25ac56a95aa26a6da886a09a7d69e5a7869dda7669bda5d6971a5a695da50693da4e6925a436909a3568d1a2e68ada2a68a1a216881a1b6869a19685da156851a116841a0f)) else (if page < 24 then (if page < 23 then 0x7121c437109c3e70f5c3870c9c2b709dc24708dc227081c1f7069c197061c177059c12703dc0d7031c017001bf96fe1bf76fd9bf56fd1bf26f91be36f89be16f81bdf6f5dbd06f39bcd6f21bc66f05bbd6ed9bb56ec1ba46e89b9e6e65b966e3db836df1b7b6de5b786da1b676d99b4e else 0x7619d84760dd7f75f5d7975e1d7675bdd627561d577559d52752dd49751dd427505d3974d5d3474cdd29748dd1d746dd177445d10743dd0a7415d0473c9ce87395cdf7359cd47339ccc7325cbe72f5cad72a9ca37289ca1727dc98725dc957251c897209c7871cdc6f71a9c5e7165c4d) else (if page < 25 then 0x7b95ee37b85edc7b65ed77b4dec97b21ec77b15ec47b0dec17b01ebf7aedea57a81e8479fde7879d9e6e79b1e687999e637939e4c7911e417901e3778d9e3478c9e2f7899e257885e1c7865e167851e117829e097821e077819e0477eddf277b9dc976e5db176c1dae76b1da87671d9b else (if page < 26 then 0x802a0088005ff77fc1fed7fb1feb7f79fdd7f71fdb7f65fd87f51fd07f3dfcb7f25fc87f15fc47f09faa7ea1fa77e81f9d7e31f7e7df1f687d91f627d85f5e7d59f547d4df517d31f487d09f417cf5f2a7ca5f257c85f1f7c69f187c39f0d7c31f0a7c25f087bedef97be1ef77bd9ee6 else 0x860e181860217f85f617c85e6178859215e850213c84be12a84a6128849e126848e11183ee0f283b60e2837e0d6830e0bc82ee0ba82de0b482b60aa82a20a6828609e825e088820607a81ba066818e05a8162057815a054813e03b80ea03880ca03180be028809201d8052011804200b)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0x8b322c18afa2bd8ae62b58abe2a58a7a29c8a562938a4228b8a2a2898a1628189f227989be26e89aa269898225f89762568952253894a251892a2498892216884a20d8832209881620288021ff87fa1fd87f21fb87ca1ec87961dd876a1d5874e1d287461cd87121ad868e19f864218c else 0x93de4f1939e4e6938e4ce93264c7927e48091ae459911a410900e3dd8e9e3a68e5a3948e3638c8e2237f8de23748dce3728dc636b8daa3698da23668d923608d7e3538d3a34c8d2e3488d1a3438d0633d8cf23318cbe32c8ca63288c263068c163038c022fb8b9e2e38b822df8b722d6) else (if page < 30 then 0x9ad26ad9ab26aa9aa66a2997265b996a655995265398fa61697f25f897d65ec97a25db976a5d997625d7975a5d5974e5cf97265c596b65ab96965a0965258f95fa57c95b655d954e54f951e53c94e652f94ae528949e523948a5219482518944e511943e50c942e50a942650494064ff else 0x9eda7b09eb67a99ea27a69e8a79f9e6a7949e4278e9e3678a9e267879e067749d9675c9d667559d527539cee7389cda7359cce7329cc672b9c6e71a9c667189c567139c4a70a9c0a6fd9bf26f59bd26f09b966e19b826da9b4a6d19b426cf9b366cc9b2e6c69b166c49b0e6bf9ade6b6)) else (if page < 33 then (if page < 32 then 0xa3528d3a3368cca30e8bfa2ea8b8a2d68b3a2ca8afa2b28a8a29e8a5a28e8a2a28689ba25a894a24e892a1ba83fa0ea833a0c282da0b2828a08e8229ff27fa9fde7f69fd27f39fb67e69f867df9f7a7d99f627d79f567d49f4e7d19f3a7cd9f2e7c99f1a7c59f127c29f027bf9ee27b7 else 0xa74e9d0a71e9c3a6f29bba6d69b3a6c29ada6b29aba69a9a5a67299ba662991a642984a5be96ca5ae965a58a961a58295da54a951a53e94ea532943a4fe93da4e2932a4c292fa4b692ca4ae92aa4a6921a46690da42e90aa426905a3fe8fca3de8f1a3c28eea3a28e2a37e8dea3728d8) else (if page < 34 then 0xb0aac20b06ebe4af4abd1af42bcfaf3abc4af0ebc2aefebbdaeeebbaaee6bb8aedabb4aecebb2aec6bb0ae92b68ad9ab4eabfeacaaaeaab1aaa6a99aa2aa81a9f2a78a9dea76a9caa6aa99aa5ea972a56a94ea52a93ea4aa926a3da8d6a30a8b6a2ba8a2a27a876a1ca842a0fa7969da else (if page < 35 then 0xb5e6d78b5ded76b5d2d73b5c6d70b5bed6cb5a6d67b59ad65b592d63b58ad61b57ed5bb56ad59b55ed56b556d54b54ad4fb536d4cb52ed4ab526d48b50ed42b506d3eb4f6d3cb4eed3ab4e2d36b4d6d30b4bed1bb446d10b43ed0db426cdfb1fac75b1b6c6cb186c60b152c37b0b6c2c else 0x2de7b6b2daab606d80b5fed7eb5f6d7a))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2249 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 9, refAt (2240+i.val)<11752 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2249) : refAt i<11752 := by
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
    · by_cases he27_31 : i<1984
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
          · have h := inPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 6698, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2249) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 6698, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 312366883333153569 41448128985239454 27374556029584570 141799953776574474) (.w4 142786301866479562 44687565155534210 229194450832917706 71745430690342)) (.seq (.w4 112529249127834382 315888631961555182 111678661084128010 314869287251939258) (.w4 90854735353284214 87195187191417834 123219079217354194 141656046653611338))) (.seq (.seq (.w4 53559301003453219 316457195702520810 123641493733180982 123360151722205054) (.w4 140393695844962250 109424851055873990 312376495469691222 30758161435004030)) (.seq (.w4 227221789494150098 152497300041961406 43137403966004618 160518293310473414) (.w4 315613444824564994 196549538247411074 141655690191905450 123924677929508339)))) (.seq (.seq (.seq (.w4 54822372551528714 174312955228523794 290272669662513786 269728080355991614) (.w4 43137403966004618 112526809781308558 160512619485273418 19923990361474306)) (.seq (.w4 11754919908680454 113514312926569234 302102551566552166 140535807717712559) (.w4 11752518860083142 113514312926569234 308893135379696742 141093646381154585))) (.seq (.seq (.w4 229054924501090310 109291466751148094 141409348187656134 310544159567188993) (.w4 114068625649375602 109987285732233150 256213450266679571 227790838569439154)) (.seq (.w4 263816753528904050 11761113167889258 49611341331768082 19923990361473510) (.seq (.w4 196549534246175942 141655690191905450 138423718734762919 275255393899056982) (.w4 92537692636125001 113510782384153370 178216583219186790 122656331092264970)))))) (.seq (.seq (.seq (.seq (.w4 300552643880095126 781957034614862 28643555898361254 152775429238489994) (.w4 233417438970577334 180223830953105758 44690167758655458 176980842653229114)) (.seq (.w4 52568606603286802 284924632214342038 141938084476822090 114212807700585802) (.w4 17100917050114922 71745430685058 315613444824572686 315885651254512678))) (.seq (.seq (.w4 111678661191865810 15948054591246266 43418775932436490 162910804830913738) (.w4 94087230875046690 89725829154542614 52990466919959134 123219895267296730)) (.seq (.w4 290984096854377950 140393695682830242 42998659315863494 111678661084119606) (.seq (.w4 140668496161345466 54083902436089918 52989333042306742 67344586895197954) (.w4 54820054255863478 117027445794344586 141655690200944470 87794227779411274))))) (.seq (.seq (.seq (.w4 115898195710378921 54820745779545734 181482835980256994 302101881523473254) (.w4 16824905296159307 308851809147749290 109989746748493754 251261027747176510)) (.seq (.w4 91840636557531982 102389677519734518 153901144625841626 295057735702746594) (.w4 308892821819170878 164452629332692477 196263961721245382 120261856741361334))) (.seq (.seq (.w4 109989922836647566 126312769988369231 88459045649845966 117447141338318358) (.w4 308852427659874082 290415163870092110 295057735680722550 154045949229729294)) (.seq (.w4 191166120219447574 212869220071180798 118299469054153506 308851920856485306) (.seq (.w4 100278482146235946 58197586486692550 295064878201505234 234823177376305434) (.w4 109989832617432086 17100036491773126 11751947599283118 39062467842614034))))))) (.seq (.seq (.seq (.seq (.seq (.w4 71745430684522 315613444824572686 111678661191865810 112247009874087866) (.w4 163859143353246382 122656438660436294 141655690193079730 133349644425404299)) (.seq (.w4 155594856207027718 142078778877222318 111678661084122206 54537088952635322) (.w4 202878348778447563 164461318014832106 55805113780214426 196540510328523870))) (.seq (.seq (.w4 140671442599742618 154045949229735998 94225661916025110 89721766156502474) (.w4 80855573916393866 313355572017957426 52145153114050490 32977320747016386)) (.seq (.w4 33041524884705738 133068998473356321 136026547146269178 263816744935296258) (.w4 284052776634622014 147142708607263434 154045949446260186 140671451167396118)))) (.seq (.seq (.seq (.w4 87794227613474878 52708111555825345 293511792320778006 33012280507441230) (.w4 355170187941906 43137365216795054 143064482350569998 141942619839859718)) (.seq (.w4 42998788190834582 42011151754789266 315885651254512678 39062467842608246) (.w4 71745430684522 315613444824572686 111678661191865810 302102551680323514))) (.seq (.seq (.w4 314903405372675095 62981922373963194 52710709979842174 291539311473139698) (.w4 142078778970283938 141655690191902162 41587947168534678 302097350334552314)) (.seq (.w4 165304866937938015 52147751352994422 88458208028597186 123219444294033290) (.seq (.w4 113510782526098622 34554478759578726 141940622550302738 67630540656058762) (.w4 87329314561399450 116466261053580023 63122380633481974 250024668654016126)))))) (.seq (.seq (.seq (.seq (.w4 141655690229516722 63376665476403350 132934883714599314 284088230346428182) (.w4 142078778970284126 111678661084122206 113087131105824698 31880389052506207)) (.seq (.w4 35261387496555750 42998659341683814 35396000173064758 314202363488535783) (.w4 93241465984324426 154608688729491066 291542433883427082 140670544953941322))) (.seq (.seq (.w4 58765603444853902 251150126156942694 284896759183118602 55948685938204990) (.w4 120264244834535658 136026547156356970 114217368953752834 108301863270941610)) (.seq (.w4 50742481238557926 143905342416552390 231308927718723590 109288180993694170) (.seq (.w4 109990683049922498 42011151752037574 161074414154351946 112238175174852950) (.w4 39062467852832670 71745430684522 315613444824572686 111678661191865810))))) (.seq (.seq (.seq (.w4 302102551680323514 226242670387036187 256076243208835006 45111263456724054) (.w4 315463688180400130 113514312926569226 312374906452773990 38211703455646571)) (.seq (.w4 30751169229161278 315744557318873774 196549534246175942 113509107347169962) (.w4 51018900932436651 113509107347169962 79871138290901675 137856641237846322))) (.seq (.seq (.w4 201188416575311214 51060574960033570 173607347762039169 139123704034036018) (.w4 137433930619883386 11893874818617182 141797892195814438 112242470044376394)) (.seq (.w4 40322417878959162 67348700390203786 83108469794997814 131387325472638746) (.seq (.w4 117449628183236474 290419269853843294 224975770811307962 141794091144381594) (.w4 113510782526099394 32738406 0 0))))))))
def a0 : List (Nat × Nat) := [(1238,9736106315884670608705156947755036),(1004,3345258798711667032259475736333594412340994054),(1955,62267058966295217252704262),(1747,93187490930208538355768138742223624439746962677664671695243253013873827119116),(234,490059780082391211528288822635593841639469),(2174,21376959426179502247332512326860791941331656310800),(623,305592202225084396633935090805230295921525339715285791269657326233661535379131410588941549575),(2071,37222805944971499160569989605955436568),(2218,69826572296223),(362,343038025955197602137683469548000966311960),(363,386140060781737552302569448260689210919784029683441688),(249,974581315899644010318103787258678571954787293421417067478152866184056941804863495)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 33850791317799909 302097659597882350 51161382184322023 243124313940365318) (.w4 38070583960079394 111678661084120146 151367792291418042 76069563916917015)) (.seq (.w4 85644222794370710 266347649008731602 123642137814831382 136308481681854274) (.w4 302096414172057530 89582484460970763 136870997862585490 291123159302608470))) (.seq (.seq (.w4 203861557153960202 112247675594020794 111678661084120122 52258425371168698) (.w4 173608387127348098 139404728039179798 117449628183235934 12175349716029218)) (.seq (.w4 144334250744941606 225957433020056538 151364240320954690 142078778826363090) (.w4 196541090080039594 35399801309957274 2182494106715111 295061552984984678)))) (.seq (.seq (.seq (.w4 86767889409710182 284924636517042370 111678291703568506 315648221288533910) (.w4 85081646516607089 99011887656407202 52432344501520906 55804366429167106)) (.seq (.w4 117590868211080638 111684828603158390 81702435071270218 31177439306031498) (.w4 243548820028065906 63972844285528450 136167666883170582 141654775305801510))) (.seq (.seq (.w4 315507483771477322 98732929420299669 105773227102639546 220466866859215266) (.w4 123786749483621702 114775164932525494 263816744910660358 302096414058680214)) (.seq (.w4 135603037782975239 141661909326957990 67774533758848090 201328733167624498) (.seq (.w4 62247127732261130 81700064243817462 183877276003798830 40185425667233210) (.w4 500602162184466 62982442012968090 100417806455347450 52427448242211982)))))) (.seq (.seq (.seq (.seq (.w4 280428329921749054 111262611850858762 210903177348845502 38072915970297786) (.w4 59850518801220690 136733034866875346 140393695678238026 153478919152537542)) (.seq (.w4 100418038390264106 288697410082899410 80011648100145102 183879530829909362) (.w4 263822057960179590 280421045522075914 288728962998706570 80855755255777602))) (.seq (.seq (.w4 123079076174435770 12177119394600538 62982442026339366 52707815254858158) (.w4 252978369149078670 153483115425243198 263816753498361934 38917340898596714)) (.seq (.w4 89305535432073610 220466978511724034 101406056982060478 122938381650300150) (.seq (.w4 263816744910655302 109008242727166346 78892366792821902 82827106626373066) (.w4 302101194357148774 160934909472445531 250023169655902358 250872821526895526))))) (.seq (.seq (.seq (.w4 51160029131770154 183314356136250638 210899822990663102 214423096437310546) (.w4 141655690191902162 30795545015815286 123219899527529901 214423096434951018)) (.seq (.w4 141655690191902162 241119441739648118 220470113932086174 103906811336919446) (.w4 158543922459773578 249043805497790574 94971839498226318 244535034603444813))) (.seq (.seq (.w4 220472635029263174 243550202974504394 63972844285528450 81702808680471998) (.w4 136167263174331630 214423096217898790 213716097428555498 112244583262657866)) (.seq (.w4 35118644094370842 42996383087269918 113510782313759802 302097354656124006) (.seq (.w4 81699785129494251 141656025220189422 54825426158591306 141661913622842638) (.w4 52145645691968842 145738112540936370 923583440166214 141655690133839250))))))) (.seq (.seq (.seq (.seq (.seq (.w4 315568662388084630 122938334573332730 141661909199687494 260860440434543706) (.w4 299561812162323026 52708605490438926 291123159302605298 12177187915239690)) (.seq (.w4 260723251877448742 35115903899996166 109283740102629406 312234168964681670) (.w4 38915077423432698 141655690191902162 35158406904089654 62320742322217041))) (.seq (.seq (.w4 123219448726885465 183916763956448678 117589734366973181 30756752631466234) (.w4 112247675594014746 111678661084120146 954313946763194 55804087301510329)) (.seq (.w4 137433930788701978 111675225056152842 112242470044376394 52145847800144266) (.seq (.w4 81706583872836574 122656868001058426 263675822761643814 244539144977318098) (.w4 230884490464396250 141938084318220186 38073873905032522 111678661084120146))))) (.seq (.seq (.seq (.w4 41026122566799290 112239218557781738 199217893025489290 244396083828035766) (.w4 296331661845012502 135885599235838234 141797157845929766 143623700181487554)) (.seq (.w4 111678661084120122 70301800727908282 95632727556819846 52990402456913386) (.w4 142078778989938142 299986175197421962 141655690252721598 284924640804543818))) (.seq (.seq (.w4 254212546303823766 7393131436770270 137152434332172626 141798476348459258) (.w4 141658718283829186 37507728240611314 256116263686440682 110268408558718613)) (.seq (.w4 244393622888846882 139409525540587826 39062467840511810 52567060431440842) (.seq (.w4 72269312237474 263816753528636390 35827219303698326 196541064381403122) (.w4 302097341743303834 136306746572178407 141658718164422198 178809420889490783)))))) (.seq (.seq (.seq (.seq (.w4 284927368256359526 195949803105095574 139406699452111806 128990132287377218) (.w4 61012336209501498 52145341880797386 284924649394079194 140393695682563174)) (.seq (.w4 123610515196153798 113090202145725910 142078783123558550 263816744935559446) (.w4 97045139483500938 295064465884647582 54960040101614638 117449628134869210))) (.seq (.seq (.w4 196547953524543326 181806869862222950 11618601648456757 7396674729870298) (.w4 38915077420679506 183875206014736671 142078783151475902 312235745114100843)) (.seq (.w4 55104337285975158 38919462774308890 141655690191902162 312229543391203226) (.seq (.w4 84909518225607714 52426305777507014 154039133301181066 81699793536749846) (.w4 136449150467902702 122656859421871906 256076148798071558 312234168964811810))))) (.seq (.seq (.seq (.w4 111678661084125034 302094090453585850 128146390274053227 214379318804286706) (.w4 263816629024787546 291119783458312458 89581019877150662 195739881182010338)) (.seq (.w4 195704593775927529 280421045477639710 251148781765855434 112247031373694854) (.w4 298719275972534666 30753209432084034 290420691504012618 79173394971035258))) (.seq (.seq (.w4 112245811415942618 260862936009384330 124204580948348330 52708605507865794) (.w4 140529115968248094 251154910870701522 146864253021790290 142077829569516650)) (.seq (.w4 196546338787499338 112242469951966362 299286615215546762 121671349106183630) (.seq (.w4 67770749770109194 128147060284101775 23436161385434930 110695646114679886) (.w4 24278640552122758 195695488295961470 41307717801675866 5973328462382))))))))
def a1 : List (Nat × Nat) := [(1605,822024830477232878635016626187),(2243,33400768359711573555784668459636834328),(2219,23386847538321519364608629826566356267536862117904),(1302,12857067688860596772475082230285238095481461878532337012301831),(1713,404099359559134753216389615474264289893017177398804604),(674,5999248949922739050851924456863680069488443516),(363,42540427809981385053311445703378305040),(2242,348491518001396062814247035657606346154042),(442,282589119717453),(6,12857055389234129364984423812944344948047619053212527006810128),(1873,105324043629142208982643572842243497208213450362123408140323225616),(277,46953594847833680895051651783873095670322524692496),(1270,5192923323902595610608255263244365),(343,348485369246868601681496582713513293070380),(1870,2854839787392763581932572027344151449476481068),(1819,23386457250773235118133431250900190898303715868688),(1291,2810220602312622446849702652793533704828084240),(1607,36875816576466388850548743),(2241,191580213463991219638589048052977159514274038672490512),(218,8113461549577304133484770585051152),(249,348469749235726764192969948354154336608272),(1315,8965406934970183857538752356499595),(1390,1129870397800117566872785275068472524232700501641395437649606250557467260357413600819453345610419034111646123823479308305)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 108299599749649849 232997777692760654 230605339165132250 85643385337745634) (.w4 52429003020635278 280428329921749054 312234168964681994 38915077423435762)) (.seq (.w4 12459603767266318 141655690191902162 104502976543826314 271416706753432470) (.w4 149397922892809674 88601849097161194 103796588542104338 153899774327850750))) (.seq (.seq (.w4 288130435765309722 87330560224857026 95358416805628626 142078778828589554) (.w4 302101194368422166 11049415436836863 183876855152712762 142643781940741594)) (.seq (.w4 140533346617723910 136167666850799038 109286798035848998 210904654931103686) (.seq (.w4 38915077423432698 113510782292003854 35119975628606566 224552334304253035) (.w4 154182692495233302 67203832375088350 263816744910657294 187993340682110886))))) (.seq (.seq (.seq (.w4 98727947469131513 199360620317052566 82826664130186066 139404727839957070) (.w4 178808574655926110 141660410430300066 298865585038237002 106188580401909702)) (.seq (.w4 153903183569068426 137434342944087354 263814524367213790 113510782476821162) (.w4 137119235164671078 141656480488169470 270431337148292426 153905448147424706))) (.seq (.seq (.w4 185888256967640758 185848077647548257 80580546516030902 60453088535447070) (.w4 52707793642790818 263816744910656734 109151450736824214 2470497669649847)) (.seq (.w4 142081759450563782 263816749233540198 67211716877323418 52567043451459342) (.seq (.w4 187960883604687042 142078778826232938 12462532838886518 35822073836012518) (.w4 141655690191902162 123781062965761131 230602135029222822 52855622169597710)))))) (.seq (.seq (.seq (.seq (.w4 79307990656681434 140393695682563174 52712250893373382 268037074429349254) (.w4 122937965027461346 207665201486958010 263815830110932890 268073044644009834)) (.seq (.w4 7390580239177153 139404255393816654 52569388367155010 248761690698620218) (.w4 142078778970278946 238063433809601194 143623768687968610 111678661084120058))) (.seq (.seq (.w4 198695368504184762 122654196645695385 195702742666515982 35822026588619106) (.w4 196541064381403122 35153510705335450 235385040664993985 48345816284338298)) (.seq (.w4 136308395777134134 11896640896306966 9366581762040202 35676955446019158) (.seq (.w4 48350592386270190 35827219285606738 196541064381403122 113931319812230298) (.w4 35361770376990722 11898839895311774 918565765746622 142078783225005142))))) (.seq (.seq (.seq (.w4 141655690191902162 109987822503661570 122936638016756591 263816744921402810) (.w4 152212006944806331 35395480500503914 247070633158837334 113510782571191626)) (.seq (.w4 113931379969690726 247101320533839874 290976619275687361 137434411593178014) (.w4 52565832125452126 109291355107695930 312230453816532298 141655690191902162))) (.seq (.seq (.w4 12462566181151114 111681195101064634 263288992241094586 312229452970008001) (.w4 141655690191902162 177261394376433091 86767889513779042 111677638904186314)) (.seq (.w4 142078778970279866 105911687211622794 137152597510791362 40322516775672734) (.seq (.w4 113082574049313818 315463443292428902 108161048571092418 142075970046073966) (.w4 210904654931103678 38915077423432698 141655690191902162 302094090483600550))))))) (.seq (.seq (.seq (.seq (.seq (.w4 78886594477983071 315469417554839414 48346658101726310 249039497698645431) (.w4 52146407057203394 153905237667415514 136449141870627090 141655690212478754)) (.seq (.w4 52536520208620874 195560476263908826 142078778915365638 35117480225219242) (.w4 238028529624615966 38073873647599970 227786990237557511 63968639542827434))) (.seq (.seq (.w4 117454314125461810 141937981234679674 196540995848183114 109146245208149146) (.w4 284924649394735494 195599143721439126 120371473993765849 266348224312057030)) (.seq (.w4 137434411673654710 196546338787497182 109146245208149146 284924649394735494) (.seq (.w4 178777531718242198 187959054026475794 38072915970299754 48344398978942034) (.w4 113510782471185158 94897988658072678 154039133272869826 116462764890198294))))) (.seq (.seq (.seq (.w4 135604729833262870 109149973267680358 67773409307694519 54819203829008818) (.w4 117453480797085074 916638491676482 315468816178025910 48346658187971638)) (.seq (.w4 113510782571191626 113930422191983718 48872569507742694 230886719485576530) (.w4 48352211660377230 312229543185419430 113089603861455242 48387731040575550))) (.seq (.seq (.w4 118012591097979177 204887817963509334 204846212547677033 91692966987735815) (.w4 153483858348150546 29491017239798535 204989999510914850 135745291136860234)) (.seq (.w4 136870954893119278 100417978348412234 70641735763410 186799568703527042) (.seq (.w4 205832607654287062 306983675522781450 196407976242382970 132790254889667670) (.w4 213711931287214066 137715388426424706 263812450026851578 58340372717049298)))))) (.seq (.seq (.seq (.seq (.w4 42722385487005538 220746752665780710 86203951539751114 97323329900579490) (.w4 113513608457684442 302094876432075918 194712744212463643 131947672620308466)) (.seq (.w4 201187841062408074 315468816133980186 109993371774162474 113510782571191626) (.w4 58340372717046886 48351885021219622 103796313713479578 73397510066735822))) (.seq (.seq (.w4 113091395993012626 315507483700566422 201188193312509773 115445661882716426) (.w4 153480495435290326 204993185180387010 918751617163578 951835762690274)) (.seq (.w4 111255529334705897 80719196674657346 920937744638266 187994783789159646) (.seq (.w4 290561287273127865 71712057667428178 135747584664606306 137011503421656634) (.w4 263815830153662258 153478717289074582 66500462609502510 151512463985675046))))) (.seq (.seq (.seq (.w4 68895336450298070 95351256916625610 73397501476276026 302101842854218130) (.w4 42435705162601695 3735292296368086 187958229277415874 48344420528497414)) (.seq (.w4 113087191301950466 70487070409918 493880451864706 36380651522819086) (.w4 212525933331114 51299886309639174 51589817999232178 141655690191902162))) (.seq (.seq (.w4 142078783161045218 109852212393648522 188378479063663798 108579352586813546) (.w4 151368775906690042 16121475465415822 225251464657175738 141797355418357982)) (.seq (.w4 116607604134680583 136978497651936506 302097702544023878 102108151103001291) (.seq (.w4 97604382977004234 213711643550488418 298720316344312182 280421045477639742) (.w4 152538254 0 0 0))))))))
def a2 : List (Nat × Nat) := [(2047,743219229823835633997092446849655733452877),(1691,279802257345547389580670664721),(277,279803768170753475349477302279),(1390,5192792091073579853340290742485020),(1819,191581857798373817833318277100441977596142779873198111),(1870,2810220602312622446854841141140894420761411615),(1767,348491185633589507296116080788192344637517),(1389,2854835704004360528200872785939285605549031440),(249,5192603903936514365308106495705119),(343,119860257046605),(1455,4929009182537100310413149279766785744938991632),(2241,5071100094823642329385796540776479),(1537,3033090565432448954841725926109858852122124305),(1335,601655616511136762573646506940843912691728),(1202,75867511609674420198162490),(2030,75868175760015068152578106),(1163,2247876162534278815874275710405242154420182161413990213007730576392886418640474627196151032031105046429409296)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 71449080963129 96477242705911534 42998710851537598 52567060456607826) (.w4 113509120258809762 302097702662245658 13164661233848879 185425074930258546)) (.seq (.w4 292241981005693814 245098938151146694 52427950802145222 137861898416365346) (.w4 42998659455193354 12464245503131710 245099333266383150 113510782313761826))) (.seq (.seq (.w4 290279790795885670 71285735620718 201188575642197742 263817105712292522) (.w4 110550209791433527 288723320321671226 213993749885029834 129557991353292226)) (.seq (.w4 82830319182617398 196546042272354186 153478554040077466 285776027876657958) (.w4 8944881717544286 79173339087700822 53271374921926106 288586504367834598)))) (.seq (.seq (.seq (.w4 18648054494337394 113089570542912458 35118330656399418 150102240433643914) (.w4 80013799901694826 196685164820339511 80011789946524686 8655508012964663)) (.seq (.w4 38632657451290302 96620041909109074 199043996442760150 29523018965648198) (.w4 29488259844740581 157739591137300158 102952017591869453 91692941410112890))) (.seq (.seq (.w4 215543300079460746 29492331512005170 197247345889969226 42995369411416246) (.w4 245098538779479618 141655690191902162 100420920402055434 285776027876658118)) (.seq (.w4 288590271079581022 142075566194366834 8655508012962179 11893496741167162) (.seq (.w4 307590814218030110 124343424325718410 80015517937107782 157702499834728334) (.w4 196546338598486546 153619291528432794 52427778958364938 312227593503711010)))))) (.seq (.seq (.seq (.seq (.w4 278589860355185994 52708966182095050 53130027567482326 229199806747844514) (.w4 142075566359383182 108862391009575443 111260395757277571 5706566418633798)) (.seq (.w4 119704919701521090 81706017017368962 29488251373161006 206679257394515638) (.w4 136871388703559442 288582226325340690 62983193629099658 52143512379529590))) (.seq (.seq (.w4 52002504200095194 284931547333461462 100417673528943366 146864253021783506) (.w4 263816753528638498 35123531861921686 113510782328440242 315501754313411686)) (.seq (.w4 52149795784036641 315610545840529262 138558550591474498 141655690215100182) (.seq (.w4 18687237479406922 111684373306218617 78435142789697430 302095241473761294) (.w4 31173944458643479 131381905106739314 52852813328097186 73114733715196874))))) (.seq (.seq (.seq (.w4 140389971945916442 259275866023464902 131383064872944502 106054392816668570) (.w4 79025716815529438 72981198910720206 12176835799092742 100283369747583746)) (.seq (.w4 72833241588894214 300689889621905146 92960227196735650 109287158936307390) (.w4 140389971945917542 79878053043965894 52251020847548722 105209967805664130))) (.seq (.seq (.w4 140389095731435926 145736058509037510 52710825880002918 290983525481252534) (.w4 154041877683703750 31177362017067402 193165529282707746 134905693719300278)) (.seq (.w4 105486421958787418 79168077820927174 11049501350758790 284923051666769382) (.seq (.w4 259315855517224062 109284891048741586 140389976241016762 315606255048134598) (.w4 176668647090358578 145456645999888854 88181217044401050 52710825889046050))))))) (.seq (.seq (.seq (.seq (.seq (.w4 287319871058544074 259311934269497538 82826239131586418 141797342506586054) (.w4 154041877585005722 302095456439435794 129133781763655707 248903428900849174)) (.seq (.w4 154041877683703738 142078783161042614 259353226028715150 205550690405914629) (.w4 91693576971950322 4293986137477214 36522488477712394 140528226952747266))) (.seq (.seq (.w4 79870751712026046 35120439485206470 51308441692079546 141655690191902162) (.w4 6370599653149874 12174550814098530 104642409494940998 220465616964750070)) (.seq (.w4 351845948005922 271835569040983498 151934504708544770 140533415272845518) (.w4 132366101276202086 72976547515141918 141796354577469722 210904654817726358)))) (.seq (.seq (.seq (.w4 196541476641506278 114353532277296282 295023188260496134 267895400584383630) (.w4 101403828098766970 137575089030631182 302101069802835046 101410536851544567)) (.seq (.w4 79027263053666311 31177363223549290 149820809588572822 73121322232254618) (.w4 82830615541255270 113087199861868214 36239909716302230 142078783161047298))) (.seq (.seq (.w4 117412482251034558 55100399701006462 224126681536471398 634738204547462) (.w4 225251456100925446 60451387807435918 111679532910320022 139123708224278462)) (.seq (.w4 141652851189946374 113091403488141706 73351810062234 243272610563427990) (.seq (.w4 63968553673761070 85078412439129126 52145857317115798 284924649394079194) (.w4 216388133993121822 142078778970278194 141655690191902162 110549866329739542)))))) (.seq (.seq (.seq (.seq (.w4 312227189728413954 188381140804936074 117586302709072226 52149512235845826) (.w4 149682636264637454 147430716082690306 60454664866828510 139408657857318810)) (.seq (.w4 196544229800085534 18652040195673242 312227189728413954 232009302633587082) (.w4 85219888595799102 220473743134099826 113090867671402878 136171695525665174))) (.seq (.seq (.w4 81137393399303974 140392780739971098 35120439643934662 113510782328440242) (.w4 315466569941322854 230181742659215754 60875228115176830 113084163410561218)) (.seq (.w4 101405649099495546 122937973684379026 142081630697098682 51581855030518442) (.seq (.w4 141655690191902162 127691223766076594 18088699325254390 151649263072123278) (.w4 225251464657175066 251533629172158686 73819855705933466 98729570829797514))))) (.seq (.seq (.seq (.w4 59041646272122514 109848223242455442 186832475436682126 295342191446005866) (.w4 60875558827661210 248758220365434974 295205310898706534 86767562919971982)) (.seq (.w4 52147528175126722 101406920400510882 142078778856508518 302095546375676586) (.w4 79308579083427499 131380500722423306 60877938167978382 263816744935558246))) (.seq (.seq (.w4 230461088320393114 131380500706400363 263251080648263630 154041877657362406) (.w4 140534433170919262 302100051868979142 198513343528736267 142078783234313482)) (.seq (.w4 113510782291479582 73788340362349670 8659425116620938 288582492604924742) (.seq (.w4 109008282384269314 131381213758292854 195137104071954762 147430716083869594) (.w4 198020130 0 0 0))))))))
def a3 : List (Nat × Nat) := [(1741,46591029680864722480745646984041044249699297493050),(1397,208993341924402236505599207147307760821723307545385593444770242571),(1401,3114361722352107447954372067841770891903299138450646597690),(209,85837312207795281503428619),(2241,60753282204555226479280159),(132,5192806950284425336282084442480698),(2136,348491518001475296719786191027034395738189),(517,10912555394215154627960869301207098),(1842,190088477357312571283108811032058962808431703394721820),(1537,2854842515467213440068671584761062049266114618),(1661,38992026993544808815124508),(1962,1569466270612665091187931399365906004076105131563109793823),(1410,1563334040385651763826098734545440168633265908366310899743),(1562,1563334038741384362414990411113565484545249678720319610909),(1510,10536779991238292810705701524934561720271877734745400246676788278224824157694817016011853176761434674087969354402085940207620)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 141796427706865561 138416498777066526 212628379925811130 235391276870078101) (.w4 113083884008444278 212592808999459774 109289366391295738 196541081467819882)) (.seq (.w4 153900689168862362 263816744935559450 92396023058335946 74099891838454730) (.w4 197104448070814118 284924632214342038 35117334349027434 302096426943582102))) (.seq (.seq (.w4 101967426583173019 276201545202472858 109142994059595706 228209420642656650) (.w4 102113927831555994 138418727986334546 198554631090278330 235383451430098457)) (.seq (.w4 38632803579926826 9360436937399407 38635771486077922 105908186767003662) (.w4 112526062341523838 120403281409935138 174872842717041082 17100732301642458)))) (.seq (.seq (.seq (.w4 74378231480574 237783011031715082 256077935496077450 128991674073683466) (.w4 79732011383197390 212587367111919830 263816749233932594 35115096610251434)) (.seq (.w4 196541081467816990 212623483521404058 85218870701006769 82685449872410558) (.w4 154041516905139866 141660333074875954 99433554600691647 147993752028123614))) (.seq (.seq (.w4 295063740035174502 230180103111510006 85641783267231678 295339219249989578) (.w4 151933156088810766 154045356606036374 138560307230478614 141797355485466490)) (.seq (.w4 35120439643938122 111678661084119378 132334912329289658 110833119471272070) (.seq (.w4 224091395309506490 133918053121065666 69738026186377526 69774932963953990) (.w4 71709729818611253 21750957844924394 85639811806070058 52424729444941842)))))) (.seq (.seq (.seq (.seq (.w4 36522484216430782 225253904198213834 152073893693295758 230462260855378142) (.w4 141797355536977818 111678661084119378 135886200678715174 69779829131386186)) (.seq (.w4 145736278483213925 64255345764407150 125330382005012630 71285245264336818) (.w4 17102587941947706 74348166709502 237783011031715054 113088647327064202))) (.seq (.seq (.w4 128002057774111854 111114727476104882 136449150467901374 141797355485466402) (.w4 35115096704621898 196541081467816990 212623483521404058 106331267753123573)) (.seq (.w4 112519920617063078 22032432905389174 8236508292645494 23997161450045678) (.seq (.w4 97742703369197354 8937352383497338 74356756643846 237783011031718250) (.w4 217232936949977310 256075311203423770 128286268682600522 142077885446555886))))) (.seq (.seq (.seq (.w4 109143015485149118 113510782316380498 137298948403694694 141660333073568026) (.w4 230180149029085578 60877938248715838 113084979497471222 140533415180310938)) (.seq (.w4 101402032771897466 137575089030631182 315470216247711642 312234168964809702) (.w4 196541468051836082 302097341743303834 52146329939379175 98730584591895478))) (.seq (.seq (.w4 130678853238065882 111253931613954250 140533565662104718 137294120981826562) (.w4 142078692953231162 11898754065309002 141655690191902162 92965960058904970)) (.seq (.w4 153899168761848002 183141794165625114 197108944947058322 92256385093146746) (.seq (.w4 189932376672242070 106047838607973002 22069820722054610 76071213112691057) (.w4 22029422092291698 267902822122064258 302097341835709542 100565944383604335))))))) (.seq (.seq (.seq (.seq (.seq (.w4 95211550213081514 85781099077240282 76071213138512266 117027218159765482) (.w4 302101069802835802 295058981260657783 98735815657851838 131382562196883570)) (.seq (.w4 141658718092070770 85183133561193590 71285859330623874 117590185293586634) (.w4 40182320434319222 111253931613949070 312232884852038898 196541081467816990))) (.seq (.seq (.w4 315467403137059994 267898036443390346 57956711878430586 263816745085898585) (.w4 40468433051427210 257764135159404894 113086985012191310 140527561124683082)) (.seq (.w4 257805113574498314 29488573363590901 226666480287154430 290983765973079574) (.w4 73256781212618682 86348464257172970 140394339844163018 302101194328969158)))) (.seq (.seq (.seq (.w4 99996998663182159 100279530006320886 139122415376209378 282356934567595962) (.w4 83107533491610270 198370565848503546 226658813806707678 211108380475706)) (.seq (.w4 29491893309997322 97468370831868710 139126873667346678 57922627029376446) (.w4 70300611044903414 52144865129596386 53129997483705818 284923107501344198))) (.seq (.seq (.w4 315464306492514314 109142285151044682 312230453816527906 113510782313764714) (.w4 302096405468351590 34833333911069447 233983876234282066 37541954834471210)) (.seq (.w4 131380805541628277 174588219429948934 3627574603350118 37513406293547037) (.seq (.w4 3588924064728206 63968493544218926 113088080349039654 109291492576140266) (.w4 113510782313762754 154041877654998118 123642077846505070 62982643953507774)))))) (.seq (.seq (.seq (.seq (.w4 284924649394734790 251471926598504342 225259268890630325 141656617832750178) (.w4 232153897141768126 19219474210428310 270571830987266446 109289332059739386)) (.seq (.w4 263816753528507494 62982128528854170 52145874447042010 142078778989938118) (.w4 110272656232190819 3596229904891982 45111693034201390 35824483277275246))) (.seq (.seq (.w4 85781601644778962 134897825382860250 53272058047698454 86348464335685094) (.w4 52004093326068838 57917812358455202 302101194356892330 133356627976950627)) (.seq (.w4 270576662748532374 120404505558324474 109423768722545986 149961864904512354) (.seq (.w4 112247207447044294 100278379067022314 68893618391157142 123639492033971690) (.w4 52004123425443698 284924812803900886 312230453816532298 141655690191902162))))) (.seq (.seq (.seq (.w4 251471926759984210 134897529009930901 241299635819974350 210898109232646122) (.w4 169629070971965250 151649262954808526 60589161785754047 120404505560549970)) (.seq (.w4 170824380785954234 300688854436613541 141655118949845722 296894744723262406) (.w4 169703445864058774 139263423439246745 85643084706811718 140394705143006674))) (.seq (.seq (.w4 300655638437236678 182892380044757822 229895166276342486 211683927983402) (.w4 225251464690466830 141796445004568982 151649267528966826 251431811613266142)) (.seq (.w4 12455639336030150 141655690191902162 241161594564485514 54820148718406014) (.seq (.w4 130678763102604602 169698549665434726 302100674669517821 114492311265778651) (.w4 198970160419771358 11618245166171189 1158731471278 0))))))))
def a4 : List (Nat × Nat) := [(1819,262472608100387016463496765469),(1414,2170458012139707560256339817242635),(1510,348482378341747708389777258728525310189597),(249,4759768920110450294815),(1661,89400927376859348180035938606820868222),(156,862823206970674983576456478045959177313237505246086765701118120919132),(411,633902074283204611789470793805),(2130,9445660817221745221638),(1831,512541332366591670353467252742),(2241,348482378240335660371518906608789120868381),(266,699643477722552372308203099777785131008011),(25,184310170962817548660566271764227525248763714221893746029125287948),(1581,155350546894196450424782879),(1786,2854777172446243628501634920609358527347515423),(111,91278068826982759925014535),(2136,42540468506030095313759122330179567693),(1213,23386468410680720118324677017308866862242376982559),(1205,7068247711503267199232302390305961870812606025391521761549501014904864784),(1782,163817492302072075626193035),(1413,40924900687771942503687719373411319817886478041104),(269,19914074977938657431846814655847972572239583363079)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 98731443361350709 101127481285738718 52145153048908186 137292982617049738) (.w4 196546338628898750 151367792390376550 302097354655076574 7818015316280375)) (.seq (.w4 158543372876844094 94929027239451334 196546338628898750 31036939170942106) (.w4 19217750714458506 152071475537452174 55101317869699954 151367792367701198))) (.seq (.seq (.w4 142078783161176286 52427328085234390 12174173006404570 141655690191902162) (.w4 153901144592419878 62701186214433635 84936665627821982 257203087927347850)) (.seq (.w4 85639919343178454 154041877785282002 152071492726100178 109427733199916954) (.w4 113510782292001114 37969149558590566 71707358862184849 67625034401423358)))) (.seq (.seq (.seq (.w4 97744721907356966 169662751156145542 118293361580639794 312227275524476342) (.w4 251431811765442410 12455639336030150 141655690191902162 257201699563475702)) (.seq (.w4 194572161196558326 250866937421695362 137575144849739022 140535910639668670) (.w4 257201695391190982 198939885238421494 117453089860553090 137434403069300062))) (.seq (.seq (.w4 39904290049557558 109424610535866722 251431811614974726 196541476641506278) (.w4 114353532277296282 244109651526520774 151367495934614094 169698562484801758)) (.seq (.w4 117451230296346193 239045606992972090 111679391175347862 178987236716253114) (.seq (.w4 37967852573363405 302097535052356545 231162383591316247 141934918831243486) (.w4 122378678674030815 98731443458215538 139406020737801931 181525394885512294)))))) (.seq (.seq (.seq (.seq (.w4 210898534615293473 277367624403193786 139122587321306769 141660745377713982) (.w4 97750806994192766 131241820440042122 154041503993499454 125188356157378295)) (.seq (.w4 98731443458215538 110268442874682914 108585704630589198 210898521500884682) (.w4 151368775949419514 4299526509105878 7817804732891150 141655690191902162))) (.seq (.seq (.w4 141797355418357982 21996571134855550 122937913393121594 141658718142139834) (.w4 183169950725345015 108299178928048834 109005297416609334 102392061332232750)) (.seq (.w4 52708798672079738 147853736183793098 109290105265524822 315466466763547306) (.seq (.w4 169663661593137430 4299526443568270 7817804732891150 141655690191902162) (.w4 142082167584657630 178915658015510462 85782220096866074 70019582712943518))))) (.seq (.seq (.seq (.w4 178248970410461246 110834141501394638 134897825527169686 239045607051037430) (.w4 137434403076507962 210904654810915170 141655746103804922 140531010091164422)) (.seq (.w4 149822729394524102 302096427061416102 99573716665274103 100422917595927298) (.w4 52427327984175870 137575144859967690 149819168915262910 102391022006898842))) (.seq (.seq (.w4 170510483076351070 211447704782122 113083682176303114 169659280797669634) (.w4 140531018681619190 109287356398115818 210904654817464262 51581855030518534)) (.seq (.w4 141655690191902162 105595974952750258 154319036349747562 86768232846791598) (.seq (.w4 36382232216666122 60594363037456178 290138971665533486 111679700420463734) (.w4 138419655697698750 151930441809858402 6544441557032811 141656617910993078))))))) (.seq (.seq (.seq (.seq (.seq (.w4 86025986497646526 77483896776493458 6690234086523062 351845878792338) (.w4 225252886324773890 109287837298265738 138560393186054078 151930733763039066)) (.seq (.w4 123224821746439130 312227189638374150 263813987671805790 111678661084120506) (.w4 4894117513205610 257200377978752649 218638757033870810 12462923607645414))) (.seq (.seq (.w4 197103000719918186 62842194176581830 138565212057438114 299849854139305818) (.w4 35118189084085678 51306487593509546 113510782328446282 114353532369701990)) (.seq (.w4 12461337861398922 86064970698260826 86202899393216734 299985407689693590) (.w4 123224821746439130 251431708521336674 140393695682831110 210898616252174278)))) (.seq (.seq (.seq (.w4 113510782328178106 315499336246824038 2603645690380525 11892538992826982) (.w4 81700601038573126 141656467604185418 251466098441260990 307871723403938749)) (.seq (.w4 127722253608094454 30891958269316686 7254747379076186 170506900977422266) (.w4 225251460362076478 109286987028955358 70023614843822474 30898216032208330))) (.seq (.seq (.w4 207695055780908986 23264007211129333 271420709618254426 121251683660137930) (.w4 15273520215301642 121529804127017582 299985682428530054 35824126870882566)) (.seq (.w4 251432223891983442 42717278863298770 18929671094993394 229901681616683022) (.seq (.w4 225251456066979114 111678661084119262 152076384684937146 105731519825645790) (.w4 98735815896008138 83106429744777330 123641893078633178 112520822459142002)))))) (.seq (.seq (.seq (.seq (.w4 18929533648311022 36522488477712394 151926357263718658 251433959087344674) (.w4 51581855030518534 141655690191902162 128953205404273842 108447114821703102)) (.seq (.w4 37507629525435358 9359045123578154 257760772207608062 7533778626741322) (.w4 52567060431446026 142078778855464866 248479299625656714 123500726007039050))) (.seq (.seq (.w4 110269989135651286 150525107080464310 290983538469049286 289013282303445586) (.w4 97744721911810318 312229581939346490 154041877655127034 103796043266982102)) (.seq (.w4 95914202533530570 53130027588324130 89721744455698854 86348464256910818) (.seq (.w4 140535077332518346 302096426943582102 292247916596070515 226658869638267870) (.w4 8937116125954062 38640306788040942 288582449784229818 142363796174639046))))) (.seq (.seq (.seq (.w4 42995888957626226 121812005147967910 140534433170921402 213749396477903062) (.w4 29485648466346237 133356636451184754 81559846370741910 140535189024085946)) (.seq (.w4 251430913955793158 51581855030518534 141655690191902162 2047360519867570) (.w4 221731915320066302 142083413023202402 113229770157294666 35680378566940834))) (.seq (.seq (.w4 498596580104490 86345367619829762 8937116222556738 52707780724065762) (.w4 52004123346665710 257769405085976022 142078778855464970 154041877585008490)) (.seq (.w4 111678661084120138 105032123056197562 170505058532658110 354856650874402) (.seq (.w4 111253927324094182 260722964109003918 97748956820209886 122934417340042882) (.w4 109285140179521342 2481708142526 0 0))))))))
def a5 : List (Nat × Nat) := [(1827,279802861476321211483636883463),(1205,344181486654754989605849923615),(269,609828375796632229356253869942499986210832),(1733,1103501769836167368),(55,29319808779885781673304071),(1970,3310381953508286923088928105337457196630058668489907077136),(156,105325098507162473581110409917719626136869207709499469920572768348),(2010,191581949209146087442116105746726155845636909349199879),(45,381162113495977258986981120217900376047624),(2241,60453227537529653032386591),(1786,348483375404882347716534893097989049901087),(2131,7068247699572204061578851869488559078323591953127000579116413295909904391),(1661,10912567792657974026784326003703934),(540,3164296081811317852517777075855389),(1576,191585238111907123207850844391615644536250414905114630),(577,3885810270912027522175029249596055477335299372173926051514681730998526122170865942559)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 154040572078000389 51299886393662442 111678661084120506 81320303151091642) (.w4 52150947030964725 83107662471301502 140389052861319898 70889606844358)) (.seq (.w4 19219474232842070 110136003166542990 77479696083913642 123500756058704142) (.w4 12174172962491814 81279238873351274 111121775573667782 51299886393662442))) (.seq (.seq (.w4 111678661084120506 126279192950673338 60167301429404310 52009423335658346) (.w4 288590915035922862 142078778828591002 126283174410784094 145734191230424526)) (.seq (.w4 273813478756650034 52144835070598866 85922845882385890 55945327218723202) (.w4 257201769412364602 77482449259401442 12456485454810378 141938084222927194)))) (.seq (.seq (.seq (.w4 111113340258029462 62420565779225578 139121492053790290 51301290678355386) (.w4 141655690191902162 302095499392125202 214700263463360387 100565944307355742)) (.seq (.w4 86491920464939534 52426331516635794 211038477356435846 17527811044739222) (.w4 270567836447606294 113083037931474582 229197874096180490 111679833434429566))) (.seq (.seq (.w4 154041877654998974 302097341815262802 77341690277043723 196399682661057058) (.w4 113091034249399890 222583255063528302 71530569466166 117451874351913262)) (.seq (.w4 188943409007625210 288582681583616214 85781086191554130 140535077333042650) (.seq (.w4 81139231715565066 81419130300206962 111113821396207878 196541468036506374) (.w4 141658718142139546 211075384061136050 298856668771062249 2181892975037454)))))) (.seq (.seq (.seq (.seq (.w4 211747808573980886 62421012552683214 142076979209373954 251430913856837482) (.w4 51581855030518534 141655690191902162 193551136828099762 20063898928093622)) (.seq (.w4 298856436832600134 35821098975300622 17101149086974523 263820249515754554) (.w4 225925921626850502 35678072346838074 27515022934999058 21188570492375258))) (.seq (.seq (.w4 206534383852784730 110268408511137334 35825741834688950 20058654806051922) (.w4 140670527773414866 141656196906418390 284924649394735054 113086907793738754)) (.seq (.w4 196402997376813778 39902735324618458 150525046762439002 289013454145263146) (.w4 86345367619835362 52990831994799790 52848535391241706 284924649394079206)))) (.seq (.seq (.seq (.w4 140388945318838702 153899834426593222 137292909785714970 81983635031918010) (.w4 128282832777446598 315464645792041246 113510782313105670 302094923704634470)) (.seq (.w4 218215810195953391 111253927415188214 250027142555048422 149396295171902266) (.w4 142078778856770662 27699320113139518 41172589664999841 290974763650843694))) (.seq (.seq (.w4 103231658620027562 113648534795256410 271420709709878826 52145874488462202) (.w4 130677740818472494 39758712214588750 153902879655792574 109145412114649370)) (.seq (.w4 132646991935901502 82124239336704282 81285526742175554 113510782313105134) (.seq (.w4 151649267367087206 142080797561524446 21181701766619530 277330236725199726) (.w4 52143971770900002 113083678100750342 7817925172336898 151649280261686034))))))) (.seq (.seq (.seq (.seq (.seq (.w4 20061395157455058 82122826393259706 109143827165548350 142078778856638726) (.w4 251432223984919210 51581855030518534 141655690191902162 256039157389135026)) (.seq (.w4 35685760368580886 9359045123578470 7249159626621182 123779933123445074) (.w4 137573383876972118 111119920091303802 312230445228172038 51300388644392114))) (.seq (.seq (.w4 141655690191902162 77337832434533350 16960819527748670 2181893054600654) (.w4 129693050839302946 81700910327864514 29486112391498630 8937352398048070)) (.seq (.w4 288582222285447226 229197917046113630 196544238388452682 153478554040077466) (.w4 100422453748631938 101586810866566610 112238385464942673 126982983646515142)))) (.seq (.seq (.seq (.w4 71289376938592078 296469367001388758 297167818721395122 154745354684272230) (.w4 201045643218716282 98169472671490730 153477695203771858 265648745926951398)) (.seq (.w4 95069764730035530 166325746116534298 286477675310028777 108298118174936602) (.w4 66924281341483458 166284699196524506 3872383406901050 74399620072906))) (.seq (.seq (.w4 169661952141234382 289150777036707970 204987250713763198 312234168964812686) (.w4 153478717287891962 58340411383812370 52427778963736418 113510782359248674)) (.seq (.w4 101586501499685990 85219085663145437 258186544273920266 166284724850591898) (.seq (.w4 108579077595529794 119244912727625994 77483866563876450 221699089832938574) (.w4 201610173779477358 58340372830818778 142078783280711122 115759120531229999)))))) (.seq (.seq (.seq (.seq (.w4 81562449077800238 58340372618485066 52427327961892678 142078783190671138) (.w4 111678661084123862 70572758732730 23259231390341250 116041608968208986)) (.seq (.w4 166283835833617711 35825741925390462 141655690191902162 85640791097282826) (.w4 23261945789482450 122515713821180506 28499420856620431 7254747400048178))) (.seq (.seq (.w4 118718331533989262 206679257341694582 100417978348412234 101543573430797778) (.w4 151649267393172582 70641480826990 36239909716301954 142078783161047298)) (.seq (.w4 111678661084121446 77379653502701498 64246743047802217 243552071317392838) (.seq (.w4 153482282068809314 280421045503067770 302099755410981118 20343084798218927) (.w4 168255264367119422 77339272278513358 229898121091417186 211447725757166))))) (.seq (.seq (.seq (.w4 62981136321806346 71977419210862 169661952193663198 289150777036707970) (.w4 109286110848818558 312234168964550598 153760389833098234 52427950762428258)) (.seq (.w4 101551244060073762 113510782328439782 251431012739648614 195840236246245770) (.w4 20062516062126638 109288511710634286 195875735318764874 218500355914534493))) (.seq (.seq (.w4 124064637949116474 83114315405926542 85643445462965578 290280216126883282) (.w4 95632727556819638 140394339845211626 258435882284289990 15560720419980522)) (.seq (.w4 7537506815378290 11052228818837514 141797351206092806 195842883105882555) (.seq (.w4 70159353927507274 288583695455028690 230466495684221298 226657727152062574) (.w4 209210014317906278 30897507371781682 123175198 0))))))))
def a6 : List (Nat × Nat) := [(746,191585238111907123208601469359524940206706265405374492),(142,34155733419273183759163409),(1645,234133045937221726428240777967502759297035),(1786,7379278655963326316575),(601,60752101513855316930068511),(721,2854841154337624044504876301894450632443822111),(1379,3456895928686177564340382008850027035729559574),(279,5131927513571063902704710501793823),(110,2616710645359798961161873521901599),(1391,1569466270613200319962561284260787535507839268656026746911),(939,64688578668199946926598307998250953201450995606992070041367779621106662596614)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 108443167670862117 108586404773435226 210367590642813986 124626570121776437) (.w4 84797701907093942 111115277347915566 259030484887739378 191764201752563894)) (.seq (.w4 148834418848765786 289289126665456766 210904654931102010 56229310396698702) (.w4 65515278718011002 48346563587672010 290278064355877190 226657727152062574))) (.seq (.seq (.w4 229331743727747242 55524106826616770 58900243096079030 53272057821201866) (.w4 84660632520033766 141655690191902162 153622615822636738 52426524873396118)) (.seq (.w4 6025746876276514 110831526006427101 153198208557719806 21181892024405386) (.w4 130261412553884526 195842522396819626 52146407034651066 23997345983301082)))) (.seq (.seq (.seq (.w4 284931903552422142 288589343075926022 229197917045070230 141938084280468574) (.w4 114353545188941130 147005033246426554 66500462699286794 48351885021219622)) (.seq (.w4 113510782313105766 101584955311459430 169659516911558713 196540974316718438) (.w4 39375635355995290 110270306827310501 192323174584617990 260582101966723198))) (.seq (.seq (.w4 52709979761871566 289149458439674014 263815830110936446 153478717178186906) (.w4 3878838700934778 302095602384830466 64249027869448351 5708988754103578)) (.seq (.w4 7529792791445790 105210079376247934 101826551598356854 131943931717815438) (.seq (.w4 135326742271689822 101548237634475762 141796354638939486 142078778970279874) (.w4 51300388717535914 141655690191902162 153478919152534502 100418038390264106)))))) (.seq (.seq (.seq (.seq (.w4 251436080717958086 77483634584619847 201188511061579506 154885941835275594) (.w4 59325569506283790 280421045516830386 291961442411124895 292249243850186762)) (.seq (.w4 119278386591629730 243551053368855862 118434094777962970 142078778970277542) (.w4 111678661084120058 154604814764412858 52427327956125306 49899700012687138))) (.seq (.seq (.w4 257205218448842858 14707654068339570 160800012997692734 101825937314876602) (.w4 263815757156654034 196540995689713558 153619291528432794 85640572047266058)) (.seq (.w4 206716743793052454 59887196536637773 77481925211133930 206676796366194962) (.w4 110981038198819874 154745586611196210 100418811507443378 17066988040947154)))) (.seq (.seq (.seq (.w4 31040542796873730 42995751534534770 129412203031891474 160798007363966790) (.w4 124063783324420370 39905844748029838 11893531105624418 142077829631380518)) (.seq (.w4 114358737919348674 113510782328178106 153475302777752678 52427327956125306) (.w4 270676474606198562 244399455631377802 111675645851933838 292245679045414842))) (.seq (.seq (.w4 162165220884156358 140531023072139718 55244418628258878 292242341623828034) (.w4 263816753528900642 111678661084120058 52426494819241914 77618731680374562)) (.seq (.w4 247635880823426550 288591288827842478 35402472736233122 112241598018159078) (.seq (.w4 291265090569830402 42996164098858734 167833374122247702 132786767425376954) (.w4 119982276027942534 12174172884503978 109285999056061546 154882677661699990))))))) (.seq (.seq (.seq (.seq (.seq (.w4 154745586605166862 66500303696627322 101546300735030738 51588340632588554) (.w4 141655690191902162 30895977203605898 11049900742477946 226806358782184490)) (.seq (.w4 7529522213101070 263816259594947618 11049415435525647 109287296283908354) (.w4 270715136717525743 256497437652880886 263816341119762494 111678661084120058))) (.seq (.seq (.w4 141236289989873594 111678661084126330 263816341081755578 102952481480154235) (.w4 28257257811280674 65232132971630313 125758023539297290 28224933946788926)) (.seq (.w4 15137107684953210 11049204967079998 229337739492003394 8937910791504358) (.w4 73819799487946 290271299562571206 140535189218598638 141938084287681262)))) (.seq (.seq (.seq (.w4 154604857702158230 52427778933461294 312232262146137890 48351378309189454) (.w4 111678661084121446 28183763582521274 209071562758097454 229475642484919874)) (.seq (.w4 290272674008466906 140388945323827106 201334123328507846 48351378309189454) (.w4 98590662004023690 23295436629281554 196687269399697162 48907009524175486))) (.seq (.seq (.w4 134334982780158214 98727363113975814 36522488511007902 152492502669137586) (.w4 84654799810921454 137856572748661866 100419434293958234 154604853536032210)) (.seq (.w4 51299886334021898 111679532962481594 113512835406827450 51624693108122282) (.seq (.w4 291124357433334349 151367805349334134 263816749203394770 214985387986755978) (.w4 111679142047059394 121070497168694602 175438206440245014 94369169849779174)))))) (.seq (.seq (.seq (.seq (.w4 290279958428845522 284924649394735014 35158406996365206 201188030149496089) (.w4 226517161486782338 172615339093983838 634154088995570 36381759710232586)) (.seq (.w4 11054766940427066 248339508033163482 229338950687070586 112241597973207950) (.w4 291265090528411650 51303103299133166 153482788822649466 263816753528638498))) (.seq (.seq (.w4 114358737805971350 30332315370587574 176520470718645690 117449108463487486) (.w4 57913650533699442 21325120573480382 27374105082266358 36666421421604882)) (.seq (.w4 269020016242656266 151785499313117442 229480053233221638 109289576966330942) (.w4 114358737805840314 275212388287843410 51440026635931550 52567060453983682)))) (.seq (.seq (.seq (.w4 142078778825318306 51584616907479950 134904959389702523 250304636019215710) (.w4 148412232178928234 131384533582285266 138841786557205770 52709430024014462)) (.seq (.w4 177509709061096918 26679291124320806 149119544486203314 4293071318489850) (.w4 211121290281450 228494723321233730 42714311170662750 248197563764117518))) (.seq (.seq (.w4 141797342506585122 20621531995774282 275212388287843410 51440026635931550) (.w4 52709356975490498 140388945582163414 129098465493192646 194429357810586430)) (.seq (.w4 248088471621409674 129130577700522777 23151834481233454 33571176061146670) (.seq (.w4 70383786728238 109290229629781262 20621441801457598 52709073466622814) (.w4 86348464301082070 287741203047450058 52848544016178142 231055266))))))))
def a7 : List (Nat × Nat) := [(104,2292145045748270086395595032207391),(1211,28413077553211859764764679),(366,581026479505670175),(364,4077076320240946419636738189418503),(110,60753282204555226143522847),(1630,319422685610792967074927075339),(1762,1376242530552512733690204821914009133785491861389412094995987703270864784222476328112915475778495135579463684)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 149401646555405193 141941808056307654 114357384862437306 112247026898242706) (.w4 51725320046713210 51581872225583546 226489374370761730 199777571414278870)) (.seq (.w4 5841260780524346 17521819448181046 111394544750494182 143622836675611730) (.w4 275220334052579706 51863334317658014 15554793252128186 128851383366877951))) (.seq (.seq (.w4 144045640975224406 7530381295818218 275220334052579706 51863334317658014) (.w4 15554793252128186 50595952955064750 15129797725585894 113226258107924542)) (.seq (.w4 94505852934098874 140394339844687322 112246928295006150 275220334052579706) (.w4 51863334317658014 15554793252128186 15135925570216330 257907896551151198)))) (.seq (.seq (.seq (.w4 120545006705247298 64107891091639742 295623344270022210 113509107477190122) (.w4 7530381211673258 94508391112446230 95634050406614490 86348464257172970)) (.seq (.w4 251008718586709450 284924657984932342 113087131133611926 112246928161710158) (.w4 275220334052579706 51863334317658014 15554793252128186 270008978656043402))) (.seq (.seq (.w4 199781260869311862 10907982160009970 17100139558666254 211180602242042890) (.w4 128713733854658990 295622068660669114 312230440984711022 7530381211667550)) (.seq (.w4 52567060462634958 89721770226289310 86348464256910818 140394339844163018) (.seq (.w4 34836911486078918 287742307076607118 267897200174763126 51441130525367950) (.w4 108160249510036930 226482867495305658 26811198225580758 226095799526692398)))))) (.seq (.seq (.seq (.seq (.w4 5841260774497070 3870411926339598 111113310339276254 141797355389263294) (.w4 30332315426032818 140675518426713090 51863334283969982 7571643077035450)) (.seq (.w4 5703985082473169 244957371670662494 244819760867512310 4015027770163206) (.w4 298864266558636142 192602085534797066 138841786557209574 149401646567194838))) (.seq (.seq (.w4 143626032374030322 52709073558509946 140675815028753878 141655690187967490) (.w4 140393695682826174 51443041945587654 51581215095981502 176245524092223930)) (.seq (.w4 54959580724397982 295058843786217438 267616270531633230 111679434124103318) (.w4 302096444236828602 127727347479125431 207946483269438846 207977522858235534)))) (.seq (.seq (.seq (.w4 241541477843539721 124483070925932874 190351385236801510 188663055013318822) (.w4 141654981602384938 239045606912755614 83675808258952294 110411057304215559)) (.seq (.w4 207518137504959566 115343174350872358 111678180058795270 151649267263410106) (.w4 109847260196604494 182895970609995578 54962668709026674 115619727376451122))) (.seq (.seq (.w4 141655617265798802 246223622507531442 290976331412477982 94226383520340758) (.w4 70166642392632186 286191282544642502 287317190999475726 153899894627307802)) (.seq (.w4 261851714693996938 207518189220856522 70864308367067066 131099983374518126) (.seq (.w4 138705077727727178 62701186090077266 52144839374866038 154046061124591558) (.w4 113509107347165462 352580412313814 775484476686654 203021993881043274))))))) (.seq (.seq (.seq (.seq (.seq (.w4 41172580954473222 3878490770046982 141934386445490630 226094777236525282) (.w4 263817041365369694 151508233495847594 229479104274698462 51441134703808454)) (.seq (.w4 267656737733543354 301253376408226589 176279719475876102 111677290886925090) (.w4 141656501967327126 260264181142723914 281409180007992102 200204993782423470))) (.seq (.seq (.w4 52145376262687374 138276624617247634 302095181516443578 75089783092057659) (.w4 284931543039806542 130959804299679290 113088767633067866 46795951674562950)) (.seq (.w4 774066948736146 11195715123347462 243124129255719242 226101524584008822) (.w4 151367796694913250 15558495609753810 141655690187965278 140393695682826174)))) (.seq (.seq (.seq (.w4 51724516922298310 302094592908526154 66782100987609531 52433447401654518) (.w4 194290754907738462 200064896167644086 98731013919672446 30470634869300394)) (.seq (.w4 114353545188936806 263816744935427938 243131219365699978 37089175255194386) (.w4 3307539292554186 141800520935735302 152071492679565898 83531060198973070))) (.seq (.seq (.w4 138564151271427086 138415794517910186 51581859341078358 3350566396562534) (.w4 114352969762022153 51729425905684318 138557631439635894 217971508220601002)) (.seq (.w4 217939038025223421 15555639358196038 51863334317661838 263821950436050362) (.seq (.w4 159955020150312890 211121303257626 254671904745259330 152073507046753126) (.w4 263816753528512142 51862393719817654 159955020150310330 211121303257626)))))) (.seq (.seq (.seq (.seq (.w4 254671904745259330 11369193029043046 127161902041469421 220468666460473594) (.w4 112241598244390346 36241159739218170 131382776986274918 236192792119152570)) (.seq (.w4 211443594631934 3870553910739038 263816749312180226 217933583520178858) (.w4 151930411640361170 51443561440284898 15552121686527610 3344089683267514))) (.seq (.seq (.w4 249043930103745749 80862000087766094 94230476785518838 52426305746438638) (.w4 130119356488289214 101401461395358562 131100979877186126 140674633666989690)) (.seq (.w4 142078778856508518 20619620492446898 153896918158476738 194393758077622322) (.seq (.w4 242148441524995334 182889678334397530 80857567799350490 149396294986173526) (.w4 92825335276444926 130397283845738134 312229581939346534 51862393719557298))))) (.seq (.seq (.seq (.w4 52149890206991802 52567060464862662 140385745697054626 267723822076334022) (.w4 242284514678872974 263816749233540130 51581223909789594 142083301327047710)) (.seq (.w4 248193913218833127 149678895258079614 92822586476797938 263816749205621794) (.w4 55523041591100874 284924649394735742 288582282251276182 138840231697649522))) (.seq (.seq (.w4 114353545189072318 141653856183059906 117449370423992714 242282977107451326) (.w4 217933570635276970 269019981724716954 292248483413426286 263813356209639366)) (.seq (.w4 51584612386018710 253683882140932839 123640716133467934 267895576592715018) (.seq (.w4 52004093364604006 302097354654949282 253683882140934567 123640716133467934) (.w4 141655690215492874 230393290 0 0))))))))
def a8 : List (Nat × Nat) := [(1762,653379533346249113815311841789481511649296),(1477,1819973303725561320866634915925670438528275831575725368154828942180383),(177,767558490066970384996571070486),(2049,1262775918279638842135622901935),(1252,6021549691631092837517586789311049442865905741),(1422,42540042459056311357498062560746733645),(110,4759768920110114537503),(1884,347130055658776184477530444784995847512188),(1548,62267058988809365823422495),(80,430826407891632845481534808071),(23,495228608747074266437051998215),(1381,495228608747074266437991530527),(1721,495228608747074266437051998237),(2153,348483541558379349182402286501044584415248),(1757,49237191250100093826828898668058483341715539460112)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 140394340026090949 210163804246708166 261140877215204550 284927368163957622) (.w4 210230014239772566 210195693099093437 208755295492706234 136448549105633746)) (.seq (.w4 210195182049365794 3870803018848998 292242328941559810 52567060453987734) (.w4 3311619769966498 140393695682826170 51443041945587654 15553066617078346))) (.seq (.seq (.w4 203584272700774450 62561964786650350 52147562424240378 52567060453983686) (.w4 52990402550898710 53130027588322782 122623750754865430 44795640355034910)) (.seq (.w4 222304455709495546 4577419481382934 42998135496971006 136168938335568894) (.w4 62564026363350810 289010365911468282 263816753528511934 51443041945586842)))) (.seq (.seq (.seq (.w4 51581872196879806 110131785623077306 52567060464864134 89721770226289310) (.w4 140535077333304802 217934983705333654 290941483270602846 83532920046553942)) (.seq (.w4 138841692067924558 312230440891909874 51863342907329714 3313981747692986) (.w4 284924649394736074 302097354654945178 57915944032175859 141654191272431398))) (.seq (.seq (.w4 51581859399279274 62597333846393274 290983465305969589 160899537224143130) (.w4 66220576809491802 200480674766986718 242146508967313414 113091632189870342)) (.seq (.w4 78746015654285462 138982433851377262 312229581939347322 51863342907329714) (.seq (.w4 154041877566129594 103796043001305138 95914202533530238 53272165236017954) (.w4 52848544016172518 52004093313095138 142078778855464866 302094927969324134)))))) (.seq (.seq (.seq (.seq (.w4 287176904693683779 138706082732908006 83534053841245730 110131420538277818) (.w4 153901144627415770 113230895553552778 178106703865385178 153341235467199206)) (.seq (.w4 171070976309005402 136026937962733722 267902628903196194 113512835406695526) (.w4 51722596887634602 15553066617078346 103796043141681430 86344053325368266))) (.seq (.seq (.w4 65656956796470730 52990402456913386 140389933424641502 97744094877388742) (.w4 302093119889413698 187817294479918835 139121839847969534 97744094905044770)) (.seq (.w4 52567060464866882 140389967649906594 51443041945587654 15553066617079230) (.seq (.w4 200524955684640818 69462753099718577 65515441969366958 290976357272586106) (.w4 111678308808859590 154041877683965846 83530531960851514 313496527427445130))))) (.seq (.seq (.seq (.w4 67346472614435226 88321469290060426 52293337872271314 106328772376331746) (.w4 65377783972563902 136308503133751622 140389967623032682 62595980906532806)) (.seq (.w4 80720244636459549 70441808279180838 52293337872275578 106328772376331746) (.w4 111681551512832958 83530682325995414 177127454736878402 306746089951792270))) (.seq (.seq (.w4 140389967567719090 302097719739748294 287599117161892531 106051734255509998) (.w4 96336410715555786 123363445956478518 208225346995430154 141655690163981122)) (.seq (.w4 114352673312149398 62560796531298586 217932101836675926 51441130442654138) (.seq (.w4 96379214346652766 187681182454456725 74927900524654 284932088502486470) (.w4 140389976241015910 141656433201975238 192747619292389770 111679756394236338))))))) (.seq (.seq (.seq (.seq (.seq (.w4 302097715433770902 253682554998134119 187858581833588178 111258793772518965) (.w4 188663823854145586 88034535309645350 52144839374871366 154041877826445254)) (.seq (.w4 147144357769579578 192745722076139678 62559585351965322 152070255682454974) (.w4 20622657127387358 92819072960367322 96338962051832662 15553066617081786))) (.seq (.seq (.w4 199399055881214002 171038752366730073 10908755504729030 3873731936067526) (.w4 116465148766394818 154041877842433570 92820529042230330 96336582585159450)) (.seq (.w4 51441130397435634 151930759621053534 15558143360962766 246364463046133186) (.w4 199399055822755394 305332727848176965 190350646427978526 149538149214920686)))) (.seq (.seq (.seq (.w4 199501121553240114 269028941171329490 3870437702304794 133912650241081346) (.w4 70160324545945606 52426808302307142 101128890048775626 239050142538995234)) (.seq (.w4 136026937962727026 246223218790697650 151227050616623330 3310691974975698) (.w4 111681847910142234 142078778856640442 51722596884876466 15553066617078346))) (.seq (.seq (.w4 166850431230255498 150945541296297734 291120187051675834 96478286358585406) (.w4 302100683207280090 204141691919700155 153478944921161606 284367737183113514)) (.seq (.w4 78322793886451726 218186970514786182 136871380111133398 185711793025814142) (.seq (.w4 154883571117658790 89581019877151014 168008101929485962 55664655407587309) (.w4 263816113558981950 153760389822353302 52427950735558470 97607238976642850)))))) (.seq (.seq (.seq (.seq (.w4 167974455291481758 150948599218507114 31741150735175866 36946985893430114) (.w4 143624215552524478 140529115974795266 251154910693098846 141656617900908626)) (.seq (.w4 153618458446467006 93240426483224842 280421045522074234 245805532118753674) (.w4 218185793661502914 139545237772110550 64396327086296962 123922667931213947))) (.seq (.seq (.w4 110690964635590638 131664767505599190 65517993213497238 280421045522073546) (.w4 113089570542911802 139685382561140674 79169521107406718 30618573980928902)) (.seq (.w4 288590270920723490 174027849909243846 113085997272861798 250732784192230227) (.seq (.w4 146867620177056634 280421045511196938 53130027567489082 52707802198641142) (.w4 142078778989938134 83531724959097226 83531716440592178 174029556112496034))))) (.seq (.seq (.seq (.w4 142078778970279014 290274520843620618 209210233340928394 124346117372056910) (.w4 64115055045839602 132086739259036986 139826970448565930 267754680223340118)) (.seq (.w4 113082844837511174 278598716618375170 245802312206196642 31739729126693774) (.w4 141938084289907746 312230453816532298 51863342907329714 154464081441260986))) (.seq (.seq (.w4 154745586611458314 52427778963737210 31780707346489122 117730510502694173) (.w4 278589860350467550 141797355516399514 51863334560275786 52427594330867130)) (.seq (.w4 245834176502767394 115760134053632057 30473263373946142 236938672068166502) (.seq (.w4 150663769914544334 31743805055639614 153482788822649798 263816757706037298) (.w4 20619620492452522 165261471650219450 165334957295471154 0))))))))
def a9 : List (Nat × Nat) := [(1757,348491517981086418527812341723630737260560),(1446,289611167297181135237051967566105967137836893125165072),(1381,694218402793042307011617816474896738762780),(326,84415754487672891931167419823104802940),(464,5172635970094831457203470441242701),(444,190836674729110032568112673279292412183744787790430215),(1479,2854842515467882821487732431631820490770710605),(1369,348488693026838984812593223523148575629389),(1334,5192876283390286939279661754548301),(1750,66196067902556909835902983),(1070,75868138866526920733474874),(1072,91057310637059566430772347404179587096),(1779,46588208375256760344154497000850937604760964349998),(1193,197484000631960191221856236188532734465033217427697073542610239512),(1128,46588208375256760709277485156763957029134381006894),(2078,633893310272047235571685343328),(1902,1287486053454647776848415809542),(1781,631425589963098475908678762542),(110,581026479505408031),(1174,5352517803448909271652615401244760744082915344)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 114634191260159253 122514528537842267 91836161216023846 109285518095748222) (.w4 101124603547816230 98729682596565507 120686521710745579 120970444814847255)) (.seq (.w4 153477828237660042 207522033076474154 11189371249564038 41307717700485134) (.w4 151649284464122274 89582862478151890 251154910680125338 263816757793333330))) (.seq (.seq (.w4 100419077773264506 46698881170343378 280561289036890793 280600004114848002) (.w4 129268695178878705 219057902823997926 280564471829962478 59887879438929422)) (.seq (.w4 117875336869906054 139826377730889706 112242942525509502 94367550555358510) (.w4 280421045478557362 154464077275795758 141796354704347406 312230453816532298)))) (.seq (.seq (.seq (.w4 20619620492446898 12033379626321346 32300234989044046 207487287768711610) (.w4 151504638549760390 46694302615539926 156750941204453613 149822501823650029)) (.seq (.w4 291687139923662198 138278918209342566 154222322258350010 157001861774908357) (.w4 135851640141189474 132927242989404762 86486345726236130 100417870880114426))) (.seq (.seq (.w4 156579357258620834 213013054389947534 23010740445709606 141796427617992710) (.w4 138419655697698754 123219336938458978 302097659712573370 104785152587760271)) (.seq (.w4 288871350821259550 197105719522824542 97182119860966878 63404478399973786) (.seq (.w4 86203311542044130 273385635683044146 140389052834587178 123218473605074886) (.w4 278452133759225694 263816744935426174 113371074797085066 112525860478455434)))))) (.seq (.seq (.seq (.seq (.w4 278027593505511910 46232924326008742 498592021021322 41449125204000770) (.w4 230882480353117326 113090897781791090 278455226058089002 23014683279296638)) (.seq (.w4 117030739991530034 138560277203062190 111679412649270926 263816753528639418) (.w4 312229581939740566 20619620492446898 12033379626321346 32300234989044046))) (.seq (.seq (.w4 32198744948408762 134900557004344089 106471133407940466 251289678168525622) (.w4 147711439486650958 296890428371442626 97464118874935190 233276537055191434)) (.seq (.w4 105626704193456450 120263269804873270 100983385009360626 250024655763607482) (.seq (.w4 140394705011282070 113089566351757254 134583306233907922 211565964887788278) (.w4 122374332249478694 92819347960827110 75231529902050535 84234636031625974))))) (.seq (.seq (.seq (.w4 52989290107308494 94648853660763602 92824042506750586 212530108237950) (.w4 246227101473637522 141938079992713442 51442951566992042 10629019756201406)) (.seq (.w4 32299629398131030 243971887118221754 153901002857189482 140390689350026130) (.w4 101023551518347206 131103544116316089 304773527224125002 277893861129130166))) (.seq (.seq (.w4 97469732454467870 95633126994938358 61011537389882146 120262105862966150) (.w4 138841765067689218 53270739267161966 52852654265402826 52567038940612046)) (.seq (.w4 100983436685156774 243972956654604394 149396295171906498 140389967623031842) (.seq (.w4 114358737779363782 51862393719817654 12314888872070182 153901488003678650) (.w4 101023551444291866 51866087626313137 306177152657826231 292807138481867374))))))) (.seq (.seq (.seq (.seq (.seq (.w4 290977581383356502 293652541595951498 90292365259378110 52004110461110910) (.w4 141660977461921238 51443041787121558 93986677044872638 141655690350628029)) (.seq (.w4 117307499186790823 139092845626330378 93667118708623870 295621793729283606) (.w4 248896986247405990 251289618126412710 140389971945917542 142078783161045270))) (.seq (.seq (.w4 262268236499362186 224969453092411018 36241159529896194 207517433044992774) (.w4 304489024314082606 138700559422135842 62701186300055402 52426305785628574)) (.seq (.w4 246227754484441282 151367796694913250 100982014916497618 165297161616691482) (.w4 12033413895619478 51862239154733358 51581859340943946 141655690218507442)))) (.seq (.seq (.seq (.w4 312229581939609534 33152952522350986 70778929874098 269864973612679182) (.w4 141653766129910194 48664322499218610 101403827875026929 262273932469669658)) (.seq (.w4 312230359300508730 256887297316556650 159957451972608962 203017827925951694) (.w4 312234168964681658 142078783161176286 110413500089994358 303782579535285958))) (.seq (.seq (.w4 33425894409703194 351858753473346 41307717738503418 230884340174622886) (.w4 76493838029758378 103379968115149982 62700812442995262 287317173811873694)) (.seq (.w4 113509068720643630 151649267378621618 111398057933607138 111679893661227798) (.seq (.w4 312230359325805526 302097341782232934 113648904326907027 215404625158278898) (.w4 96056400520484770 138701422742537906 269586585877319782 250873903886307098)))))) (.seq (.seq (.seq (.seq (.w4 24285697203045898 250027193995689998 41170274557036978 114352673309133782) (.w4 138982605651250178 243970109005701802 138700202974055542 41210118995251466)) (.seq (.w4 77618895983810197 149960962884308478 249042615778085354 299423007426679842) (.w4 202032815903671990 141655690117449106 54818954811871510 302094326678490230))) (.seq (.seq (.w4 143060664230250655 313635337717359098 140531022961648082 141655857640968134) (.w4 286191282500210954 54544781185189622 154041877819229658 111822743324303754)) (.seq (.w4 202037939673436818 33291921702330822 271695321145476730 224972326187376582) (.seq (.w4 18930457091048718 492673563558386 114069042165123230 312230449519985810) (.w4 108161460786105522 140531022976454862 315041192055345094 12036725315407106))))) (.seq (.seq (.seq (.w4 112242830636945338 70869847714144650 269442718296641098 232716723529650714) (.w4 141660487590812278 140531018682928306 42858046378938310 223000072895897051)) (.seq (.w4 181344314664358426 268883122645049662 140531065891131322 54818954772680646) (.w4 215653223422561398 80855531870690318 138982421120486210 238383340192075706))) (.seq (.seq (.w4 62701284997667749 78885778190829018 269592280961884554 52145341902558858) (.w4 89582136634050010 111681379847314370 268883208710065330 315041235015107730)) (.seq (.w4 112245248982581550 12314914739783190 153899782996561850 54678164860936586) (.seq (.w4 52152243915917186 315324269011338722 54818954769665082 141652657851010306) (.w4 9624052502794 0 0 0))))))))
def a10 : List (Nat × Nat) := [(1530,1247920940261079654822430826649),(837,5620136281547292511988255331361199274544513048),(331,157165005669874411422277639),(1113,8634125678472636989579),(1095,83746556640445464353176233271077306445),(1112,9113745534585916686470),(543,631424079469947274474585391158),(2157,7849847179946864206987651696828444),(2153,5172571582400901370163090950422544),(2100,24105640130152909371081054829027455851269159423213962315104272),(812,70926083923999),(345,1373265678096191758471817462695954907199688997762660409375),(1442,837508362320985906407165725976500015885583792374802534000203810680252061656154143),(292,2497965242124159298253394649187325791443345436),(1910,92158651071375980183033663161435717980197274068910889686295511071),(1693,2821349196840546720949934845603062581073387578),(1653,1096880769159943046660711612444),(2240,181106362203136179611951621713330359050596956107956252)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 251964912757449473 60313674066366578 52144839366085098 59224517431199482) (.w4 57778934526845397 52145341876603286 89582136634050010 59186296690777026)) (.seq (.w4 14149376884540914 315326343633502210 141937165164681686 142078783162879894) (.w4 268883208710063666 315041235015107730 54820677052727598 153478553947540738))) (.seq (.seq (.w4 315366746470285670 269586586768705425 149957402381588106 250022881949061278) (.w4 153899933281491878 141656965820783222 68619054009224310 269553671417956758)) (.seq (.w4 312230440920745318 105907684115713202 153901282029147786 112245420535777566) (.w4 153478468327507478 171318904545939386 295063744550734522 52146153667758570)))) (.seq (.seq (.seq (.w4 63263414473000426 48627308529256194 138844806083317826 153899868791315930) (.w4 315041192055345434 12036725594722158 12314914739783190 41210119006261178)) (.seq (.w4 9923906438502013 248903252565755338 131098080935215114 229198771739757710) (.w4 117165631983917626 12596329489310458 141797342504356902 153478927889014090))) (.seq (.seq (.w4 140531018680963282 118818882177011654 35228836923640094 246648291682226198) (.w4 183737118331445134 142078783161176274 36099167950406650 284255656650146806)) (.seq (.w4 63546560219127669 169105315965903298 300832564252445782 141659478348862594) (.seq (.w4 225253650938532106 3174339501301402 271975336083652766 109289941825683686) (.w4 312233627699976754 151930815458118834 295057735680724926 142078783233002638)))))) (.seq (.seq (.seq (.seq (.w4 82128971548696970 262268215042870538 202593459439734562 141655690379855630) (.w4 145036761507994911 19921323333976986 111397186056555574 223563004712027326)) (.seq (.w4 191443149729891398 39196513673744406 163193121702746978 111678588033897158) (.w4 152071492685860794 42714920917340058 69455692277128479 283238359394355930))) (.seq (.seq (.w4 146016988993491014 30336932692300186 153478554186484826 77346154946202) (.w4 13581337280447490 42292880151871990 45535000610807262 112526496069255182)) (.seq (.w4 238620435136323122 246080591678213154 151933714435744426 52427400979746750) (.seq (.w4 68614222263427014 295057735702742774 142078783233002638 97747577170928010) (.w4 145877110471724246 89024666970820646 111683930874776006 153478927703936954))))) (.seq (.seq (.seq (.w4 4582178306855194 36521393303000926 271978630286481666 109289941825683686) (.w4 141800529301674546 41170351867634346 268923375154565018 101403909508502877)) (.seq (.w4 223705791929715978 283375540709167502 54821699262549206 140530705108239902) (.w4 210474217391329222 252696549553309370 116463387690600314 180258757414818058))) (.seq (.seq (.w4 159112065068369413 180223774957176686 87190174824991846 141661810524096186) (.w4 315293032781779210 111117072609776158 153478554043749726 142078783161043970)) (.seq (.w4 114350302594270398 53556821799966558 264095552724600266 108161082789660162) (.seq (.w4 284502594910130342 203438081790510578 304066725981128462 284225810952559490) (.w4 111398045021832030 111115736750824494 67351424544710543 128003213237983099))))))) (.seq (.seq (.seq (.seq (.seq (.w4 52145333429146914 169101072538215110 153478554039554446 142078783161043970) (.w4 35825436799732878 210474204511669426 149675433410364686 128959398517739686)) (.seq (.w4 273103877265102966 54255970404337122 153478554040075778 91164557146786818) (.w4 91276269214567305 129130582108736046 149678641835345774 153477639358189730))) (.seq (.seq (.w4 47218936035385738 223427585497960862 91131004816924374 114358737777660614) (.w4 140531022976453634 277781921197264838 102107103178983601 60592172528635682)) (.seq (.w4 57070938384212362 52145925996090270 286620920959927762 295796719206073858) (.w4 271842466773404537 91699499599990566 29210225155056326 308712506208754162)))) (.seq (.seq (.seq (.w4 284227833870096730 108160223822942138 36099168015949466 353082852180126) (.w4 60591987911230474 111683394094567582 87191321654003250 109282906921831550)) (.seq (.w4 269024392889440818 41448481000718466 151932992808747022 774152835367414) (.w4 114350302570814078 142078783248734578 5603534600212414 271842466773404537))) (.seq (.seq (.w4 302207246912522798 158092608339378974 130399246641726270 140394318443258254) (.w4 42717278854385562 149677808560184366 131522591174758562 153483759632453562)) (.seq (.w4 82124332915597706 158123728688845342 192458685159115862 112527827556306990) (.seq (.w4 45536787566237534 13581706683286706 492677850267878 253827260974432278) (.w4 35824972943262734 109290169671686402 114358737805709242 140531018640724234)))))) (.seq (.seq (.seq (.seq (.w4 158090585419878342 41448481076740926 499322172932594 266494180395388538) (.w4 131379538456151122 141797342506585742 151930802484743346 62700644991176602)) (.seq (.w4 112241598244390346 19492487029432714 72410311905542235 127158715294486926) (.w4 17523082207495438 101404755560038782 495048724256902 253827308127592050))) (.seq (.seq (.w4 35817929192571986 3170594372524634 141797342506585122 140531065891136170) (.w4 52145152907481030 287317191016390850 154040606384655502 72413252984611210)) (.seq (.w4 307305371804049390 140389967581743030 110131785622687686 220046886645761594) (.seq (.w4 8096569659690718 28640394718546970 10907664406748442 109986955100230030) (.w4 45537036421112430 17522906113049778 111253914417824158 274227011343287418))))) (.seq (.seq (.seq (.w4 253827308219997818 35817929192571986 141797342506585122 153477721003199642) (.w4 140531001501223938 65514604455727046 286191282513053642 113091340118329546)) (.seq (.w4 56088590055837974 101407941333328266 261666423385687734 218359051573068514) (.w4 33151308634463710 75447829332078 226096817351102150 30330412677792534))) (.seq (.seq (.w4 141796427678023910 151930738058005682 62700644991176602 52708605582968266) (.w4 112242843615436774 153478554065506586 237354090052788906 71379180560778)) (.seq (.w4 151367792469021462 80853932973068510 48625654806023962 141652597839175466) (.seq (.w4 153477721003200446 52708605440495514 112242843615436774 48669205967212826) (.w4 270011367817421289 134616397668091870 32478751062953754 0))))))))
def a11 : List (Nat × Nat) := [(420,8377174972848703330029181594550296),(292,37222582729520787014236343017020842012),(2160,495233143252091155650867200024),(2240,4056949909520835666769308341862416),(1123,18481994567480717189895961112685245773944268032408904567881735),(1159,517250467903327650965585039737220451762188),(1280,2843643134563665109906452122940330095835299856),(1502,495228912528172763129225527340),(647,20006612044016201584051529715824571949119883804700),(2225,23021093001346332853905305731856010009109055733818),(2019,42374274419459991750111574599627153542),(2147,21270183501183478203123054271384510471),(1676,37222582729520787014294896411393908764),(22,430837288666807796106801700871),(1686,2497965244949133919710928692378864643935043615),(73,2821326050493616306988749560873533005076103199),(57,4928811818930906193194150519854295655253606458),(198,2596356422841345993396663359889415),(345,2821349195011844061691490092533775369666560031),(230,155163738828138509167078400248839826349818313420298888214083444333962111744540237096962098057441829967847657241313296)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 30329858631992217 27936398131530842 113509111745812742 138981630666542258) (.w4 263816659192193706 29212599124856762 138840515147531038 312230440930320170)) (.seq (.w4 153481676509613978 96055640117808230 154045914869730086 52145500796555542) (.w4 56087314451341506 41172915901897306 220046916792459658 169803363980742394))) (.seq (.seq (.w4 16680851993468186 310122393689850166 42293004930842626 14566864801432730) (.w4 269020939527717246 229621589840822286 38070678394968670 56085373110256634)) (.seq (.w4 286191282511223386 111678532157375678 312229581939478458 154041864810073266) (.w4 142078783160519682 302100219371914386 263813515212528219 212734284131306674)))) (.seq (.seq (.seq (.w4 111113138497588810 138838840121957654 263819205926522034 45389091977629634) (.w4 235949734280239750 131105537006047086 30333079882761062 237643463263984206)) (.seq (.w4 111679532910317794 237360820043579402 113509468152333458 269162119591305610) (.w4 30330189313808994 112245390646385058 141655690124532274 152071540120554650))) (.seq (.seq (.w4 136411068072398746 155171857842636666 110274090684715326 222295818639182922) (.w4 140393695682825274 154041864810074054 111678661084120058 352803688353722)) (.seq (.w4 111256457240970390 126422185471706674 235985782042597334 175149245371843193) (.seq (.w4 35822017995151694 141655690191902162 174972564326779994 31177341664037854) (.w4 106050432896926330 65515441950362366 43004749521946234 223984621336723830)))))) (.seq (.seq (.seq (.seq (.w4 153478927889009750 12458607161052330 37366763111646474 71066712611614) (.w4 41447205373150350 41306463607527630 114356242333107194 41587947141404582)) (.seq (.w4 152074108231555490 113510782412722074 111257311856364646 53554270438262322) (.w4 85499800371660394 97751688513127882 55805895346819002 120551131444454035))) (.seq (.seq (.w4 110277316441608006 263816753603613206 109426822575628970 152074108231811418) (.w4 309553808724397978 41587947363828934 230458799102559314 111678661084120058)) (.seq (.w4 41306463611981754 22417417625475490 44684700362935366 19212108274145614) (.seq (.w4 309557077225309046 37367188417479878 71066712611614 41447205373150350) (.w4 41306463607527630 114356242333107194 41587947141404582 152074108231555490))))) (.seq (.seq (.seq (.w4 113510782412722074 111257311856364646 71854632165278554 132649122308103570) (.w4 153478566951718842 71850285878845834 81987741211101174 162630562328944034)) (.seq (.w4 142078778856768378 196540995700330774 114072057300585626 275115824613493874) (.w4 275072372532778921 114358737919348674 111678661084120058 113933865806303162))) (.seq (.seq (.w4 266348958941616383 141655844814523630 275036918587395242 312226798719664986) (.w4 111253944489542922 141940541105668691 113510782313766218 18613214792977510)) (.seq (.w4 141656467604311006 78285798160801098 311206693545248646 30755124804519078) (.seq (.w4 30193313042334958 185704862005791806 196540995803090882 109146245208149146) (.w4 290416521090896178 111261542316050042 185284460743205258 17917241089395998))))))) (.seq (.seq (.seq (.seq (.seq (.w4 9648276943474646 109424584790183090 275073093986488506 251148781765855434) (.w4 12458692973240382 141655690191902162 142681848213217962 102531394364181433)) (.seq (.w4 30190577164158994 102571663887894778 119701277612645381 16402873342692194) (.w4 96199019193631190 113365376206443042 35256104526484166 108160223824120934))) (.seq (.seq (.w4 140531022976192722 45388413405823058 37367063731569886 21604456445575818) (.w4 213007453494117042 41587947141402566 113789590214482338 114072332217684238)) (.seq (.w4 106048719255706954 96477470526604754 251148781765855434 43884131356707958) (.w4 43841039955468889 176137431431319558 54821604766451302 79173231886406154)))) (.seq (.seq (.seq (.w4 52427448213374426 280427110187605014 18652443962445902 210903177348844578) (.w4 73794121568466 12455639336027278 142078783161178722 244251064281661758)) (.seq (.w4 141794207115182098 38070583707113678 111678661084125590 48913147110166458) (.w4 114074780244312074 195523910002090666 151085857846528990 147850914311250238))) (.seq (.seq (.w4 149395509149241458 109145403422477414 87372015186809110 202490225441574669) (.w4 130678672818508285 129127231979950279 220892098720632474 141655690274735994)) (.seq (.w4 62700644991176602 19215611882343474 67345982824451670 243554488371874866) (.seq (.w4 312373072551939878 109850087305452794 141658718144367718 68613861473586206) (.w4 103374500628465398 125328045781192779 196540995683689126 151121201110125722)))))) (.seq (.seq (.seq (.seq (.w4 129133846118736477 111678661084120058 215685257397899194 220895453195078466) (.w4 164455120390785274 146720483169732194 68611439061566990 52707969720191362)) (.seq (.w4 147145611822040522 285213254242869222 141937165114870194 140531022935690394) (.w4 353228865343430 154041864881767574 109148955333040598 183278060593025302))) (.seq (.seq (.w4 117589725682404318 153477712254405878 146720504581492811 151513434763496474) (.w4 12177132184342734 140531023056273762 41306463580131270 230881118810348318)) (.seq (.w4 141794112623414450 113510782495032378 176172504130063462 9641155887701049) (.seq (.w4 223427632697119630 13300390601889702 48906442594523934 12174172885156914) (.w4 633320845544486 38070678379888650 41589179830570102 230886882797487254))))) (.seq (.seq (.seq (.w4 312230445228167066 196540995663629490 109146245208149146 81700579575235623) (.w4 153336291900555915 302097702522789874 224970037152219751 45106367203580202)) (.seq (.w4 53554447866200626 128285474308296510 140389976237083982 113510782313762758) (.w4 52145075666095206 52285576854570438 56507834817354531 244393910668958714))) (.seq (.seq (.w4 141658718289728554 52426524797109802 153482406665061838 147430926588252274) (.w4 114072963574468786 298012291006931294 103795484701034902 140394339844687322)) (.seq (.w4 109432616447578054 171351347594723674 267899987672367718 263815757107102346) (.seq (.w4 196543383665713834 103798220650646682 52145874447042010 140386785213613510) (.w4 128395233317949382 56547584584779670 0 0))))))))
def a12 : List (Nat × Nat) := [(1688,34156065573277394083774495),(292,4543772305849705446073772340928540),(1676,4460494799824861740991036958006263879798423576),(1599,13946306041455445884986),(158,4103750921158014315189951489306358965504147472),(132,626459926937517336401172496442),(214,73444978835787376895750103110587080762),(1954,601658274967160520358050840486793865281552),(1438,636377652130311454882026487866),(1073,2771072243146095971297856181626812913693870355488791019548),(1854,20088981576757168652831820517719712188050291921101440282001432),(265,5131838384910549899857891074457631),(162,76471937639521425188978746),(153,84415146007956234048903550446278516874),(1736,5131962184354644626151212273057823),(401,12203730004008632848794169653140532206248081482482911017963293318857572396)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 181068165472782509 298297927964494698 79166939692599546 52567060450708358) (.w4 91693899036823630 218780335195005322 110269546683371282 247912519669712070)) (.seq (.w4 114352548846180950 141655690191902162 284924649394736006 285776328607862678) (.w4 112245141563313322 278589860388872274 37375331770892818 309555933579813258))) (.seq (.seq (.w4 119706869713934150 113230548560576866 106896799028284986 109286840984996114) (.w4 113510782313761970 103796515576548454 140394339844687322 285770268547026886)) (.seq (.w4 45114416040321106 244391217871650818 302094743218889386 285628981128366355) (.w4 72696872099712066 150524256533681530 91693899006152882 121075384979884282)))) (.seq (.seq (.seq (.w4 236618564942501374 307582152462371966 58760149983890770 62000822983267354) (.w4 56508594878488862 112240945400715634 146864055463256122 73261320917029134)) (.seq (.w4 79168004822993502 53130010369001214 109143062798730710 142078778970278946) (.w4 210898607477957290 141655690191902162 106897601052516746 129698479929629495))) (.seq (.seq (.w4 152068168411319874 263816757912869462 196543383665713834 106050020464331930) (.w4 302102160853763538 124344098664782627 284925675892540999 260723655519832974)) (.seq (.w4 78470283058676050 142078778970278062 111678661084127914 302102160627404730) (.seq (.w4 56506318478281615 29914174764943538 52706462147480454 284931547112079362) (.w4 143201706644938762 237642488396976110 312230453816532298 113510782386638002)))))) (.seq (.seq (.seq (.seq (.w4 299560884410059878 81742515584568390 11892689436609829 72417085024177190) (.w4 263815757039078286 113510782412722070 153616108985584742 280421045479474838)) (.seq (.w4 308995432983333775 12459062437678274 109285999056060762 280421045477645642) (.w4 78181893400860771 244399781852154034 52707815130859554 140535077333042662))) (.seq (.seq (.w4 104082075156549858 196549431005482902 37370126146931866 230425630293172546) (.w4 89588106733358198 79166454304146910 302097354654943438 12463228548319251)) (.seq (.w4 152074812816166314 196547953536733082 260896442027281562 11892689292304973) (.w4 56473411606613030 73536250419413230 80717757956295750 143201706792784462)))) (.seq (.seq (.seq (.w4 237220494939066350 68894168140024082 71977217753942 278598716618379394) (.w4 109009145718448210 140393695829625742 114071224263708614 141655690191902162)) (.seq (.w4 72695398965642278 184577479141728650 5137191294534470 278593768767162638) (.w4 143486218072686794 260723436564844442 122797601097057354 263816749233933198))) (.seq (.seq (.w4 196540995663897258 37370126146931866 182188967466142607 106892564189224178) (.w4 137152910924123566 142078778970278798 113510782386643626 104111697456598118)) (.seq (.w4 256776447471845621 226657727148523774 141797355562667126 104076512985943210) (.seq (.w4 142501085784376394 312234169053414598 11899501105450162 141655690191902162) (.w4 80013175946977674 237214348763400438 114358737919344978 141655690191902162))))))) (.seq (.seq (.seq (.seq (.seq (.w4 302096195160576266 195698739700990807 312230440828865958 104080056335404202) (.w4 85083952934191959 121814564745712142 191338957070995498 98871313310484666)) (.seq (.w4 97468469609695426 55802708386711430 220472867072969890 48913731226113114) (.w4 101404622429946930 12174173095397682 123778631746522150 38070678379892134))) (.seq (.seq (.w4 260717457789881462 140533428231278818 312230445228163926 196540995663629490) (.w4 37370126146931866 104080073623408918 111119017026757002 235387737805757886)) (.seq (.w4 122658899423206642 104080056328589094 111679532962481190 37410516021088186) (.w4 29488410342264497 141660079779289634 11761108768333130 88458070775340771)))) (.seq (.seq (.seq (.w4 278171796906647706 211228889648366 111683372583688930 284924632214342826) (.w4 11754911157129110 136453046003237926 104119776448942010 286895077352872045)) (.seq (.w4 149958050969357802 268600814626610410 295478620984904942 7111282579152350) (.w4 229617883134103534 235391938304612958 255510089298942550 106753540425057274))) (.seq (.seq (.w4 154046000817179606 135886209161433366 263816749233540198 70301856610984618) (.w4 86344710455231962 73256781167658442 52990402456913386 142078778989938142)) (.seq (.w4 302094159079476254 219340498863033231 128144938572127610 29491322072924362) (.seq (.w4 35818869991479894 194851325395935242 112243500640180594 169245714146594614) (.w4 111675555736654090 114358737779367242 94508391003786410 140394339844687322)))))) (.seq (.seq (.seq (.seq (.w4 128109476258844614 42998861194532830 12603244625730662 76315130004738) (.w4 137011692377412474 153483115450802234 114358737919347814 52709073523770406)) (.seq (.w4 142078778989938134 21573375122279310 42999209041793798 103797378837056658) (.w4 52145874447042010 142078778989938118 194890560130322198 312234168844229205))) (.seq (.seq (.w4 179379520848891058 105204611986293530 177543732527698422 91839627413756742) (.w4 280705071710014030 154046000901724250 135886209092096278 95633861476029306)) (.seq (.w4 52990831992179658 52848535391241706 284924649394079206 263816749233540198) (.seq (.w4 114358737805971350 302094159172275370 125331992694655887 70160874407926482) (.w4 97748067887023570 111253914669092574 153900779416914978 136447827543396634))))) (.seq (.seq (.seq (.w4 263816568795374250 259985970341154746 147142643999380062 286198687020550706) (.w4 11757226276626346 88462155273669670 111679348195265102 140531022965706690)) (.seq (.w4 14151150693191622 312230281925296130 116461974712029462 41306463573581278) (.w4 135885221170190754 283982286408195402 125437336316222049 172342166533642350))) (.seq (.seq (.w4 30477309244804834 250486764151309158 11754434368966049 52854569992391718) (.w4 70160517770054298 52427452553436178 290415988480479018 154608688838286306)) (.seq (.w4 283942596620390666 4152187801244254 41028403092324354 230886882797487254) (.seq (.w4 263816757788479386 302094159174771370 167972737353550735 91834825473858922) (.w4 142078778970283274 154604814764019982 60307824143311170 3367))))))))
def a13 : List (Nat × Nat) := [(1387,14025959628506276401695997422725532081294479767743086415230391435163508794),(1741,5687381552839911656088125303705522666279501882),(1560,330766778826423322449088244946441605915394796809363487),(516,243555315302477),(1853,280426070989444269931251006484480019398687),(580,497699048991426096890042916895),(265,76468727532209849653215263),(1558,34156139378268087431733279),(2012,221516882676100887799419046341851720650723903314280479),(1175,34156065573277394084044831),(739,76471420788385752430362655),(841,123042347741587390982062692910483355578792113716155151475607235287529904341008)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 280421045511195941 302095743960024714 83395773048720679 110554964600359162) (.w4 118439493585407426 153478944922344778 280421045477646658 142078778995836806)) (.seq (.w4 251148790356314146 186130629523644810 285207945498791814 263816753538210162) (.w4 153760389826941222 94367331425784106 118475000231560658 129695730910960805))) (.seq (.seq (.w4 107321687216951182 139831742170205554 140141276170624330 120688355586544665) (.w4 228491961777462074 90989021901686498 45107818922969990 52994787599910058)) (.seq (.w4 280703388032501226 112240945191124994 308990759903888862 284931929574678586) (.w4 11751956197609370 109423781605736790 142078778970278946 37369284335837866)))) (.seq (.seq (.seq (.w4 153478717281603854 93241762442709010 118475000231560658 172198976574787085) (.w4 30472975627129250 109289632818598386 11051374013386682 117728367182414230)) (.seq (.w4 236236045383441886 218100877565258 248370809886808438 129275730600989609) (.w4 7114821781226038 83536527932067266 236236045650567478 114358737919347814))) (.seq (.seq (.w4 72695596534268966 106047838613872962 288585834348742098 212487334861170) (.w4 96479875579320694 53272057821726170 140392677908743654 115728979625054150)) (.seq (.w4 64534029066903342 6266140635499530 7107507549700138 263815830080392222) (.seq (.w4 154745552252767326 52426743844767354 52707883761999650 142078778989938134) (.w4 182614907810520443 299140080831767122 95640265318273106 182651294709908970)))))) (.seq (.seq (.seq (.seq (.w4 187395687490456793 16261779369563206 780874607165490 42998667818241150) (.w4 238624790358331366 237220842956855878 45255312567501818 1055653575591038)) (.seq (.w4 288590915034087426 229198033009187114 141938084317826082 312230453816532298) (.w4 153477407214603442 70159418261440530 1094330010895826 172342166510439949))) (.seq (.seq (.w4 117731756150689538 30611333828249054 14145734788975706 89724789759344750) (.w4 290416095809175554 112247035456199650 140393695654641694 153475371471540166)) (.seq (.w4 106047838613872962 302096633230853586 298576860090368031 109004923607255210) (.w4 105486181563963906 263816753666005686 295874274684898266 127299521471120922)))) (.seq (.seq (.seq (.w4 115760559353304034 269029143158132106 8940225710719842 236934475830722670) (.w4 140528450198896642 48345228006989886 112665709087103802 142078778970275870)) (.seq (.w4 153478717179634346 70160814352435218 280421045522074234 267717920791268646) (.w4 112245145832587270 132082229589123154 263816753528639430 297352347812962986))) (.seq (.seq (.w4 4718401739234297 28780878652309754 309137574908726734 263815757041701858) (.w4 153619695283670934 299564462128828494 280421045479474838 200870122083393846)) (.seq (.w4 160511713327909562 159533354135132510 296466059819811682 288582226565595450) (.seq (.w4 8937842017371786 52150234003472494 52005927268843522 284931929574678586) (.w4 263816753528638498 114358737805971350 72695596534272078 112669432643789122))))))) (.seq (.seq (.seq (.seq (.seq (.w4 302094159178825758 202738504637253951 309138103118274794 73763919429886) (.w4 140533415337335374 112669432825448766 37375331788984262 104084514544357642)) (.seq (.w4 118439154222171770 124315461063344158 216248414587656158 223424127889772202) (.w4 40328620013717414 45537624880651930 1196318058153114 269021313266024450))) (.seq (.seq (.w4 291123996821094414 237501518959550370 143201706644938762 237217677468700626) (.w4 297312211234003554 141656965801771038 142078778970279870 302094159175033514)) (.seq (.w4 130960809357774119 255793020191050814 52147734183090858 289428253306586382) (.w4 293516886040577478 292670854911958946 113227679551131546 237642488360407266)))) (.seq (.seq (.seq (.w4 141797342506583034 312230453816532298 300372428293737650 292672302466404706) (.w4 142078778828591002 265223719457104266 9225342980001022 41316084296781230)) (.seq (.w4 152073850731695222 141937165140697214 112805312526617770 312230346346400654) (.w4 265259304172592458 33149238446326689 232432250543742882 19501060665311322))) (.seq (.seq (.w4 138137102800457354 111679425499696262 140393695682826170 114071224263708614) (.w4 118433772614126686 19914949573643399 240594131807835114 261142968841866326)) (.seq (.w4 106752217721937566 111397211826097254 284924649394736074 302097354654945178) (.seq (.w4 152493451929492151 30616126973350134 240594750008533106 141656617900908554) (.w4 312234168964681662 173325816004578482 52707780762470890 127158784161159290)))))) (.seq (.seq (.seq (.seq (.w4 115619564060481154 4160992484205322 106749395665355014 112242160648784706) (.w4 152073850525128954 141938079994944182 104076513058824874 302096461314329894)) (.seq (.w4 114070992238582455 285209088103715647 129128322816745994 154041512611351654) (.w4 87720114908366714 64107599070958566 179376115924534966 112663840605937086))) (.seq (.seq (.w4 14144648016763250 15980321363656706 173321805457330078 312229581911165838) (.w4 41306463573581278 37370134774487290 17425483441573818 80716727184330325)) (.seq (.w4 44656681000175866 42995910632083426 216563274230074422 216528566634225301) (.seq (.w4 17384354854146850 269026325497846798 4152243398451610 70710236348678) (.w4 112239407574482954 140671760536770810 110133868645388218 173322548674895178))))) (.seq (.seq (.seq (.w4 104078986958805686 302096482680638558 80715739430429083 69427857784643222) (.w4 111256843625105382 269029301839662350 45387966845617406 222298352623882170)) (.seq (.w4 141943285636992058 284924649394735054 216845621083705242 71146874364956169) (.w4 78604007080658954 179936312938663002 33574100912244278 633333740142718))) (.seq (.seq (.w4 45811441888722946 151790554689111298 6123191030978810 150523324580560906) (.w4 102672247905259698 267896620240409554 114353540895280162 298014992547777706)) (.seq (.w4 65656729188501454 19915666764269034 197111942860177470 111676784048933270) (.seq (.w4 284924649394736006 173327745425411990 111396898266618550 141655896350327846) (.w4 92152206552014858 0 0 0))))))))
def a14 : List (Nat × Nat) := [(841,76471974190707963716911135),(2079,5172640914600732673229649003257862),(801,626459923727554157055404408863),(1709,5132006755333993633203282231164959),(1231,42374274409553145893614835550563721293),(1538,85742669971808023887103540749473759272),(2150,5132006736897616499048319084126215),(2116,1257823553475061516291234177162),(654,42041744266951889546210089345944387615)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 259557925310499385 254108903242138330 80435252143135458 2184242229086458) (.w4 297874834776588854 52146407054448098 284924649394079194 173327453367640074)) (.seq (.w4 111682539359115438 140393695682826170 114358737779363782 118433772614126686) (.w4 113365375312956550 45255024726446546 211890095064282 133074684967852750))) (.seq (.seq (.w4 111114714590154162 312229582053117882 219339983443397810 35962002986861766) (.w4 240733585043949110 288723831410722622 70301865226604230 53271374921926106)) (.seq (.w4 97742793440691686 312230440930315918 287606434677236106 153902712119038294) (.w4 302700372318556442 133075019963502077 67486024687490018 131106258347565134)))) (.seq (.seq (.seq (.w4 298015031165521050 106188640503531470 65657064171177434 140394339845211626) (.w4 106612880221867974 112804273270627774 141655896535404398 37367115475131062)) (.seq (.w4 26113282098307466 14847807199847054 110136003166149070 267897062651268806) (.w4 2188124905478882 141938079930974774 37369202731459242 240594178870021006))) (.seq (.seq (.w4 242178369125683098 165446510510285489 110127679519528146 288586508503945146) (.w4 296894138303090630 140389967638897330 69428304461238214 55946125963888510)) (.seq (.w4 275503217795337758 70301856636412150 140394339844687322 205379588636086214) (.seq (.w4 55952392402703858 115342817851410758 154041877671906846 129803596043979838) (.w4 121817837732823878 166985689486921178 112528068068446774 147425944428288582)))))) (.seq (.seq (.seq (.seq (.w4 20204237248471018 269021098644016190 143207642372702222 35825488520481938) (.w4 65661428101751474 106188460121590530 53271241794456454 52004123346535882)) (.seq (.w4 288590915311437270 141655690187968410 142078778970279870 37369293110054042) (.w4 240594178870021006 306605196731064714 54960151975231718 97751722757523702))) (.seq (.seq (.w4 133041649048424078 44687917224887442 312508905024067202 30611333784735474) (.w4 45388121565633278 41310694112821566 229197865445952630 112808439388901602)) (.seq (.w4 263816753528507494 37369293110054042 251958732128455566 60167086665303626) (.seq (.w4 52427263527552974 150522744607147466 270148583300862054 304627897763825102) (.w4 284931925288231118 101402616713257754 120263948447584534 141655617200394094))))) (.seq (.seq (.seq (.w4 312230453816532298 109427011508178090 12314888872067430 120304587353820294) (.w4 13721907275301261 69880176887536078 77900409691119538 240732348044871734)) (.seq (.w4 150520021573114562 295483117891035102 164173576606647794 251992940610524170) (.w4 120545436329773522 191054398274997518 251009869727470806 141655617342742514))) (.seq (.seq (.w4 114358737919348674 154041877654080682 52708334783897878 74100274097489366) (.w4 59322472741537610 52990402456126930 52145874581652958 142078778989938118)) (.seq (.w4 123749165330402406 91417960321983262 86348464382484726 52707780771121870) (.seq (.w4 111683892220200390 113509120258805690 302096375377896106 141661531356959959) (.w4 52145964824302603 106752217653776886 302097715407686466 54826389314900471))))))) (.seq (.seq (.seq (.seq (.seq (.w4 94369423116666418 91833678844200402 230461062586369718 141655690229519574) (.w4 102920017053819562 208926427246431114 60448424195983110 91833678780243874)) (.seq (.w4 123219242414836698 263816744910655330 63300166591123350 250869510107105913) (.w4 111678454999490914 275812760406396074 284927059042570137 55242163818011370))) (.seq (.seq (.w4 80862103168814350 140389976240884838 270190012560773062 80721125324298645) (.w4 270149386434972634 315044537791878358 10626047601475934 118434038969205094)) (.seq (.w4 312230440835681166 11751956255376423 105169531795478378 25687987038260374) (.w4 254110853381947398 19921392163553354 3170474104393322 199641562744949894)))) (.seq (.seq (.seq (.w4 220468511841650926 52144839401343866 140535386788270302 92821663096053310) (.w4 141796427668982746 312229581939740566 210898525873310898 154041864810074042)) (.seq (.w4 209350691748028810 240028566044348058 19914434295831246 80715404265852626) (.w4 151366658632780886 142078783234313486 111678974630101326 126422885401961130))) (.seq (.seq (.w4 172192830375657842 135039675235112854 111253914527793166 27943716608475402) (.w4 29062371038926466 263816749204046390 230601963256351922 123778979770601370)) (.seq (.w4 202771859523308646 68227065317623697 312230440803831449 64396006001770867) (.seq (.w4 281130664455505818 95774491559272606 67203827937910702 70163073415056982) (.w4 52144839374866038 112663784939659206 55805113663295766 110130492909358350)))))) (.seq (.seq (.seq (.seq (.w4 11755916178030962 210899810253082046 313885220040675258 313953513103494198) (.w4 217798042970817789 29062371038921182 135046216746339926 42293004879856482)) (.seq (.w4 492587664212466 225253676598887430 110132520147819066 151933156093002098) (.w4 142077795307950290 263816753528638566 11755018505489562 144609073061367230))) (.seq (.seq (.w4 312230801612934286 133459759819724650 129129100376474330 107317370886360950) (.w4 52707780928277382 147425308772864162 290983529694299590 11757015824146710)) (.seq (.w4 140389052944682430 114071224263708614 37367106815593614 302097702548477802) (.seq (.w4 178527129720626751 284932140036326886 264208545963379882 90855053213502022) (.w4 149683970815795594 153477712226491858 70700825026954 12321490229205638))))) (.seq (.seq (.seq (.w4 111678532161576414 61825903119110074 238940401653450526 262413695167569097) (.w4 316314246215703174 86345410582222306 90847640082646774 80862781784262326)) (.seq (.w4 111683510020803122 312229581939740566 141658718072933518 125299863134212374) (.w4 241580999162404438 355239017251226 4159278697746042 119560965535373138))) (.seq (.seq (.w4 63829693085196694 192602665248164902 55100867831076146 52432344658025446) (.w4 262414060166780458 114352673425531234 106754081568001194 151930738088020558)) (.seq (.w4 280704251545325466 62701353724873858 197106007185492598 136453290738387350) (.seq (.w4 140395173151317566 153475371470622662 247454492722007142 168392480214941702) (.w4 302553969959044094 0 0 0))))))))
def a15 : List (Nat × Nat) := [(2150,14081254461842201836717309522925127235970984253230000383921464483219750958),(1966,1718903132447559743148962349536089506060036596240459967227032037064720),(1282,4564037383990575724824706253291536),(449,42041399418950535482788619912231485456),(1959,42374274372409504290552180051014320205),(265,9334561466334210113567),(801,4564037383990575724824706253332511),(484,129363512154322929779310636),(92,5152227267935680904002496517890055),(2117,626468390156349615827389071494),(645,1332099955463249458459158470795),(2247,10304090550067519528071244868198477),(1697,1020130602565920824892102680715),(1935,626465669593550023763681558559),(652,5132006765310398886338402835709983),(2149,5522023955437054790832292977867337117119694154370804135521292474082508808)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 263816753528512917 64112296737868978 82124231009831378 52146115001781334) (.w4 112661663212445230 151930738088023914 272401572956016538 113092100421390266)) (.seq (.w4 302097354654942246 97748003459730039 215085623345558 19922787994108698) (.w4 144611259191726014 116462971175899342 94227491528841626 140394606214584170))) (.seq (.seq (.w4 37369254268571590 272401572768975834 302097702707335098 70869904708769067) (.w4 240028639062459234 151366607093174206 122653079863758746 281162640442855690)) (.seq (.w4 282257998700809541 20196424548683386 114355026941124406 116462971144440962) (.w4 94227491528841626 136453956540634986 140386785053581994 153478554040078278)))) (.seq (.seq (.seq (.w4 199466024259886654 140388627773327790 141658718143057862 130367409056452874) (.w4 52427401198501978 28789829476748978 116466089250718522 94227491528841626)) (.seq (.w4 136448252966670234 140389052833930814 113092100384165830 302097341835707430) (.w4 245238077877689919 141656428948168730 241407462237085002 129695730998509642))) (.seq (.seq (.w4 55667829351977758 246083529342263606 111253308843426658 296463860677809354) (.w4 79165947699462154 52711538980618350 151508525593329666 58337830052371002)) (.seq (.w4 108161048531503766 265650833329818742 142083052496035902 42717317622468542) (.seq (.w4 245239396540157058 312227258335436350 25692345277849994 123219594651304270) (.w4 80717976996092894 220467927734487290 52990299421613926 95211825056253394)))))) (.seq (.seq (.seq (.seq (.w4 142078778828589710 138559151915994290 302097341884998314 240731476010110731) (.w4 24567610257905974 83389511038865034 114353540895542362 263821950436053006)) (.seq (.w4 227115995877806010 269023280316221189 501014381530542 263813437713088518) (.w4 141658718056686250 219763205203074735 90009009185819442 120123288284760822))) (.seq (.seq (.w4 25544629400964954 227087284106101466 142078778828587822 263821950436052146) (.w4 242037618680070710 283519009639827205 83532318698176834 284928454891343770)) (.seq (.w4 52148799351622590 242002168086989038 140389052709543598 101405773545148358) (.w4 138559315144679622 141658718283834026 63230451904744590 11338020126130510)))) (.seq (.seq (.seq (.w4 219764137251897898 86767889379955630 220473970718478234 135463756069805310) (.w4 175292770236304346 111681633272142650 142078778970279866 37369254270804650)) (.seq (.w4 83527796097588799 86767889404074086 220473970718478234 142078778828594430) (.w4 312230346406038698 261176057311075658 111255529514012397 215793239320760250))) (.seq (.seq (.w4 206925879672243042 212445448481605726 32584110862044866 263816744910658434) (.w4 28788162067270750 60450807959978714 78892057628972990 140393695682561478)) (.seq (.w4 66782401482788806 178527374500463519 95639135696658462 106047323194596662) (.seq (.w4 52426335811603034 313501304709259414 142078778828590510 263816650411805866) (.w4 66782401490784186 61335579794409374 165860996241890237 35258582730607622))))))) (.seq (.seq (.seq (.seq (.seq (.w4 144890522295804078 117031066366576606 178526592791545102 229619416332443102) (.w4 61294506961869406 92256578423818714 32582319920056798 247769282526906218)) (.seq (.w4 140389971917999138 113086053070213062 111396816591979710 215825042462542070) (.w4 138564026696929114 114349593924674218 263820734959911930 240703852104716218))) (.seq (.seq (.w4 213854670176453426 280146665847326582 263816744855341254 247739691286335382) (.w4 213852213512180654 140393128815955694 114356955356663750 261141663209817082)) (.seq (.w4 138564370323669350 261181645063529130 52150555995212249 183593731001753630) (.w4 52292526321770790 140389052755020434 141660333054824390 183636457141111110)))) (.seq (.seq (.seq (.w4 60454634711090985 298582593858511006 52144826499538934 149678895217182622) (.w4 154323150802329546 86908115786467802 52426494736664522 130958782039921762)) (.seq (.w4 110268447062297854 109286016300031230 113509120258804838 312230346346400910) (.w4 138134229324071930 302101069802839614 186271514273684735 103797099664837278))) (.seq (.seq (.w4 52714219058300394 293516886042150374 274372022342328226 98167634550790246) (.w4 140389052771928666 138559538462527430 263816744935293946 274370878625390986)) (.seq (.w4 284929060462989210 52286616271915902 114072070212226150 97222471129566790) (.seq (.w4 138277835838658673 300129624075865794 90426900814304174 80856652783880614) (.w4 128564303586987438 109283044343880958 114352673312149398 101402500808510606)))))) (.seq (.seq (.seq (.seq (.w4 138134938180718434 261181645063527998 283096105874166049 220472866911883362) (.w4 137151210065038302 111679425499700478 142078778970279866 37369254270804650)) (.seq (.w4 148269901163044095 114070124559278394 79173700143878226 95351256916626310) (.w4 205374348775989274 43280001207962786 83392676426353790 312229285558290738))) (.seq (.seq (.w4 153616272197094578 106048719085965586 45107647206592722 7952009747562498) (.w4 151932992808615946 141796444886732698 60878105752442030 79172888363475006)) (.seq (.w4 98173222226953690 113090541466486226 113510782313759782 103838301313371238) (.seq (.w4 301820707168395277 110271659958408890 244538148594847298 106893375965433674) (.w4 111681194965142406 114352673310576570 154745595097976846 280421045485242182))))) (.seq (.seq (.seq (.w4 73401336833574146 493846166309266 353336431281166 140531018749772810) (.w4 114071159680470982 60878105752445610 79172888363475006 261147233742423514)) (.seq (.w4 103838301216246926 25271924933329569 235809684097537154 187258437369403230) (.w4 263815757067782466 151367792364954282 352086396965078 36239909716296714))) (.seq (.seq (.w4 225251468952273514 254489228096770270 274512192731023918 127298151298309170) (.w4 263815830080397386 112241636915088538 231835466198098234 112247280383367006)) (.seq (.w4 40325626314170430 265648745926952194 95351256910732618 184762357091082266) (.seq (.w4 229901110373715573 110414274174720570 78183070030692970 215683368614961494) (.w4 299568057008202410 151367792359179970 96702678 0))))))))
def a16 : List (Nat × Nat) := [(2149,1226135627571412258331500511781490730613072126451545915400),(1935,9335065873340766306335),(1533,96718530118121073362206751),(1855,626459926937652437243167981599),(737,247517360574300595157877231915354326643963789353073616785389654969953347868665686714055116177894447243271)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 71745312066437 95351256899721346 352086396968986 212525741573130) (.w4 140531018749772806 112242482978561406 37369254407774270 127262981154475966)) (.seq (.w4 35825741849892702 128429982665049387 187258437369398570 312234168936106310) (.w4 41451809699073202 7952009575989262 151932992808615946 230180153310941118))) (.seq (.seq (.w4 231835543466741314 12597423836731230 111680911679889482 33144200358595762) (.w4 220746752674825386 225251464657175706 263820528803713246 113091434663055302)) (.seq (.w4 240703366773411774 172196120215093970 127617241705685286 123923436588957929) (.w4 142782547804094942 19915658370552206 12596363952950999 127579141156179670)))) (.seq (.seq (.seq (.w4 127617207472823774 174875441214983669 39054732584357922 123078852928936346) (.w4 166008678759339474 80431717476671798 111114714590415074 113509107347162118)) (.seq (.w4 60877276662669994 280421045488651266 17100010717905006 71745320321966) (.w4 95351256899721346 95774491561625070 36521393299202074 265646297937025282))) (.seq (.seq (.w4 290415232589962570 141794159937133822 11759329506206090 80013056854398554) (.w4 113512835350071542 274797141345280682 129698759068683354 296467550235074870)) (.seq (.w4 109290869549635422 60872389055811518 58340024823652414 45106483390645714) (.seq (.w4 113090678849863682 312230385153803302 261139515851087178 301820577447649674) (.w4 129692960744612154 244538148609135334 137999388845081806 139823787937702230)))))) (.seq (.seq (.seq (.seq (.w4 41448683031036934 36522488477712394 42011516884813862 71977289718018) (.w4 95773860195012830 60873252444113558 265650833329818742 154749426448015422)) (.seq (.w4 263816749344821554 312229581939740566 144611220397558962 302101331698713790) (.w4 235948359992515839 40327133924885526 38632803699720194 52432915706744254))) (.seq (.seq (.w4 55811388518244298 272687437255221438 35822391734636478 109989755311953362) (.w4 153478554226855750 53554292138942858 65660856843830294 53273389250185054)) (.seq (.w4 107456501890745802 296324368772042918 284931817895567638 126456221986391926) (.w4 173884613676958254 141938084349019382 35821180579680150 137574303029597650)))) (.seq (.seq (.seq (.w4 153483759568359066 123751991418884318 62705799025328466 52146664707524510) (.w4 36107637862111490 45107754439868430 141938084327399198 153478927704728234)) (.seq (.w4 111678661084120058 123751991418884026 112381682830868538 140535189224235286) (.w4 142078778970279866 280251726282690826 268742917798823118 111678661084120058))) (.seq (.seq (.w4 113086985012187066 201861297465527474 153482552601807918 113510782313766358) (.w4 312229607709150310 294917006778238462 308540081701196058 228209614892762806)) (.seq (.w4 117586551848245790 113368799396175430 294917006789252374 66788908329666106) (.seq (.w4 137579096368417070 144611220397826730 35822391771071678 141655690191902162) (.w4 105911687240982922 153477712222034422 295058002154790471 228250240965347522))))))) (.seq (.seq (.seq (.seq (.seq (.w4 52709752129918233 122942964265195930 113510782336698050 201932330697034854) (.w4 294073677092950941 275354513103587922 88881885099919566 56092210821268938)) (.seq (.w4 113092100369484102 154041864810077758 111678661084120058 261146963165122490) (.w4 239155142513591334 220328100810129762 287318367863251110 52144847950518394))) (.seq (.seq (.w4 111677604412852434 153478927704461242 79490715790414106 53552940211308369) (.w4 36807914935488830 223424858118098418 112520573481718606 235806926649623674)) (.seq (.w4 277182498348276346 230605622648966390 157416201463857490 106612635420790590) (.w4 66360652985076702 295064912561243610 60448608957960234 141796354814839834)))) (.seq (.seq (.seq (.w4 144611250462597802 153478927851914430 101404716910317850 228207888356544414) (.w4 113510782541433042 113090541337250918 235772903231390758 122934559217884870)) (.seq (.w4 141796354661615286 111678661084122290 159921319617433530 11901008859696190) (.w4 190208367041646902 52144847964800526 54966993869283646 109286222435262630))) (.seq (.seq (.w4 113086899177066438 151366525386559766 130676808926302110 190251119174553530) (.w4 273529113285172377 82826556786937574 263819386285526106 113510782423342654)) (.seq (.w4 280282064708504678 228245641012387070 125609842694889605 43281740615582214) (.seq (.w4 130678320647569946 11899355278016526 65655152964077418 122935426628519774) (.w4 53276013565514734 91690475860067786 149678895252835450 52004123571981430)))))) (.seq (.seq (.seq (.seq (.w4 267902903953589718 228214532800454634 141797638896554206 114353545188937666) (.w4 42718240900058282 35822391771074838 141655690191902162 37373772731190326)) (.seq (.w4 2044444373918090 294778098977020106 288590915304890646 263820975561969562) (.w4 114071224105242518 37367106815593614 261143110627954966 111678661084120058))) (.seq (.seq (.w4 69286583425372090 110270216761968714 55946134553829790 45532565495026918) (.w4 499605664632054 236798690604291414 79168077845037394 128286410490972110)) (.seq (.w4 148691954667685354 112240983888563322 298013235812180154 141801714950282686) (.seq (.w4 114071224105242518 153478927633026190 196540995800600858 280283031048227994) (.w4 78575700038454082 23434391789308102 69463418824100938 112943284000457750))))) (.seq (.seq (.seq (.w4 97744734788586558 228356021784877262 40327133739159170 218130690147598) (.w4 34696212548878338 39061900997368170 141794198497591370 35818994443685042)) (.seq (.w4 55807050691317970 113510782485859574 153478566951849062 225532380426637242) (.w4 130676078658257322 287317191016388594 272964926502412174 228350326561506998))) (.seq (.seq (.w4 140389559702588662 37370216342555826 261143110627954966 111678661084120058) (.w4 151366263511125946 142083490434584790 110269184917479818 205408638481795446)) (.seq (.w4 198090628445831170 78886379536195282 52145097057832098 216392317325218130) (.seq (.w4 272685611986395338 151933087341153246 142077589293174682 114358737805840318) (.w4 42718240900058282 274564134 0 0))))))))
def a17 : List (Nat × Nat) := [(1330,4178651799921949035512661298118663),(1855,76472158991418921528541215),(1909,190088477535718530877491373991072293380370485756928006),(1937,347130056165915661798538447819111828783230),(1991,5131915151702309069624527454421023),(2094,104913621866774601720093423422963865314338670343698166225620647967)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 154041864810078393 113510782313766142 294819073011551334 103377889463176037) (.w4 52144418490092230 202178406648581566 114072057300588250 202213805684756758)) (.seq (.w4 36806531904250517 36380651515091150 112242396938180866 294361225170981842) (.w4 66360360818251898 52144856539924142 202171809425459402 153904756531990462))) (.seq (.seq (.w4 220609601583649050 113510782313766358 113086985012186214 126455998500635686) (.w4 131521706224058930 137579448414962210 153478554226860218 196088676726676734)) (.seq (.w4 191443617887356706 223426211035677718 237783582226056314 123779799988115742) (.w4 70300495144489642 52144847955101358 113930100212309990 126454688506123890)))) (.seq (.seq (.seq (.w4 110268408407854746 137575595852369854 220609601494126814 35825892287516246) (.w4 42717235878106578 114350349707841550 153478554210607786 259420546486574334)) (.seq (.w4 67345411649506454 230177281166606354 151930445991057666 191337367983131467) (.w4 168147787165010222 43277235293323781 168076204090789530 39056261599135246))) (.seq (.seq (.w4 101686260605460454 117590872505912462 151645101220894846 114353892983902414) (.w4 101727238988047018 52427126228197317 202169859531147210 129130844040007958)) (.seq (.w4 151649263083134750 196540995831930326 261142732631903386 37369254299239614) (.seq (.w4 202213805832604850 36806531904248369 131526001416930870 288020500469319294) (.w4 71977423802230 112241426275568174 267902903953589718 117592341506760782)))))) (.seq (.seq (.seq (.seq (.w4 268742174788491390 35826244488335174 141797342506587602 113509120258805698) (.w4 144611220397826730 261143093339948222 70866420552933770 269027459369209430)) (.seq (.w4 52713196743493542 149678895258208814 290983529922889174 140393695682568098) (.w4 114358737779363782 302093403187646730 109004580122432139 155308549553457078))) (.seq (.seq (.w4 270435774806558222 287323178175628762 294073144485683394 153900770800110626) (.w4 151930411642851594 302094730361900090 253962054130376199 269023297688243798)) (.seq (.w4 10351487511888002 12604206459982474 141797342532011002 114358737779367242) (.w4 153475534708739214 60875544927636574 13062621265731778 199638238375780825)))) (.seq (.seq (.seq (.w4 52429943600514886 287324316525200858 142078778856639590 83531060245236906) (.w4 56931016879743370 88314893661967262 79307191809017362 248896908945332210)) (.seq (.w4 353083074612350 12596321097679882 141796427676320762 153899933468265626) (.w4 151929419505406218 97745546607005594 88877435503577414 13019809054526150))) (.seq (.seq (.w4 272405962389392194 13054542464097534 11755156014965229 8095770868390302) (.w4 70300791451486134 13027505807230426 97744734788585018 113509107347164218)) (.seq (.w4 154041864810073230 272405378284592598 123321622810919974 131106266862649678) (.seq (.w4 65906263784230842 130114352823604210 129835072554083002 36808043827367226) (.w4 112526440316871298 14145348119894746 277049023701517850 115615848831852302))))))) (.seq (.seq (.seq (.seq (.seq (.w4 237783234452070086 121809475376585114 312234168964549666 151929419465691150) (.w4 154041877819229658 95917402296879006 35821180683750554 194429224565411474)) (.seq (.w4 106609044845957018 113091576341010554 268741642165488810 141653422597152542) (.w4 101445764122611978 115589199734703249 253967835159535782 302937828087369094))) (.seq (.seq (.w4 140526779667778370 263816744910655430 153477682348493978 272405378284592598) (.w4 36806487833150502 310827683215246834 77749683031514 14567380271959698)) (.seq (.w4 499618516114022 253968024259731138 141797342506583034 113509120258809162) (.w4 153478644236886698 303503968247054670 303540261804122542 55949866963111377)))) (.seq (.seq (.seq (.w4 262552053139050062 97744734739440030 257764714980252058 303501486943967818) (.w4 141797342506582350 114358737779367242 154041864810073230 302101220081339510)) (.seq (.w4 209494020203650343 121810467368535606 114780108521147766 269020153552373006) (.w4 277048993798619150 262549549099057510 106188460133517130 52144865146243274))) (.seq (.seq (.w4 112383422170072538 53131827177130966 267902903726572998 13026913105158122) (.w4 141797342663613910 114353545188941130 272398549160234126 261143110627954966)) (.seq (.w4 218217243716067722 122374641320528602 206256035711487366 12596613182068774) (.seq (.w4 123360117361411066 114358737805577662 160236976162967818 42293004930450670) (.w4 127437810952899154 236798690626834006 141655690119552050 312229582053117886)))))) (.seq (.seq (.seq (.seq (.w4 153475534708739250 138950312745962614 141655643062084042 138952374462259882) (.w4 171950710191890866 171918708261591625 99156198429237706 52707815099665354)) (.seq (.w4 284931925069202918 113092100410773398 95917401444819338 76217706083583434) (.w4 124485935652865522 25689850846583482 205943315802951246 113791131999469702))) (.seq (.seq (.w4 223423745696670058 127162774036349906 493012887864442 75383302463130) (.w4 277191131351161438 38639697137176150 141797342435941426 114358737779367242)) (.seq (.w4 11758617682317578 283413525364412314 302941019529745813 11758617845501806) (.seq (.w4 312229581939346534 140528823954640910 80715404218933706 261146963174164730) (.w4 283414452979834430 70442813098892633 179795858782094898 240034080771474914))))) (.seq (.seq (.seq (.w4 19921087062547502 122096409053561190 151371816757693822 111679533062885274) (.w4 37369293064966074 111120216511290942 80433916359149818 199884822205630654)) (.seq (.w4 55949484675500150 163326153848195802 130678123149985082 223424596124435114) (.w4 191478195490854834 218384268984802 36944821364266794 34696225568260350))) (.seq (.seq (.w4 116742281356581226 151649280156434434 237781194224636114 2610891505736862) (.w4 132646175880053074 196543654261624646 80715391335598270 153482784582338810)) (.seq (.w4 141797342506589438 144611259236813978 85471394339685566 97747384938466242) (.seq (.w4 130395475613911354 136454454840331754 170399874810712330 130399835085278697) (.w4 55803086346454650 81566387740280274 170399874837450294 0))))))))
def a18 : List (Nat × Nat) := [(1268,67795780044492947190138971753848307736),(1194,8722411688890207612492798363836555),(106,23203568804005734469566796366379892846832973561870),(1987,554659705303919121835177287711),(932,2599428237854144863720815119136044502037739505246795980829),(2156,347126898722035973045916463761673662504989),(1221,318541518264240646344071064882107508072477),(1991,9334894736554926227487),(1210,13829393141464739246724758913212861245523926767700883217734332750293632719691840898223391359644266719398983057415)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 38915038822862149 40322667206482126 237783023880309998 11893496932539550) (.w4 141796427676322846 113086053070998682 35821854792025278 312232296480444186)) (.seq (.w4 141660835599945486 56086007800242570 211461441438157530 229619326364225146) (.w4 203721068491381278 136448484725427254 35827219303305482 142078783160521830))) (.seq (.seq (.w4 116467704176350879 203721420872555302 86349177237605542 140528475998979830) (.w4 295345794832467410 212587719246028334 140389052879539982 37369254270799814)) (.seq (.w4 153478382428163878 302101331924946874 19915138657982363 106612553825193758) (.w4 245660676877388058 91693108722205286 290976348597324606 111678940112297518)))) (.seq (.seq (.seq (.w4 113086053096820630 253829588760855590 35821180645343590 280283031087157018) (.w4 287288695189741118 308006138851952090 83670427728676982 154041864810073190)) (.seq (.w4 23685116052441818 30479211817277666 125330382139231966 113086727499613206) (.w4 151511652315107342 34411769762484438 40328108895567886 774801383162954))) (.seq (.seq (.w4 114353502366669438 130395445529347066 237775988765824862 257767747335163838) (.w4 253964704113951782 12604056414789166 113513097394460570 238660279801417658)) (.seq (.w4 177407887014955965 264660933591501558 238623884086809018 210476347783187162) (.seq (.w4 40322667172927694 230598377075835930 257767966401040606 12604300973120562) (.w4 136449146079745946 141655690229125402 312229582053117886 272398549130874034)))))) (.seq (.seq (.seq (.seq (.w4 119668538377314078 61855090411508742 91692146563028102 274793336917132986) (.w4 128149233563274658 210476472337372770 113508119412415966 136586825624527530)) (.seq (.w4 52426494847426110 3874900308205346 17100010715807890 71745320321966) (.w4 95351256884648066 36521393299202074 225251460362076478 142082601376354526))) (.seq (.seq (.w4 212588123222117494 113086895023791902 210517317486838822 91692417309416629) (.w4 191581705374860986 11899355178534690 113508192500518306 114072899263860522)) (.seq (.w4 142082601376358462 52151797206812282 95351256884644494 113086894904647706) (.w4 210477056430900262 280286759173820214 205374082488017578 113789624559015854)))) (.seq (.seq (.seq (.w4 113369890214843214 274511905053805486 83108388235706714 144611259051740194) (.w4 169241522142119102 272401577010859178 99010852562341786 40329848184966086)) (.seq (.w4 265648745926952194 141656428855364750 137014368163924958 312234671589365658) (.w4 205409582347428234 54959735177677150 125469959910924818 128144848272690338))) (.seq (.seq (.w4 230182924809474894 95072157139666126 41453613570657246 225251726683734030) (.w4 99012059457323010 65515330281212646 112242435693807226 290419914005349842)) (.seq (.w4 154464085982909130 137012113323921678 272405962337095446 37369254299239614) (.seq (.w4 141797342534896810 114358737779367242 11901793643897226 112527342399196278) (.w4 274271399711804450 186271681613339201 237605681565076630 43283596116690022))))))) (.seq (.seq (.seq (.seq (.seq (.w4 76212081591418 113651790606568610 31181722585861050 114353540895280866) (.w4 153616276648169270 99011818940862542 135890602778233798 196541077195134826)) (.seq (.w4 136871530414148762 151511957252279466 274271399721373910 84795575934066297) (.w4 128142593463091210 252979060769495298 114353536570035326 280421045503070286))) (.seq (.seq (.w4 35824127040622358 111678661004826066 253020038979588026 110275074280589673) (.w4 113369731301051534 125469788239236014 215119782961682278 312230299173461618)) (.seq (.w4 85642242862679234 52427950763739878 196540995683950370 141655690191899742) (.w4 274266821390306942 220791154210316013 140533183308832825 263816753528508358)))) (.seq (.seq (.seq (.w4 112241598183020735 278634261989892154 109423777479331057 125473980082984931) (.w4 44689459090885694 204424412429751618 278596423312542846 183035904942213434)) (.seq (.w4 111399719988429894 114352673283836962 136868515533885238 58340381318122666) (.w4 52427950762428258 71745318756130 141660333072390274 29207853411180938))) (.seq (.seq (.w4 201606467220735130 255087082165181022 141794112791446598 136868515349602986) (.w4 280421045477641386 42011151754789242 3878490868352258 141656429026148354)) (.seq (.w4 215156771223575882 25970239362895177 154609500546339618 119671420122239278) (.seq (.w4 206251555938305702 110840141675830226 128142090912602810 114353493620364898) (.w4 312230299173195570 58340407087927602 100418227369739926 33144110413055442)))))) (.seq (.seq (.seq (.seq (.w4 70487106325746 263816744933202050 290385993526349722 255230860589075598) (.w4 130534615331052614 142078783219900950 42858055155912642 3878490865995570)) (.seq (.w4 263816568918573058 122767645044182970 226380418523667518 112241598189738074) (.w4 116610378844676154 312230299173461470 94367967140709570 49610083018016210))) (.seq (.seq (.w4 263816568918573058 85190735653310394 76775665126279482 47221080254255986) (.w4 22733148295070742 113928502255750230 35818865715386574 111684566664154898)) (.seq (.w4 114352673312018366 136868515533885238 280421045503069354 49611375584019578) (.seq (.w4 263816568918573058 237075856727183290 263814365454601634 122798644882343699) (.w4 239190093978078702 280421045503066466 45111950830405970 223421886009509058))))) (.seq (.seq (.seq (.w4 114071911203537914 135888781663339642 137011215658847410 111399720241013418) (.w4 263816744910654618 130540452279912787 116605967820589050 278593511128369490)) (.seq (.w4 183035922074240022 196544075082302534 113508192518867942 42864093716745394) (.w4 52426494782541618 71745318756130 141660333072390274 113091429301330454))) (.seq (.seq (.w4 141656429024843746 135744788717176002 171460011365829962 113089785405446434) (.w4 291124353137581118 52427594315534130 220746752679026466 302097341884993302)) (.seq (.w4 265927880364562723 255200367388197198 71568996530193254 64107598986941834) (.seq (.w4 58340402794143530 172336883715605970 269023267582447514 114071911207600238) (.w4 70800520711346 116889730 0 0))))))))
def a19 : List (Nat × Nat) := [(1404,347126898377145868731391947536552096800814),(810,1139472833299562527),(1568,34495602765),(1583,497690585182523229426546221062),(1979,110510180245511),(2181,77378853351626293782200351),(850,62266800991097512650031135),(1528,62266542407908911825240095),(1608,2810200183376481139142804533943248360865013818),(1889,517271070998151636236469218704181115985927),(891,168383807695578740174108469616972782920287036149022751)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 135745630520151829 136588998898814282 312230299352897506 201610361679879498) (.w4 145177310067494526 171489525309313042 140531641427103138 136588998898817314)) (.seq (.w4 135749517457299426 45107879279791434 70486868951982 280421045477644418) (.w4 136871354344080578 312234168964419526 82230055607274674 201608842290989070))) (.seq (.seq (.w4 299284957393035574 46098135364603426 263816744929401562 171035256240013314) (.w4 130256567980591690 263815830101625566 106048693358627994 52708605569336786)) (.seq (.w4 97927326939810454 72558750393369853 52708605384919774 222438510289552226) (.w4 48350536621950658 48488482247478414 171496744947485862 52424716614174082)))) (.seq (.seq (.seq (.w4 263816749362780290 136870688787336346 109146563072822274 38776586109393306) (.w4 47781758160404886 222998556772472826 111398057933606066 43531184969679682)) (.seq (.w4 234223695467057170 44937593417699326 74472847777046 225257138342134626) (.w4 43565401664199226 113512835406827450 151930742312608426 111675555854487778))) (.seq (.seq (.w4 215963056753935438 114356014664582066 29347165921021850 160230423085881859) (.w4 70868671969828674 134478593584078662 202310365129804942 235108839831178358)) (.seq (.w4 41031877725591810 50313654235104258 130963382126052738 141938080138595582) (.seq (.w4 151507387391221066 109146563073216718 38776586109393306 45248388981004558) (.w4 222998556772472826 111398057933606066 274655051002381122 171488786367845962)))))) (.seq (.seq (.seq (.seq (.w4 237921575267532802 265926922402077286 42152211391911930 225672569051219070) (.w4 11752763568494786 113512835406826526 111397203210740394 142078783161176286)) (.seq (.w4 492673708491951 219346713774594258 114352673311884282 142078783161043970) (.w4 144049228279874779 144749839451393058 176421436236825670 219316072809734))) (.seq (.seq (.w4 312230445303535878 265963004519845042 229617629876126937 114350302562164118) (.w4 144049228330861787 49048348508357986 312230449522875782 231274994286661530)) (.seq (.w4 141940751494746122 48491274130198527 265923868656865278 114077262942638014) (.seq (.w4 310510200230711194 144510267217091130 254242609915298861 254282076464419302) (.w4 69034381654167813 94372468188319850 221029825571129090 111824483693305262))))) (.seq (.seq (.seq (.w4 28928402302111426 49757640756757310 108161044163005542 142078783161176286) (.w4 263815993238425430 221072629037731770 110410769397518061 313494346670347962)) (.seq (.w4 31880964688906102 111678587913831222 151649267480858554 151681672895729562) (.w4 53554834349821433 156293552867054038 193729862361879290 60308154882394918))) (.seq (.seq (.w4 239044679336265170 77294500907334 49335836256308302 33285457570107606) (.w4 221028231917798058 120129060646618806 138137287346032998 141655690356658018)) (.seq (.w4 312230402391871426 142078783161175218 12033379536145446 302094184942862686) (.seq (.w4 141656909985912971 131804631904525642 152074907362596850 131845061496475546) (.w4 131803941487845609 52427448259380698 151653201659103250 45391239566919350))))))) (.seq (.seq (.seq (.seq (.seq (.w4 14145386743137238 41447205375640906 141800031158078550 41024980046119734) (.w4 15980325771352238 41306463587208194 142078783049374114 41491593972227402)) (.seq (.w4 122521108339038293 124345331319115154 44967060142228634 31884052797528238) (.w4 216947729532388238 15975115871028606 775583064327434 41026251313709058))) (.seq (.seq (.w4 113084640135283862 144470457068755082 12596329489039710 141938084317826082) (.w4 114358737779367242 151507207024348330 42158993235447706 3170314209304970)) (.seq (.w4 3878490866783842 220748350360716922 141656042386824994 67804620915547466) (.w4 235770575180333145 113091434663059074 140530709404129870 124876568475799494)))) (.seq (.seq (.seq (.w4 115760469081266130 115195788302126399 116079396169780410 118995219353376137) (.w4 169803419793558738 217094806394967046 13300124544341126 66498581364277438)) (.seq (.w4 220748350360716922 141797746273361698 151509513540014018 67769436543451226) (.w4 189228045194395839 54256709171614122 313495304597210570 138559980860409718))) (.seq (.seq (.w4 28923621940068542 263816744910652222 3169894297838250 159070615446425498) (.w4 54256971174059702 70862916934770278 123217515844281038 239045173280313274)) (.seq (.w4 132899975187991654 206958318542197750 70159942276027166 141657060403643858) (.seq (.w4 111398057933479242 239361338566187658 41026350097702165 229198045887530046) (.w4 312229582053117890 222998556783612130 75545182775086258 35818865672914297)))))) (.seq (.seq (.seq (.seq (.w4 114358737805712210 239327481459153747 54825852506145334 117027325514024630) (.w4 224973103646051978 49609966830946026 243125516623479650 33291925850883134)) (.seq (.w4 225391094294053178 221028322161924290 141797342441840006 114358737919348674) (.w4 140531022962429098 112526417691381702 35825028993715350 167833408440831874))) (.seq (.seq (.w4 3170620253345378 111397211799882786 140254031936425882 106047477867160234) (.w4 40329848184966134 269023310372340994 138422056453734510 302096500071403450)) (.seq (.w4 83389197649875619 89866012541650410 251153149867394774 112239953231814718) (.seq (.w4 139689939502043194 10626047644209162 54822373564809574 140388979792217782) (.w4 153619695283670938 140254031948091686 59322631733191338 280421045511194290))))) (.seq (.seq (.seq (.w4 70487106325786 263816744935561346 44933324288101546 217791776613537962) (.w4 254107709243464050 201610405604950842 109142280852278950 45114574957775482)) (.seq (.w4 8937236400899242 52424716614172782 42155102123923586 141938080023252890) (.w4 114071224078638410 20196626519590063 65237308496612438 107037515174580106))) (.seq (.seq (.w4 250732964731101214 92679426578517670 236231475544792126 219347585431965570) (.w4 288582338015074678 278589860451388558 297033206101254202 109286883938865234)) (.seq (.w4 263816753528639418 136870688603054762 106188155186513870 99152479025563098) (.seq (.w4 42159572973192682 139726360844373910 20199753186872825 152211650410775094) (.w4 149678538775528734 289329920091427106 0 0))))))))
def a20 : List (Nat × Nat) := [(972,7600896290026601005087),(515,22298975115548297728669949702512341554777306108086493882318906),(309,110621361628248928200278062),(1664,23020948036966161024674915840517269696029825163293),(1253,10552091602945956896775),(1023,4538376466028409643015),(1889,23097872032530775553957834808742895644),(1026,2555821321751325285601706810507271),(1806,2474686732181540935071591215349767),(22,34154995495460441906470919),(1683,497693908806032321289421840412),(2002,42373321037255085146274905311568044060),(536,2810083112782346171470797152468598336115818527),(1748,2810064056471338100492664047850662600351383559),(670,4178520563164035162076627824009244),(299,510073310527258873375935119391),(992,510068777055435318516529971231),(2055,32949252517524590721375814684709344787621303511235730438626507123334701038027711597735927007295315974)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 261426591357542429 215965152910182726 177263082253649270 33293764121403482) (.w4 36105902461748634 492604831761350 9359332894375938 2047374640218366)) (.seq (.w4 141655690354950346 114358737779367242 52709430006058078 53130027588322774) (.w4 284924640804538790 11754911157129110 2085097127871566 128565733640577265))) (.seq (.seq (.w4 263816744907505738 52567060431439782 302094640154479262 46093973544015951) (.w4 107032897984989362 35825801960820294 113933819514394726 17523344320824694)) (.seq (.w4 36522488477712394 218922091830647154 117031508939573574 138564950285816750) (.w4 278596895506241806 38774073544478942 111678532153704782 312234168964550586)))) (.seq (.seq (.seq (.w4 79169014161804466 52567060464862918 284924640804538790 139686293092893870) (.w4 66782101016970319 263820962584266278 52567060431439782 284924666575129246)) (.seq (.w4 291405823846719014 302097354654944358 120121080823586579 279015912537130982) (.w4 19921701247066818 269020724859969298 141799825103585286 86344474289310898))) (.seq (.seq (.w4 95632710376426274 52990402456913386 52427366834177502 271555533110052302) (.w4 140389052962381878 278594086722146246 302097341884998314 285348562772728071)) (.seq (.w4 35958804232739326 279858533665543498 225394478504939078 136870542720567622) (.seq (.w4 52707909588944806 53130027588322774 263821950436056994 278598712545841082) (.w4 302096426943582102 204283816834013447 80573897903244250 117027145240349734)))))) (.seq (.seq (.seq (.seq (.w4 283523459217955910 225391682482543698 151371670728679514 263816753528507494) (.w4 62984203001209514 42159572972668378 38777440929255318 242983284400363783)) (.seq (.w4 141656927248909262 110132807927664578 142083301353655474 55241346467070506) (.w4 56795265674086642 261564287971957690 147848070865551710 143628205638881394))) (.seq (.seq (.w4 19495558925979886 109291578445074262 53412507630505918 52708051345409790) (.w4 52004093288711638 288583815501776534 141656042564292450 111684051318807882)) (.seq (.w4 284924657984932342 255131101295742870 499571310924497 113505800149598214) (.w4 297593083839482934 279015912537130982 33573237617533634 2188258048673566)))) (.seq (.seq (.seq (.w4 114357749849719614 52004093326068118 288583832682170870 52427366834179502) (.w4 271555533110052302 139683140666072146 140389052962381878 138560234180775878)) (.seq (.w4 302097341884998314 66784798247526739 238205262234848366 233558275004764186) (.w4 20477362809536626 298864266386014558 83536858465637706 291405823952363046))) (.seq (.seq (.w4 141655690187968354 312229582053117890 56367509549943986 53272057821726170) (.w4 52848544016172518 139686241461804962 142081373153592398 83537076415340938)) (.seq (.w4 267762458354849106 91553075596694546 117736012361173578 109286265511546050) (.seq (.w4 79166982639783066 72270420489603710 140394339844687322 3878491036389318) (.w4 263819631230255106 113089570542920362 112242474275119162 104890466444845138))))))) (.seq (.seq (.seq (.seq (.seq (.w4 148832275723651146 97608103315841306 290274521010217210 44651905145970998) (.w4 113505392123649058 96759958975185463 79166982781733990 106189404986477238)) (.seq (.w4 53272165195908570 142078778989938150 111118025097318482 124066785564102034) (.w4 92682291293133630 214135883251649238 113512835553369122 106188155172227022))) (.seq (.seq (.w4 53272165195908570 142078778989938150 224834874303907202 113091456137894462) (.w4 253442251579793466 127300780085286853 52708605553876002 142078778989938134)) (.seq (.w4 253442251574288634 187395687524278345 56367148890917990 140394339844687322) (.w4 163611123932958662 204001538500136838 52567060420435274 204038509643374498)))) (.seq (.seq (.seq (.w4 204002874246762085 141940540925746210 71882762165578 112245360570341506) (.w4 297035327649292370 181203460387873162 109429287913852518 110134860925703374)) (.seq (.w4 236227880825463034 17106298755292638 73794085912686 154466130397306938) (.w4 225399894520566066 94506943695094862 52567060420429354 111678532091322274))) (.seq (.seq (.w4 140393695682826174 114071224263708614 131907498658828082 298720874676690066) (.w4 137856649899607466 38495042413594898 237637467572077642 290279571725949118)) (.seq (.w4 312234168964685906 45111950750321834 196540995762978818 141655690191897774) (.seq (.w4 124170024880770226 298301066408072894 71850191188500874 121671065812668938) (.w4 196540995803090346 58340011911875738 71745542358482 46093027566786690)))))) (.seq (.seq (.seq (.seq (.w4 249603469767020222 275073094054119134 58904890249121146 89299544875271934) (.w4 251153746885806578 38070678260482402 72699616729566326 141938084399356514)) (.seq (.w4 136870688787340618 153760192258316138 36952148464436858 45111950669055098) (.w4 196540995762978818 141655690191897774 142078869049773234 148554115372917130))) (.seq (.seq (.w4 60875240859437234 115725934286277662 111257518057920954 12174173010073278) (.w4 312234168934272038 113510782407871658 52426494808231014 220746752644685602)) (.seq (.w4 79166759338709202 11197454423360986 151932992808615946 290415232559292034) (.seq (.w4 141797355418356878 231727806369866122 58343740030260446 142078783280711122) (.w4 95351256899723326 187999319323254810 187961648246361633 136870688787340618))))) (.seq (.seq (.seq (.w4 141655690191902162 183739527704150126 187259614282059982 140529833399487606) (.w4 148518971870875590 236934956992890650 58339865880632962 79166759458899410)) (.seq (.w4 187260052355876314 140529833399487606 121922236566540230 263816212344019386) (.w4 256357360610937998 162451983182403982 187116789410892130 129695872892602674))) (.seq (.seq (.w4 274511905038470354 274793667614022042 263815757137646794 35821171963929258) (.w4 141655690191902162 52427950761641594 220746752670375714 60872389082419098)) (.seq (.w4 52708605435650110 302096470030224022 82686734183074535 113508703623780266) (.seq (.w4 111540151534586938 115482932514852754 11899355325598846 114358737919347746) (.w4 111678661084120058 230637894942658490 108299196015385773 107056322))))))))
def a21 : List (Nat × Nat) := [(1555,526795988091161062029420890292091527340045),(138,34155327590906860818128902),(438,8356897506845439143082902542229532),(238,6510970429578382434513006228504587),(683,209827042903045126330677529032501315916785832525212760554194583610),(141,4237642525238204343486008197812446806713835565),(299,62263849160745156172267551),(1018,4178674082236938883963178250092575),(1455,40378443223344756794429895325750582453708360220688),(1628,4178674082236016524240395124031519),(697,280426070725812554328373886954071373856799),(1638,107210017358252980171622251040701263430083647393250276953102732324858457481245),(816,4460432188866938678950000667523360829982507021)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 123081983862577365 195139565024251266 113510782476819786 142078783151475814) (.w4 260584575867983275 44656921667772726 111115612209349846 116891608937996578)) (.seq (.w4 204844589217419090 280421045477645642 71745451656578 113510782313764994) (.w4 109145283163393126 298719275874492810 195135858557259330 493923477954870))) (.seq (.seq (.w4 36523794232052290 60871873763804634 113091434827811958 143345420556245362) (.w4 70158271490360578 220748350360716922 154886319798427426 312234168964550598)) (.seq (.w4 196544079450148018 141655690191897774 198800143123194250 54538192738387458) (.w4 60448703567300058 274967923120085642 67351278487543401 29626741572208946)))) (.seq (.seq (.seq (.w4 175157263967657370 45107879201936966 12173794924627066 19211854945917250) (.w4 140389976241019278 138558584907435186 217231618289640106 136869644951814206)) (.seq (.w4 223702313011709722 138419243488841134 111678661084122282 141660333082611514) (.w4 249704677627987118 88737793362172850 92395958599225754 62981887959828966))) (.seq (.seq (.w4 52004110461109886 274939378936782902 63966376137924206 2466666399074526) (.w4 223710061124583486 138419505362830406 263815757100945250 114077262829260694)) (.seq (.w4 196540995753807666 141655690191897774 239044305697149007 87477134626064054) (.seq (.w4 149957879113123274 147570564694085790 106050948216983642 280139570511940006) (.w4 109990683049921638 261252513247070058 97077039173929670 237078095298500521)))))) (.seq (.seq (.seq (.seq (.w4 52004638958885514 196540995689713558 109990670138281114 144895747981282362) (.w4 108305277840720874 35679090092870342 237497962606297686 11898951564336534)) (.seq (.w4 79729945635261870 138419505320232006 312234168964550498 113510782313761970) (.w4 110130441286913126 145455154782373738 113367498054114686 35825741901136506))) (.seq (.seq (.w4 141655690191902162 70159676009679926 45106998786721234 70723021203111938) (.w4 183736096028656207 237638700341594822 20762093378011490 66789466855247814)) (.seq (.w4 71745451655278 113510782313764994 79731276946148454 60871352808605658) (.w4 89307138594249698 20760370866227394 142078778801588442 20803183113997482)))) (.seq (.seq (.seq (.w4 215689183920326861 110276925384625294 12462691685046882 278596010848885254) (.w4 83528874219999438 20762990876238130 58335807076897874 280426182253019138)) (.seq (.w4 263814460144947282 136870688603054762 113506070884320250 302097500685012070) (.w4 113085486298072939 302095439036483042 60872414990338255 298301068646096118))) (.seq (.seq (.w4 73403410499477898 110271659759968642 289146533640080034 83394179648390350) (.w4 141936147228462170 196540995689713558 130818852047228058 299005927402967346)) (.seq (.w4 52426743845424978 220746752674832162 141660333073565902 163474028515402122) (.seq (.w4 49191508173062482 290416018540136690 183034448900464366 42011516857293006) (.w4 220747925158954106 141937942580366982 114071224263712074 42156875717611314))))))) (.seq (.seq (.seq (.seq (.seq (.w4 146863892087377050 215261782097102698 111258965455085802 260723415136403810) (.w4 263816753436891746 137151115603681962 146868702489940050 45111950696714034)) (.seq (.w4 196540995762978818 141655690191897774 78289921504513202 147044710384994610) (.w4 64250458224790897 19641927123931658 140531074416184382 280421045477642182))) (.seq (.seq (.w4 45111950661977210 196540995762978818 141655690191897774 132085614079839410) (.w4 79736920475111506 263816598905491534 222826660629907306 201185414400515822)) (.seq (.w4 79731268515074130 136871689502658362 71745451657422 42156875717613698) (.w4 114353532277296282 81701563217778263 201193343057600570 220746752674829394)))) (.seq (.seq (.seq (.w4 196540995684863154 141655690191897774 12462703568986506 312229582053114414) (.w4 86349121569857823 52145341880796870 293516886088549850 142078778828595106)) (.seq (.w4 186272531070028826 112522613480033214 156573417397355978 19355246784356038) (.w4 111682436404284558 35821180553072534 138558584948329526 67205451438826154))) (.seq (.seq (.w4 140531018675586754 249318305424674758 138419316542344446 302101069802834978) (.w4 249318305424671058 130965336206806050 249355968123834206 200626475974987257)) (.seq (.w4 37085563026868610 172758932710950354 10766789488613610 141797342506582354) (.seq (.w4 109987440325369162 186274095476937519 102249013159334830 78886010157206242) (.w4 97042340117815870 237220473464095270 54962625761579822 109285960521156470)))))) (.seq (.seq (.seq (.seq (.w4 113509120258804838 138558584948329650 117025409889149610 263816646144368926) (.w4 249360864373051322 141661690442486161 275924269712383306 243687551762506298)) (.seq (.w4 186269826368864594 106189070130158902 85781421237406442 52710967588751270) (.w4 293516924965029318 117025410085494690 130958760775065886 79733926938087262))) (.seq (.seq (.w4 196544384348786490 111678532091320170 142078778970279866 136870688787336346) (.w4 256775700147504303 124204159933808878 196544388824500498 142077894035579178)) (.seq (.w4 142922383448018022 140249277408022510 42999256488682154 8936987350732594) (.seq (.w4 42858789510119426 263816744912880814 97610305479090570 250727269519136954) (.w4 12603811458911910 142922409191476354 298998106244059110 58339866069766034))))) (.seq (.seq (.seq (.w4 280421045523647430 269023310363296890 70486864105294 42858888217696386) (.w4 302096500071400622 131949046906915831 236230818404703674 52568877186226550)) (.seq (.w4 109291355140333294 142078778856771518 70159353858428818 280421045522074366) (.w4 302101069802835806 201606548828622739 312230453816397722 129550161659105074))) (.seq (.seq (.w4 280421045477639366 8941037681577242 138422056453734510 263813708304682938) (.w4 184123108112403626 120966751132652218 109423764426921026 137860579783937014)) (.seq (.w4 56226406865502462 280426182253019138 138419273459110182 109283946090529990) (.seq (.w4 142078778970279866 72413506205879466 168958745673926838 302802476676353542) (.w4 58479826123950406 52567060464863434 139120628639009538 3935))))))))
def a22 : List (Nat × Nat) := [(1953,23294979593974678868447809418832192308036193853450),(1043,62266025899080895271747615),(689,735051788099452028407825700078712920555660),(563,29730873421),(1044,8965456454989717596951997230301242),(2119,309519165960682793418436632593),(299,927803650813149215),(983,119139086319212453941539388747743468052361952805487933786478217463031256907312812411914294996638445550721695534759981)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 141656441800560477 58761969925071242 255371563524102238 138419329421607334) (.w4 288586972399075390 144470968218750066 306458674826515286 149401676593957718)) (.seq (.w4 92819073056969274 139408030733110714 111679356815084810 114071224263708602) (.w4 42155578747064598 55522861202474442 52567060450708094 302097354654949282))) (.seq (.seq (.w4 83388755268243307 302095409108420782 125050414635976883 78218258865786810) (.w4 78184650523877093 140393291879613938 111398405838409670 169381416622984270)) (.seq (.w4 60026173091418650 83392526251395150 78322862605796026 155727055439072334) (.w4 189505796281278474 60733541381906478 92966368955796010 111678532156596470)))) (.seq (.seq (.seq (.w4 153477721003200442 79166759301481646 67908614915819050 60166880491277258) (.w4 53271374921401802 52285576854570470 42858901104435106 131071045007508286)) (.seq (.w4 251009822588477906 312230441083412466 52709073498870026 52848544016172502) (.w4 302097354654949282 255368626008531375 114353545330367574 131491792815064258))) (.seq (.seq (.w4 108305290629030318 312229581939348070 58479825917513994 284924649394735110) (.w4 303399077639557014 141661930957377165 130393349771010515 144473433682550794)) (.seq (.w4 149401676593957418 142079259906086198 114352673311755366 111398423018278058) (.seq (.w4 52708966133859786 42155561707963862 255337754869965482 303364713584856070) (.w4 111397186056294742 52567060433274494 138841868162768802 312230801861839314)))))) (.seq (.seq (.seq (.seq (.w4 775526283969710 25685998258033458 111114697454064154 144469422066041386) (.w4 91552852230474722 289435490560576630 118855641599905942 156152149721419350)) (.seq (.w4 141655690369894866 153478927704728234 52146638941524250 55523355133937094) (.w4 73255466908321674 140394339845211626 156192646978932678 255235228352585737))) (.seq (.seq (.w4 111679532892623950 289885349563928506 255235228352585737 289853622641429718) (.w4 153477720844341190 289888278665036974 158549561778181633 48172245025360114)) (.seq (.w4 46092556242059286 115898204428239578 189504920112793222 62033447544489662) (.seq (.w4 109001191183941913 287741246112602486 152493451704868942 141655690187968758) (.w4 62984709833035710 52567060453983786 92820709470576546 112246978547655050))))) (.seq (.seq (.seq (.w4 141940974833437838 109006103551779210 108299183074382730 147851730399068166) (.w4 290983538340597874 141938084289907746 52708051309102846 142078778989938134)) (.seq (.w4 80574103106724234 114353532282801390 9922588054196490 142078778989939766) (.w4 312227404402331930 125334114408498915 174170280638876162 140950486603342342))) (.seq (.seq (.w4 47639976995000806 229331739422687634 141938084317829582 94507145482935626) (.w4 288587942965478874 175995053214600370 19496804466233330 140394339898163482)) (.seq (.w4 142083413137625370 312227404401942994 55241350957474186 109009179870563414) (.seq (.w4 44970547547541474 634695245304270 242990701809172482 92544242508563662) (.w4 304631664539011626 114071198335307706 52709073518268682 52004093316761046))))))) (.seq (.seq (.seq (.seq (.seq (.w4 187541621862368450 152493730926501898 109986649963040754 142078778989944878) (.w4 312227404402331930 169386017697468655 53552433350777538 123501902984320118)) (.seq (.w4 263818205183150610 52567060450708094 102109538274183226 88458521649815586) (.w4 123359241122809290 284926453374848954 154041877683965846 242990189700686218))) (.seq (.seq (.w4 53559312928047630 140389967631943666 52004093294481350 285100588435572554) (.w4 123497942787233013 160622421489946554 188803066596624526 71380474467022)) (.seq (.w4 164174843708906234 118293361594927570 152634459833699762 9930799777648626) (.w4 153899933468266426 86348464301084954 140394339844163018 111676483495595974)))) (.seq (.seq (.seq (.w4 9966022888722282 130396811328295321 289849160176438926 62981312524652474) (.w4 140394339844687322 70869869420580806 69568049633366282 149401569324113842)) (.seq (.w4 92819356601225786 141655690213264710 52004093376139530 52708261776262782) (.w4 53130027560404438 110131420538281890 128818712599397942 141657438295622586))) (.seq (.seq (.w4 224301679987596618 126174957240390169 111114697408190694 219483534115545098) (.w4 60733541489643530 292807769844943430 141655690374225954 153478927704728234)) (.seq (.w4 53412507602063642 94506917860673278 42856186603964234 108300196937141306) (.seq (.w4 58477712806450830 140394339844687322 261531638876671942 287745455128907882) (.w4 285914407639390014 312230440883258974 52990402495451402 279998940461729246)))))) (.seq (.seq (.seq (.seq (.w4 52567060420436014 42155213662658466 83529817884959114 305897082155633370) (.w4 312234168964417118 52567060431442186 138841868162768802 289850143662607418)) (.seq (.w4 222721823562827359 83532258541636286 136027024046623450 113509107347170074) (.w4 97322917498261770 284924649394736074 97364376849420182 110129195684008889))) (.seq (.seq (.w4 224301254890915759 141656171149723821 124483332951803979 74662120397147650) (.w4 72411810785856518 72445930052194234 124487284171932601 42857964802739714)) (.seq (.w4 168955421462530211 80293123033471206 69174685360393302 144470452929503242) (.seq (.w4 174165758120496098 292807769844942526 83532709557379106 141655690172631770) (.w4 154041864810077514 70300297479783882 99152801187170506 88455218730305002))))) (.seq (.seq (.seq (.w4 52707974208752334 142078778989938134 114352690463442114 72453841317470890) (.w4 139260541668367033 114358737919348666 99855698530176887 240736642928154194)) (.seq (.w4 197105912749297942 99891904984189334 227370219270505401 99854263748068742) (.w4 126453524622674430 111677406890888546 53272165279010746 52146166654109158))) (.seq (.seq (.w4 97324656965256646 52567060420435734 42858901104435106 114352690398956638) (.w4 168959509275976362 292809659644972146 29208039052222498 136448901349968462)) (.seq (.w4 71145770415888290 141655690346956382 114071224263712074 42155578747064598) (.seq (.w4 58478013450619998 284924649394735742 138838840212393878 251963834720657454) (.w4 115336165032270814 240736642852130014 109705669113745990 102206498))))))))
def a23 : List (Nat × Nat) := [(986,14616555293526559080561538470204749984344089755664),(556,181850050207067527236163323929955746707630686967255886794662690874),(2164,4543754979827754325465339735416890),(1126,68459805837647689009899981223075332124),(641,57675962428817195599955957841797443348244885310653355084341246225632106774556),(2059,130216874421814030486871028086222641430893908396802064),(491,40378777731807288862344505832226819232676191518778),(1989,980914640748181570203107437715545606958505515941611372560),(779,1175261508187064393449223699858862541195612785927901812860992974839091331713564042653875034134679162185336584920455381008)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 142078778970278957 117587479481748658 141655861991514794 171597531959333130) (.w4 205408183228892990 60737466987120358 147711654245894698 92821074554982678)) (.seq (.w4 254493072241789658 112240940927226166 91024803209480830 149394903503938077) (.w4 181626236375474254 109708383601888310 114352673283838330 79166982594694238))) (.seq (.seq (.w4 52709430009202218 66359561908192726 52004093322004886 59322472741538562) (.w4 52990402456126930 142078778989938142 97745679727791162 141661810524096838)) (.seq (.w4 171034259883364618 97744734818207554 117589747189615182 153483759568363286) (.w4 52567060464862382 138841868162768802 148410435879280686 149401676593959058)))) (.seq (.seq (.seq (.w4 92822461768864314 123782385657515198 138846378008448414 52004110461110730) (.w4 141655690351543766 114358737805971350 42155578747064598 180499592410145162)) (.seq (.w4 59604221587722170 169381416687733362 222998556772471322 163082964230275894) (.w4 26114154953644729 163048196462153254 133246707007033274 25403990898318009))) (.seq (.seq (.w4 128989762935000946 267339636121603786 142078778970278214 92819734525709490) (.w4 42155561600223962 160624818055876538 240735629315869182 211542202719830)) (.seq (.w4 128004570354751682 188666203333922594 65519071255007386 164172425584774090) (.seq (.w4 52707789318589218 287324316553774538 97747831670907074 114071224104847950) (.w4 243972771964326170 56087297309479178 302094305179797014 33289585106919583)))))) (.seq (.seq (.seq (.seq (.w4 223000334858130686 201046235889206746 299425189250276262 139404646299010742) (.w4 141653955001786526 112242843616349362 140530791021610130 56093417637482438)) (.seq (.w4 293833910500396906 71996792398881309 295064912561243610 56088590094242070) (.w4 45354853853366138 111817195234721802 113088217835051426 92819356502919166))) (.seq (.seq (.w4 293793095496305902 141655690188752442 114071198448816066 123357664925912158) (.w4 153478566951849994 293825977785852586 113091486191919077 42862354347658446)) (.seq (.w4 111678781268626646 153478927730413498 302097354655076634 68897741724229743) (.w4 89582149428905442 60455888980220838 54818954811871510 111117324987376010)))) (.seq (.seq (.seq (.w4 52144744885588538 79373245416834 185003334748151682 92824162713803058) (.w4 130394590814346630 88460252509441830 293798421198341654 144470457148048530)) (.seq (.w4 12324144644689818 12596329489039694 141655690218507358 114358737779363778) (.w4 109424683681909930 144046327950713226 44685507658974414 45107879201936966))) (.seq (.seq (.w4 226939202154857594 141937916803613890 42155561530494130 10775894739977210) (.w4 12602003261686098 10665187731508378 231731651317536917 130680524050992214)) (.seq (.w4 186693967045136194 202599244636037502 263814094868128062 109428081001434282) (.seq (.w4 112239433358055274 196540265422987898 141655690191896934 142078783029448638) (.w4 144046327948878218 44685507658974414 45107879201936966 226939202154857594))))))) (.seq (.seq (.seq (.seq (.seq (.w4 10629453669926082 153477712228978626 310538429878043822 142078783030624562) (.w4 113505168941191102 169061233362537574 50179724269781078 200626132270122366)) (.seq (.w4 37085563026872526 236516197551636486 312230449408705034 12456360894860466) (.w4 38074131453774850 140526745057567354 12602003261689798 42858888192789658))) (.seq (.seq (.w4 195986158970373179 60450632030427606 130397296659202610 312230105906881162) (.w4 109428081001434282 42152580728297322 11892646620236918 111678660912813522)) (.seq (.w4 141797355418357690 136275055197094190 195977538833290286 141802496467861806) (.w4 11893604251667626 12602003141230898 140530705111387290 296894704955920326)))) (.seq (.seq (.seq (.w4 79869111073967698 136308451622850198 153477712254799766 196540282603898030) (.w4 141655690191896934 169102914860523687 492591949481358 230464511311021066)) (.seq (.w4 140531018640723902 493879365963718 34693270740599990 144192537260821646) (.w4 50173002691580614 236088397289422858 47217519730170274 45253920953667998))) (.seq (.seq (.w4 224405931659560062 111675783290094074 312234168964550586 151929419395304626) (.w4 42858901104562402 89305535250269254 273109615269715458 60447354809943926)) (.seq (.w4 311104197371037206 294071568303197574 153478927704460350 12455639244144978) (.seq (.w4 111678660912813522 9641804347019194 249008776961917230 279154399689902570) (.w4 111677247923625554 79870227739119894 273145499729200662 232715134442217853)))))) (.seq (.seq (.seq (.seq (.w4 302094863586500926 200622730658092219 259450889116784846 45530104381637658) (.w4 351845868963042 36381742433107982 186691703749542926 131520856012164638)) (.seq (.w4 141797007508573818 114071224263712074 35824126896836874 152071492595155282) (.w4 42152580849274778 196541077201690790 141655690191896934 44684163332476539))) (.seq (.seq (.w4 230464511317312522 140531018645704638 227508997219651526 45107745849933830) (.w4 263816753528507494 140531022976453634 186692102107008966 267051576847961610)) (.seq (.w4 108302657720229290 49192152477669910 41872823771137406 50033416435865806) (.seq (.w4 41587938547007570 224407280451126422 130394234338086006 140389971853902918) (.w4 153899924694049450 35824126896836874 12455639244144978 111678660912813522))))) (.seq (.seq (.seq (.w4 152071492685860794 42152580849274778 302101993098775642 186691703581344047) (.w4 131386779814794490 136308511765237178 312227821144703278 42155561530494130)) (.seq (.w4 11893411031616550 111678660912813522 267475132503134138 115341542182685702) (.w4 49470728406241282 223422040560831686 85640288562912030 41589527684644882))) (.seq (.seq (.w4 44409440235750550 109284023569026166 109428093849505726 152071492595155962) (.w4 114493475225014170 312229706438607194 11895820420581598 117446608745991406)) (.seq (.w4 153477712134080050 113505168941188270 19176839056264294 115617201781539090) (.seq (.w4 153477712174451978 12455596295521454 111678660912813522 198799395714076602) (.w4 252175613982345414 223705542885971129 52426855630441678 189962480105757694))))))))
def a24 : List (Nat × Nat) := [(876,4056868200037412366945754586251280),(668,359216278566740014062391247622134585853477970961498140),(1158,337593342093227342497800848634910643453959),(511,179611063641560596619727515876131726763490365525811228),(1569,1471358865199835320216233897319708595495177805053477224464),(89,4169310973567686680607),(21,23020200863998362243997942332157364328390245711888),(1326,190836674918690869578932130382915203739644876570058780),(317,2819571881713778552480189649387567),(1594,502279871203911643054602701254207144689680),(396,52593401857037953338187807),(1791,10993697419283893548581321029427354),(1349,17431757067788245451531630770618678974839665143186420949148923649743238636832863064750012703239798800)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 82826449382085909 117589755779550398 210899810105625846 141655690191902162) (.w4 294495308690720314 260999435386424026 58337688295901570 153478566951716350)) (.seq (.w4 54010186659860762 77196146862921685 86489176037593286 52426812562408970) (.w4 313212455195182590 141655746103804922 36521393302996538 36944700942648450))) (.seq (.seq (.w4 112245021092151298 141797355418357982 117587844698015722 87191557801969338) (.w4 49189158968795715 79872564185334854 153483647870765314 111678661084120058)) (.seq (.w4 50039210159050682 36944700942648450 112245021092151298 141797355418357982) (.w4 99012059597669775 113788258707900418 310965603045803998 102108030692433874)))) (.seq (.seq (.seq (.w4 135604768488884090 140387317580629390 113510782313763082 110130385452338278) (.w4 40605426232264250 71496206974986 151929544125776898 108196271485030298)) (.seq (.w4 108299174682496381 60871946634863238 122656498639900090 31455784380730370) (.w4 225253745318232074 141796444835619450 12174121450671282 110131420538409182))) (.seq (.seq (.w4 11892697922604302 141655690191902162 114069020756607334 47922498919441066) (.w4 222301908913030294 286197282620514914 199216055856990702 122937969269867714)) (.seq (.w4 263816753510813118 35822391771074838 141655690191902162 61821672566885434) (.seq (.w4 186697416134828414 10772853923973342 89440346791808058 117589661193144750) (.w4 196540265424553522 12600328196394138 312229599026547750 40468149478203786)))))) (.seq (.seq (.seq (.seq (.w4 223004337767646238 125327637483029042 312091730737041074 85499800203233686) (.w4 83113194241197982 119557804211243738 71289235253038886 10767511071297470)) (.seq (.w4 110131420538410086 87189603538896442 55806002684559706 113510782291476834) (.w4 109423781727767654 186732991166612654 37085563161351749 223002383557525870))) (.seq (.seq (.w4 128285611615258598 70307942530746294 149394452403003774 250024196153346538) (.w4 299425189250276262 97744734765777990 137433814606350006 54822949114810182)) (.seq (.w4 56087477635975662 183737079624698938 114358737805709254 42155561567587498) (.w4 11893411031616550 196540282604159282 141655690191896934 108304323118211466)))) (.seq (.seq (.seq (.w4 147846615093022270 196544586418032754 62984349027601562 284924649394734790) (.w4 110171488289755030 108299183272431165 141655690191902162 225251138390754851)) (.seq (.w4 493683095831894 45811441881645074 38496030376658178 41589175724442627) (.w4 36104064379720206 294637297045409266 35822018256506430 284924649394735014))) (.seq (.seq (.w4 153478369384796054 113510782316250306 311989046590901350 111256972513055741) (.w4 2188060640745870 181344302043044054 102107884767086114 110130510124615358)) (.seq (.w4 137575089011625294 312230445197627150 42155561530494130 10766780980333606) (.seq (.w4 12602003141230938 62984349027601562 55811109343135194 210939529952169878) (.w4 49616087164061045 211108414555262 144612405909987558 29625308094601246))))))) (.seq (.seq (.seq (.seq (.seq (.w4 141797342534899926 38493010916085698 71289088247308682 78464502246481934) (.w4 79874591339514710 218639594543450418 85781601670990950 52708261784520446)) (.seq (.w4 52004093313091030 284924666575128610 302097354654949622 115053998541014503) (.w4 115623756024450310 114498916891298098 263391830914567406 141655690189150894))) (.seq (.seq (.w4 62982643885736954 52145874447042010 112239455046272454 142078778867523830) (.w4 141653903487705251 109847785328641511 118858875634521882 141655690289816230)) (.seq (.w4 79166759277627302 86344053325367178 296894426895287754 271104648384024470) (.w4 60730754007369614 116463765677348370 111683235090735350 62982643885739962)))) (.seq (.seq (.seq (.w4 86344053325367498 140394339844163018 55944797741223878 141654758277844282) (.w4 311526245554819338 110697681856302402 309553061372175002 45107325151155782)) (.seq (.w4 70379516003450 225259393269957642 151930759680956814 223705542720165918) (.w4 112247117076302902 312230449522871330 153478927704460466 11893410937111726))) (.seq (.seq (.w4 85779879268516146 66359561907013082 59322438380751254 55811109342873042) (.w4 42861001345011606 113505168941188166 66402129410853990 144190837701155065)) (.seq (.w4 46095326381015774 218639315378574790 42858896810642534 251995659226484263) (.seq (.w4 116463765677345074 116499791886356410 82830362059021305 218645212368670002) (.w4 263394858968878318 50179741657273926 36522514285004118 236094758135991302)))))) (.seq (.seq (.seq (.seq (.w4 251008761625907306 38493728413261810 263816749203391682 153899924694049450) (.w4 35821030162764042 12455639244144978 111678660912813522 62982643885739962)) (.seq (.w4 53833693515286214 52004093313091246 89721744455698070 55811109343397346) (.w4 302099454895525782 71855324769322463 110555647283758726 14430508159375131))) (.seq (.seq (.w4 45387859322273830 309975595879433494 110270014824841582 13828247563078922) (.w4 351884536517090 41870800839835666 126312499253813866 25830158907148434)) (.seq (.w4 259172330575302350 263533384416431698 136307841752173918 114358737870063070) (.w4 12174885913824426 113505168941187426 62982643885739962 74100274090411482)))) (.seq (.seq (.seq (.w4 52004093313095138 142078778776559522 86381041573892362 40463409022441029) (.w4 196117696578520094 112244776513378498 223709571425042494 52145075567529918)) (.seq (.w4 142078778989938118 123639058233625890 60209679934230458 18508017107147213) (.w4 45107466677063666 121246297571398158 77203430977506710 188101234658579506))) (.seq (.seq (.w4 121532857845614582 114357260337088174 85779827750931494 284924649394735054) (.w4 118294194862884402 82824392108605786 312229895454526878 153476866129069250)) (.seq (.w4 196540265519187118 141655690191896934 45107909270472655 121245412941568030) (.seq (.w4 110270014877538518 158264749641633150 79589392731280610 82825319780126094) (.w4 122937969317317822 85782134229241278 55811109343135194 11927865074188642))))))))
def a25 : List (Nat × Nat) := [(383,123039254882938958497200033811648707674354032143572380521889168792504745787408),(392,4056957337161108281546856917999680),(256,61313237763522841792366343195355160617),(1478,40926907979433483181571616201125122767876634320960),(84,6957647878488164016843997363192197942346271566745074245205615059904225284)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 12602003162988881 141938079994940454 113509120258809162 153477712228983466) (.w4 52292671113495726 190490804039255506 107176895276845034 243690730026634630)) (.seq (.w4 79587653396534094 223846585262082354 141660105426800062 113509120258809162) (.seq (.w4 111395008518890154 109424490513632270 47365175404891314 40322701356636366) (.w4 277186900689754466 169805086263810662 121533446297820318 141937165195218294)))) (.seq (.seq (.w4 237216350293134490 141653568515282170 266495962831457450 237494526645567870) (.seq (.w4 141794112693666886 66648285679422502 85921836565596818 64248297816656258) (.w4 129130551949461718 302095357431319646 214699782330682967 118293163989868438))) (.seq (.w4 129134469057288410 111675641605982338 188947317389724686 114072057235837194) (.seq (.w4 114352548916567370 55944751546794399 284931834948289998 219909350152537358) (.w4 34696212548878338 257761901997398630 82826440760951882 139404156675624530))))) (.seq (.seq (.seq (.w4 237217449715371810 141797342506587386 312230453816532298 42155561530494130) (.w4 108582371766111270 284929640342782367 85640361588230342 120402882012058002)) (.seq (.w4 140389967645970298 114077262802653126 109989746655564042 284891536296970230) (.seq (.w4 294959810416681150 264801598027797325 85361450773580078 113506745082646930) (.w4 284889822632545374 52004909551261694 66085002070132170 112945452986468150)))) (.seq (.seq (.w4 119135604758352718 64250342185047542 65515330266794370 237216487903790546) (.seq (.w4 80998098932931990 111675641641502710 142078778970279866 153477721003199642) (.w4 35821030162764058 237781626955735434 142080101705384122 244640262465982398))) (.seq (.w4 151935346685579174 5277868515598566 70375186956598 223421993309897858) (.seq (.w4 142080999388414998 42715114164260802 166141895660739990 38498950822953938) (.w4 109427724409179314 302101069802835982 223421886111974355 228629280384419198)))))) (.seq (.seq (.seq (.seq (.w4 257767966528176130 114072065890523018 493670023234734 35821180483213918) (.w4 123749908180307902 212024769441633782 34411636740263954 153483759568358502)) (.seq (.w4 46270805914879150 40327133751089357 131385701767249922 123643920132676766) (.seq (.w4 42715238739545978 312230445227773966 42155561530494130 255615767855041574) (.w4 292241396956332538 45532587074061554 288582235089207498 136308511752392602)))) (.seq (.seq (.w4 152071527087282782 143486218166011074 142075798238206562 113512835406827450) (.seq (.w4 153477712228983466 109987440320775342 140531023056243767 52292977293331598) (.w4 80997781130773970 154041516905138166 110552696671634606 256357240305058206))) (.seq (.w4 136343764855754142 34414737706522505 60877709475683446 70159238106128326) (.seq (.w4 154041877614368286 123463670264301110 106193253383996438 92960227106555002) (.w4 296331661625982978 182891349024645026 2188060493027770 121529348991421446))))) (.seq (.seq (.seq (.w4 111676371818319294 142078778856771518 113085885564519418 141658048244158478) (.w4 114352548916567370 114069020797636386 36809670497116554 74790450566466)) (.seq (.w4 38640307007587414 144611220406472274 14568518506584662 312234168964550586) (.seq (.w4 42155561530494130 110587855205370918 183036570612206857 111676509124893814) (.w4 153477712368177082 237494526674404526 141794112693666890 142496751025622054)))) (.seq (.seq (.w4 257767309146659414 2322767836684298 142083615076065282 42160406393064550) (.seq (.w4 493072984512894 35821180483344990 141829593413914558 49473648869710149) (.w4 35681284980807566 111713789641032898 78892366823366561 115589882814203334))) (.seq (.w4 263815787094809358 115337711335050394 141796603708114190 141653568515280042) (.seq (.w4 158402094270681019 52145333364132550 159670088696537482 71496210651342) (.w4 151934577839118690 144791557512957854 0 0)))))))
def a26 : List (Nat × Nat) := [(777,508949092983119903),(917,2609459446192916598682262103909690655574949912),(2095,163818082669940029443645574),(244,11419241683493417865914725362578431456103226351632),(968,5111662452357332093609950470316090),(397,347126898377170630856723550988742226395146),(785,3914953234952450729193335939350559),(323,356560887047608791804951126045),(1007,356560887047608791804011585553),(2146,1332100559926078186135703888006),(1028,1326507642250067831947706025096146104492391038879286685710358662205058562932280587071183912475184817643229787894464094224)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 52 then (if page < 26 then (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x28004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f313e521403dc076d0d651ac8354869e8b2216422c3857b0ac3150e2a1053b8a7414dc29b0531097310ac1fb43e487120d7417ec2b3853a0a7010e01db83b606d608080ff8019 else (if page < 2 then 0x288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca011401 else 0x290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441)) else (if page < 4 then 0x298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481 else (if page < 5 then 0x2a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1 else 0x2a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca811501))) else (if page < 9 then (if page < 7 then 0x2b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa11541 else (if page < 8 then 0x2b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac11581 else 0x2c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f22be257c0af795ee2bda57b0af595e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c1)) else (if page < 11 then (if page < 10 then 0x2c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b019602 else 0x2d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b2396462c8a5910b219642) else (if page < 12 then 0x2d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b419682 else 0x2e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c2)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x2e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b819702 else (if page < 15 then 0x2f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba19742 else 0x2f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc19782)) else (if page < 17 then 0x30026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f10be197c2 else (if page < 18 then 0x30826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a30126020c039806300a6010c019802 else 0x31026200c3f987e30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a30926120c239846308a6110c219842))) else (if page < 22 then (if page < 20 then 0x31826300c5f98be317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a31126220c439886310a6210c419882 else (if page < 21 then 0x32026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca31926320c6398c6318a6310c6198c2 else 0x32826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a32126420c839906320a6410c819902)) else (if page < 24 then (if page < 23 then 0x33026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a32b26560cab995632aa6550ca9995232a26540ca7994e329a6530ca5994a32926520ca39946328a6510ca19942 else 0x33826700cdf99be337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39986330a6610cc19982) else (if page < 25 then 0x34046804d0019ff33fc67f4cfe19fb33f467e4cfc19f733ea67d0cf999f233e267c0cf799ee33da67b0cf599ea33d267a0cf399e633ca6790cf199e233c26780cef99de33ba6770ced99da33b26760ceb99d633aa6750ce999d233a26740ce799ce339a6730ce599ca33926720ce399c6338a6710ce199c2 else 0x34846904d201a3f347c68f4d1e1a3b347468e4d1c1a37346c68d4d1a1a33346468c4d181a2f345c68b4d161a2b345468a4d141a27344c6894d121a2334446884d101a1f343c6874d0e1a1b34346864d0c1a17342c6854d0a1a1334246844d081a0f341c6834d061a0b34146824d041a07340c6814d021a03))))) else (if page < 39 then (if page < 32 then (if page < 29 then (if page < 27 then 0x35086a0cd411a81350069fcd3f1a7d34f869ecd3d1a7834ee69d8d3a9a7434e669c8d389a7034de69b8d369a6c34d669a8d349a6834ce6998d329a6434c66988d309a6034be6978d2e9a5c34b66968d2c9a5834ae6958d2a9a5434a66948d289a50349c6934d261a4b34946924d241a47348c6914d221a43 else (if page < 28 then 0x35886b0cd611ac135806afcd5f1abd35786aecd5d1ab935706adcd5b1ab535686accd591ab135606abcd571aad35586aacd551aa935506a9cd531aa535486a8cd511aa135406a7cd4f1a9d35386a6cd4d1a9935306a5cd4b1a9535286a4cd491a9135206a3cd471a8d35186a2cd451a8935106a1cd431a85 else 0x36086c0cd811b0136006bfcd7f1afd35f86becd7d1af935f06bdcd7b1af535e86bccd791af135e06bbcd771aed35d86bacd751ae935d06b9cd731ae535c86b8cd711ae135c06b7cd6f1add35b86b6cd6d1ad935b06b5cd6b1ad535a86b4cd691ad135a06b3cd671acd35986b2cd651ac935906b1cd631ac5)) else (if page < 30 then 0x36886d0cda11b4136806cfcd9f1b3d36786cecd9d1b3936706cdcd9b1b3536686cccd991b3136606cbcd971b2d36586cacd951b2936506c9cd931b2536486c8cd911b2136406c7cd8f1b1d36386c6cd8d1b1936306c5cd8b1b1536286c4cd891b1136206c3cd871b0d36186c2cd851b0936106c1cd831b05 else (if page < 31 then 0x370a6e10dc19b8237026e00dbf9b7e36fa6df0dbd9b7a36f26de0dbb9b7636ea6dd0db99b7236e26dc0db79b6e36da6db0db59b6a36d26d9cdb31b6536c86d8cdb11b6136c06d7cdaf1b5d36b86d6cdad1b5936b06d5cdab1b5536a86d4cda91b5136a06d3cda71b4d36986d2cda51b4936906d1cda31b45 else 0x378c6f14de21bc337846f04de01bbf377c6ef0ddd9bba37726ee0ddb9bb6376a6ed0dd99bb237626ec0dd79bae375a6eb0dd59baa37526ea0dd39ba6374a6e90dd19ba237426e80dcf9b9e373a6e70dcd9b9a37326e60dcb9b96372a6e50dc99b9237226e40dc79b8e371a6e30dc59b8a37126e20dc39b86))) else (if page < 35 then (if page < 33 then 0x380c7014e021c0338047004e001bff37fc6ff4dfe1bfb37f46fe4dfc1bf737ec6fd4dfa1bf337e46fc4df81bef37dc6fb4df61beb37d46fa4df41be737cc6f94df21be337c46f84df01bdf37bc6f74dee1bdb37b46f64dec1bd737ac6f54dea1bd337a46f44de81bcf379c6f34de61bcb37946f24de41bc7 else (if page < 34 then 0x388c7114e221c4338847104e201c3f387c70f4e1e1c3b387470e4e1c1c37386c70d4e1a1c33386470c4e181c2f385c70b4e161c2b385470a4e141c27384c7094e121c2338447084e101c1f383c7074e0e1c1b38347064e0c1c17382c7054e0a1c1338247044e081c0f381c7034e061c0b38147024e041c07 else 0x390c7214e421c8339047204e401c7f38fc71f4e3e1c7b38f471e4e3c1c7738ec71d4e3a1c7338e471c4e381c6f38dc71b4e361c6b38d471a4e341c6738cc7194e321c6338c47184e301c5f38bc7174e2e1c5b38b47164e2c1c5738ac7154e2a1c5338a47144e281c4f389c7134e261c4b38947124e241c47)) else (if page < 37 then (if page < 36 then 0x398e7318e629cc439867308e609cc0397e72f8e5e9cbc397672e8e5c9cb8396e72d8e5a9cb4396672c8e589cb0395e72b8e569cac395672a8e549ca8394e7298e529ca439467288e509ca0393e7278e4e9c9c39367268e4c9c98392e7258e4a9c9339247244e481c8f391c7234e461c8b39147224e441c87 else 0x3a10741ce831d053a08740ce811d013a0073fce7f1cfd39f873ece7d1cf939f073dce7b1cf539e873cce789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709ce039be7378e6e9cdc39b67368e6c9cd839ae7358e6a9cd439a67348e689cd0399e7338e669ccc39967328e649cc8) else (if page < 38 then 0x3a927520ea39d463a8a7510ea19d423a827500e9f9d3e3a7a74f0e9d9d3a3a7274e0e9b9d363a6a74d0e999d323a6274c0e979d2e3a5a74b0e959d2a3a5274a0e939d263a4a7490e919d223a427480e8f9d1e3a3a7470e8d9d1a3a327460e8b9d163a2a7450e899d123a20743ce871d0d3a18742ce851d09 else 0x3b127620ec39d863b0a7610ec19d823b027600ebf9d7e3afa75f0ebd9d7a3af275e0ebb9d763aea75d0eb99d723ae275c0eb79d6e3ada75b0eb59d6a3ad275a0eb39d663aca7590eb19d623ac27580eaf9d5e3aba7570ead9d5a3ab27560eab9d563aaa7550ea99d523aa27540ea79d4e3a9a7530ea59d4a)))) else (if page < 45 then (if page < 42 then (if page < 40 then 0x3b927720ee39dc63b8a7710ee19dc23b827700edf9dbe3b7a76f0edd9dba3b7276e0edb9db63b6a76d0ed99db23b6276c0ed79dae3b5a76b0ed59daa3b5276a0ed39da63b4a7690ed19da23b427680ecf9d9e3b3a7670ecd9d9a3b327660ecb9d963b2a7650ec99d923b227640ec79d8e3b1a7630ec59d8a else (if page < 41 then 0x3c127820f039e063c0a7810f019e023c027800eff9dfe3bfa77f0efd9dfa3bf277e0efb9df63bea77d0ef99df23be277c0ef79dee3bda77b0ef59dea3bd277a0ef39de63bca7790ef19de23bc27780eef9dde3bba7770eed9dda3bb27760eeb9dd63baa7750ee99dd23ba27740ee79dce3b9a7730ee59dca else 0x3c947924f241e473c8c7914f221e433c847900f1f9e3e3c7a78f0f1d9e3a3c7278e0f1b9e363c6a78d0f199e323c6278c0f179e2e3c5a78b0f159e2a3c5278a0f139e263c4a7890f119e223c427880f0f9e1e3c3a7870f0d9e1a3c327860f0b9e163c2a7850f099e123c227840f079e0e3c1a7830f059e0a)) else (if page < 43 then 0x3d147a24f441e873d0c7a14f421e833d047a04f401e7f3cfc79f4f3e1e7b3cf479e4f3c1e773cec79d4f3a1e733ce479c4f381e6f3cdc79b4f361e6b3cd479a4f341e673ccc7994f321e633cc47984f301e5f3cbc7974f2e1e5b3cb47964f2c1e573cac7954f2a1e533ca47944f281e4f3c9c7934f261e4b else (if page < 44 then 0x3d947b24f641ec73d8c7b14f621ec33d847b04f601ebf3d7c7af4f5e1ebb3d747ae4f5c1eb73d6c7ad4f5a1eb33d647ac4f581eaf3d5c7ab4f561eab3d547aa4f541ea73d4c7a94f521ea33d447a84f501e9f3d3c7a74f4e1e9b3d347a64f4c1e973d2c7a54f4a1e933d247a44f481e8f3d1c7a34f461e8b else 0x3e147c24f841f073e0c7c14f821f033e047c04f801eff3dfc7bf4f7e1efb3df47be4f7c1ef73dec7bd4f7a1ef33de47bc4f781eef3ddc7bb4f761eeb3dd47ba4f741ee73dcc7b94f721ee33dc47b84f701edf3dbc7b74f6e1edb3db47b64f6c1ed73dac7b54f6a1ed33da47b44f681ecf3d9c7b34f661ecb))) else (if page < 48 then (if page < 46 then 0x3e947d24fa41f473e8c7d14fa21f433e847d04fa01f3f3e7c7cf4f9e1f3b3e747ce4f9c1f373e6c7cd4f9a1f333e647cc4f981f2f3e5c7cb4f961f2b3e547ca4f941f273e4c7c94f921f233e447c84f901f1f3e3c7c74f8e1f1b3e347c64f8c1f173e2c7c54f8a1f133e247c44f881f0f3e1c7c34f861f0b else (if page < 47 then 0x3f167e28fc49f883f0e7e18fc29f843f067e08fc09f803efe7df8fbe9f7c3ef67de8fbc9f783eee7dd8fba9f743ee67dc8fb89f703ede7db8fb69f6c3ed67da8fb49f683ece7d98fb29f643ec67d88fb09f603ebe7d78fae9f5c3eb67d68fac9f583eae7d58faa9f543ea47d44fa81f4f3e9c7d34fa61f4b else 0x3f987f2cfe51fc93f8e7f18fe29fc43f867f08fe09fc03f7e7ef8fde9fbc3f767ee8fdc9fb83f6e7ed8fda9fb43f667ec8fd89fb03f5e7eb8fd69fac3f567ea8fd49fa83f4e7e98fd29fa43f467e88fd09fa03f3e7e78fce9f9c3f367e68fcc9f983f2e7e58fca9f943f267e48fc89f903f1e7e38fc69f8c)) else (if page < 50 then (if page < 49 then 0x401a8031005a00a40128021003a006400a8011001a00240028000fff9ffe3ffa7ff0ffd9ffa3ff27fe0ffb9ff63fea7fd0ff99ff23fe27fc0ff79fee3fda7fb0ff59fea3fd27fa0ff39fe63fca7f90ff19fe23fc27f80fef9fde3fb87f6cfed1fd93fb07f5cfeb1fd53fa87f4cfe91fd13fa07f3cfe71fcd else 0x409c8135026204b409481250242047408c8115022204340848105020203f407c80f501e203b407480e501c2037406c80d501a2033406480c5018202f405c80b5016202b405480a50142027404c8095012202340448085010201f403c807100da01a4032806100ba016402a8051009a01240228041007a00e) else (if page < 51 then 0x411c8235046208b411482250442087410c8215042208341048205040207f40fc81f503e207b40f481e503c207740ec81d503a207340e481c5038206f40dc81b5036206b40d481a5034206740cc8195032206340c48185030205f40bc817502e205b40b4816502c205740ac815502a205340a48145028204f else 0x419c833506620cb4194832506420c7418c831506220c34184830506020bf417c82f505e20bb417482e505c20b7416c82d505a20b3416482c505820af415c82b505620ab415482a505420a7414c829505220a341448285050209f413c827504e209b4134826504c2097412c825504a209341248245048208f)))))) else (if page < 78 then (if page < 65 then (if page < 58 then (if page < 55 then (if page < 53 then 0x421c8435086210b421484250842107420c841508221034204840508020ff41fc83f507e20fb41f483e507c20f741ec83d507a20f341e483c507820ef41dc83b507620eb41d483a507420e741cc839507220e341c4838507020df41bc837506e20db41b4836506c20d741ac835506a20d341a4834506820cf else (if page < 54 then 0x429c85350a6214b429485250a42147428c85150a22143428485050a0213f427c84f509e213b427484e509c2137426c84d509a2133426484c5098212f425c84b5096212b425484a50942127424c8495092212342448485090211f423c847508e211b4234846508c2117422c845508a211342248445088210f else 0x431c86350c6218b431486250c42187430c86150c22183430486050c0217f42fc85f50be217b42f485e50bc217742ec85d50ba217342e485c50b8216f42dc85b50b6216b42d485a50b4216742cc85950b2216342c485850b0215f42bc85750ae215b42b485650ac215742ac85550aa215342a485450a8214f)) else (if page < 56 then 0x439c87350e621cb439487250e421c7438c87150e221c3438487050e021bf437c86f50de21bb437486e50dc21b7436c86d50da21b3436486c50d821af435c86b50d621ab435486a50d421a7434c86950d221a3434486850d0219f433c86750ce219b433486650cc2197432c86550ca2193432486450c8218f else (if page < 57 then 0x441e8839106a20c44168829104a208440e8819102a20444068809100a20043fe87f90fea1fc43f687e90fca1f843ee87d90faa1f443e687c90f8a1f043de87b90f6a1ec43d687a90f4a1e843ce87990f221e343c487850f021df43bc87750ee21db43b487650ec21d743ac87550ea21d343a487450e821cf else 0x449e8939126a24c44968929124a248448e8919122a24444868909120a240447e88f911ea23c447688e911ca238446e88d911aa234446688c9118a230445e88b9116a22c445688a9114a228444e8899112a22444468889110a220443e887910ea21c4436886910ca218442e885910aa21444268849108a210))) else (if page < 61 then (if page < 59 then 0x45228a41147a28e451a8a31145a28a45128a21143a286450a8a11141a28245028a0113fa27e44fa89f113da27a44f289e113ba27644ea89d1139a27244e289c1137a26e44da89b1135a26a44d289a1133a26644ca8991131a26244c2898112fa25e44b8896d12d225944b0895d12b225544a68949128a250 else (if page < 60 then 0x45a28b41167a2ce459a8b31165a2ca45928b21163a2c6458a8b11161a2c245828b0115fa2be457a8af115da2ba45728ae115ba2b6456a8ad1159a2b245628ac1157a2ae455a8ab1155a2aa45528aa1153a2a6454a8a91151a2a245428a8114fa29e453a8a7114da29a45328a6114ba296452a8a51149a292 else 0x46228c41187a30e461a8c31185a30a46128c21183a306460a8c11181a30246028c0117fa2fe45fa8bf117da2fa45f28be117ba2f645ea8bd1179a2f245e28bc1177a2ee45da8bb1175a2ea45d28ba1173a2e645ca8b91171a2e245c28b8116fa2de45ba8b7116da2da45b28b6116ba2d645aa8b51169a2d2)) else (if page < 63 then (if page < 62 then 0x46a48d451a8234f469c8d351a6234b46948d251a42347468c8d151a2234346848d051a0233f467c8cf519e233b46748ce519c2337466c8cd519a233346648cc5198232f465c8cb5196232b46548ca1193a326464a8c91191a32246428c8118fa31e463a8c7118da31a46328c6118ba316462a8c51189a312 else 0x472c8e551ca239347248e451c8238f471c8e351c6238b47148e251c42387470c8e151c2238347048e051c0237f46fc8df51be237b46f48de51bc237746ec8dd51ba237346e48dc11b7a36e46da8db11b5a36a46ce8d991b2a36446c68d891b0a35f46bc8d751ae235b46b48d651ac235746ac8d551aa2353) else (if page < 64 then 0x47ac8f551ea23d347a48f451e823cf479c8f351e623cb47948f251e423c7478c8f151e223c347848f051e023bf477c8ef51de23bb47748ee51dc23b7476c8ed51da23b347648ec51d823af475c8eb51d623ab47548ea51d423a7474c8e951d223a347448e851d0239f473c8e751ce239b47348e651cc2397 else 0x482c905520a241348249045208240f481c9035206240b481490252042407480c901520224034804900520023ff47fc8ff51fe23fb47f48fe51fc23f747ec8fd51fa23f347e48fc51f823ef47dc8fb51f623eb47d48fa51f423e747cc8f951f223e347c48f851f023df47bc8f751ee23db47b48f651ec23d7)))) else (if page < 71 then (if page < 68 then (if page < 66 then 0x48ac915522a245348a49145228244f489c9135226244b489491252242447488c9115222244348849105220243f487c90f521e243b487490e521c2437486c90d521a2433486490c5218242f485c90b5216242b485490a52142427484c9095212242348449085210241f483c907520e241b4834906520c2417 else (if page < 67 then 0x492c925524a249349249245248248f491c9235246248b491492252442487490c9215242248349049205240247f48fc91f523e247b48f491e523c247748ec91d523a247348e491c5238246f48dc91b5236246b48d491a5234246748cc9195232246348c49185230245f48bc917522e245b48b4916522c2457 else 0x49ac935526a24d349a4934526824cf499c933526624cb4994932526424c7498c931526224c34984930526024bf497c92f525e24bb497492e525c24b7496c92d525a24b3496492c525824af495c92b525624ab495492a525424a7494c929525224a349449285250249f493c927524e249b4934926524c2497)) else (if page < 69 then 0x4a30945d28b25154a28944d28925114a20943d287250d4a169429284a5084a0e9419282a5044a069409280a50049fc93f527e24fb49f493e527c24f749ec93d527a24f349e493c527824ef49dc93b527624eb49d493a527424e749cc939527224e349c4938527024df49bc937526e24db49b4936526c24d7 else (if page < 70 then 0x4ab495652ac25574aac95552aa25534aa495452a8254f4a9c95352a6254b4a9495252a425474a8c95152a225434a8495052a0253f4a7c94f529e253b4a7494e129ba5364a6a94d1299a5324a6294c1297a52e4a5a94b1295a52a4a5294a1293a5264a4a949129125214a40947d28f251d4a38946d28d2519 else 0x4b38966d2cd25994b30965d2cb25954b2696492c8a5904b1c96352c6258b4b1496252c425874b0c96152c225834b0496052c0257f4afc95f52be257b4af495e52bc25774aec95d52ba25734ae495c52b8256f4adc95b52b6256b4ad495a52b425674acc95952b225634ac495852b0255f4abc95752ae255b))) else (if page < 74 then (if page < 72 then 0x4bc497852f025df4bbc97752ee25db4bb497512e9a5d24ba297412e7a5ce4b9a97312e5a5ca4b9297212e3a5c64b8a97112e1a5c24b8297012dfa5be4b7a96f12dda5ba4b7296e12dba5b64b6a96d12d9a5b24b6296c12d7a5ae4b5a96b12d5a5aa4b5296a12d3a5a64b48968d2d125a14b40967d2cf259d else (if page < 73 then 0x4c449885310261f4c3c987530e261b4c34986530c26174c2c985530a26134c249845308260f4c1c9835306260b4c14982530426074c0c981530226034c04980530025ff4bfc97f52fe25fb4bf497e52fc25f74bec97d52fa25f34be497c52f825ef4bdc97b52f625eb4bd497a52f425e74bcc97952f225e3 else 0x4cc49985330265f4cbc997532e265b4cb4996532c26574cac995532a26534ca49945328264f4c9c9935326264b4c94992532426474c8c991532226434c849905320263f4c7c98f531e263b4c7498e531c26374c6c98d531a26334c6498c5318262f4c5c98b5316262b4c5498a531426274c4c98953122623)) else (if page < 76 then (if page < 75 then 0x4d449a85350269f4d3c9a7534e269b4d349a6534c26974d2c9a5534a26934d249a45348268f4d1c9a35346268b4d149a2534426874d0c9a1534226834d049a05340267f4cfc99f533e267b4cf499e533c26774cec99d533a26734ce499c5338266f4cdc99b5336266b4cd499a533426674ccc99953322663 else 0x4dd09b9d37326e44dc69b89370a6e04dbe9b7936ea6dc4db69b6936ca6d84dae9b5936aa6d44da69b4536826cf4d9c9b3536626ca4d929b21363a6c64d8a9b11361a6c24d829b0135fa6be4d7a9af135da6ba4d729ae135b26b54d689acd35926b14d609abd35726ad4d569aa535426a74d4c9a9535226a3) else (if page < 77 then 0x4e549ca539427274e4c9c9539227234e449c85390271f4e3c9c7538e271b4e349c6138ba7164e289c4d38927114e209c3d387270d4e189c2d38527094e109c1d38327054e089c0d38127014e009bfd37f26fd4df89bed37d26f94df09bdd37b26f54de89bcd37926f14de09bbd37726ed4dd89bad37526e9 else 0x4ee29dc13b7a76e4eda9db13b5a76a4ed29da13b3a7664eca9d913b1a7624ec29d813afa75e4eba9d713ada75a4eb29d613aba7564eaa9d493a8a7504e9e9d393a6a74c4e969d293a4a7484e8e9d193a2a7444e869d093a0a7404e7e9cf939ea73c4e769ce939ca7384e6e9cd939aa7344e649cc1396272b))))) else (if page < 91 then (if page < 84 then (if page < 81 then (if page < 79 then 0x4f669ec93d8a7b04f5e9eb93d6a7ac4f569ea93d4a7a74f4c9e953d227a34f449e853d0279f4f3c9e753ce279b4f349e653cc27974f2c9e553ca27934f249e453c8278f4f1c9e353c6278b4f129e213c3a7864f0a9e113c1a7824f029e013bfa77e4efa9df13bda77a4ef29de13bba7764eea9dd13b9a772 else (if page < 80 then 0x4ff29fe13fba7f64fea9fd13f9a7f24fe29fc13f7a7ee4fda9fb13f5a7ea4fd29fa13f3a7e64fca9f913f1a7e24fc09f7d3eea7dc4fb69f693eca7d84fae9f593eaa7d44fa69f493e8a7d04f9e9f353e627cb4f949f253e427c74f8c9f153e1a7c14f809efd3df27bd4f789eed3dd27b94f709ed93daa7b4 else 0x5074a0e541c2837506ca0d541a28335064a0c5418282f505ca0b5416282b5054a0a5413a826504aa091411a8225042a08140fa81e503aa07140da81a5032a06140ba816502aa051409a8125022a041407a80e501aa031405a80a5012a021403a806500aa011401a8025002a0013ffa7fe4ffa9ff13fda7fa)) else (if page < 82 then 0x50f4a1e543c287750eca1d543a287350e4a1c5438286f50dca1b5436286b50d4a1a5434286750cca195432286350c4a185430285f50bca17542e285b50b4a16542c285750aca15542a285350a4a145428284f509ca135426284b5094a1254242847508ca11542228435084a105420283f507ca0f541e283b else (if page < 83 then 0x5174a2e545c28b7516ca2d545a28b35164a2c545828af515ca2b545628ab5154a2a545428a7514ca29545228a35144a285450289f513ca27544e289b5134a26544c2897512ca25544a28935124a245448288f511ca235446288b5114a2254442887510ca21544228835104a205440287f50fca1f543e287b else 0x51f4a3e547c28f751eca3d547a28f351e4a3c547828ef51dca3b547628eb51d4a3a547428e751cca39547228e351c4a38547028df51bca37546e28db51b4a36546c28d751aca35546a28d351a4a34546828cf519ca33546628cb5194a32546428c7518ca31546228c35184a30546028bf517ca2f545e28bb))) else (if page < 87 then (if page < 85 then 0x5276a4e949ca938526ea4d949aa9345266a4c9498a930525ea4b9496a92c5254a4a54942927524ca49549229235244a485490291f523ca47548e291b5234a46548c2917522ca45548a29135224a445488290f521ca435486290b5214a4254842907520ca41548229035204a40548028ff51fca3f547e28fb else (if page < 86 then 0x52f6a5e94bca97852eea5d94baa97452e6a5c94b8a97052dea5b94b6a96c52d6a5a94b4a96852cea5994b2a96452c6a5894b0a96052bea5794aea95c52b6a5694aca95852aea5594aaa95452a6a5494a8a950529ea5394a6a94c5296a5294a4a948528ea5194a2a9445286a5094a0a940527ea4f949ea93c else 0x5376a6e94dca9b8536ea6d94daa9b45366a6c94d8a9b0535ea6b94d6a9ac5356a6a94d4a9a8534ea6994d2a9a45346a6894d0a9a0533ea6794cea99c5336a6694cca998532ea6594caa9945326a6494c8a990531ea6394c6a98c5316a6294c4a988530ea6194c2a9845306a6094c0a98052fea5f94bea97c)) else (if page < 89 then (if page < 88 then 0x53f6a7e94fca9f853eea7d94faa9f453e6a7c94f8a9f053dea7b94f6a9ec53d6a7a94f4a9e853cea7994f2a9e453c6a7894f0a9e053bea7794eea9dc53b6a7694eca9d853aea7594eaa9d453a6a7494e8a9d0539ea7394e6a9cc5396a7294e4a9c8538ea7194e2a9c45386a7094e0a9c0537ea6f94dea9bc else 0x5476a8e951caa38546ea8d951aaa345466a8c9518aa30545ea8b9516aa2c5456a8a9514aa28544ea899512aa245446a889510aa20543ea87950eaa1c5436a86950caa18542ea85950aaa145426a849508aa10541ea839506aa0c5416a829504aa08540ea819502aa045406a809500aa0053fea7f94fea9fc) else (if page < 90 then 0x54f8a9ed53d2a7954f0a9dd53b2a7554e8a9cd5392a7154e0a9bd5372a6d54d8a9ad5352a6954d0a99d5332a6554c8a98d5312a6154c0a97d52f2a5d54b8a96d52d2a5954b0a95d52aaa5454a6a949528aa50549ea939526aa4c5496a929524aa48548ea919522aa445486a909520aa40547ea8f951eaa3c else 0x557aaaf155daab95570aadd55b2ab55568aacd5592ab15560aabd5572aad5558aaad5552aa95550aa9d5532aa55548aa8d5512aa15540aa7d54f2a9d5538aa6d54d2a995530aa5d54b2a955528aa4d5492a915520aa3d5472a8d5518aa2d5452a895510aa1d5432a855508aa0d5412a815500a9fd53f2a7d)))) else (if page < 98 then (if page < 94 then (if page < 92 then 0x55faabf157daafa55f2abe157baaf655eaabd1579aaf255e2abc1577aaee55daabb1575aaea55d2aba1573aae655caab91571aae255c2ab8156faade55baab7156daada55b2ab6156baad655aaab51569aad255a2ab41567aace559aab31565aaca5592ab21563aac6558aab11561aac25582ab0155faabe else (if page < 93 then 0x567aacf159dab3a5672ace159bab36566aacd1599ab325662acc1597ab2e565aacb1595ab2a5652aca1593ab26564aac91591ab225642ac8158fab1e563aac7158dab1a5632ac6158bab16562aac51589ab125622ac41587ab0e561aac31585ab0a5612ac21583ab06560aac11581ab025602ac0157faafe else 0x56faadf15bdab7a56f2ade15bbab7656eaadd15b9ab7256e2adc15b7ab6e56daadb15b5ab6a56d2ada15b3ab6656caad915b1ab6256c2ad815afab5e56baad715adab5a56b2ad615abab5656aaad515a9ab5256a2ad415a7ab4e569aad315a5ab4a5692ad215a3ab46568aad115a1ab425682ad0159fab3e)) else (if page < 96 then (if page < 95 then 0x5786af055e02bbe577aaef15ddabb8576eaed55d9abb25762aec15d7abae575aaeb15d5abaa5752aea15d3aba6574aae915d1aba25742ae815cfab9e573aae715cdab9a5732ae615cbab96572aae515c9ab925722ae415c7ab8e571aae315c5ab8a5712ae215c3ab86570aae115c1ab825702ae015bfab7e else 0x580cb0156022c035804b0056002bff57fcaff55fe2bfb57f4afe55fc2bf757ecafd55fa2bf357e4afc55f82bef57dcafb55f62beb57d4afa55f42be757ccaf955f22be357c4af855f02bdf57bcaf755ee2bdb57b4af655ec2bd757acaf555ea2bd357a4af455e6abcc5796af295e4abc8578eaf195e2abc4) else (if page < 97 then 0x5890b11d6232c455888b10d6212c415880b0fd61f2c3d5878b0ed61d2c395870b0dd61b2c355868b0cd6192c315860b0bd6172c2d5858b0ad614ac28584eb099612ac245846b089610ac20583eb07960eac1c5834b06560c2c17582cb05560a2c135824b0456082c0f581cb0356062c0b5814b0256042c07 else 0x5910b21d6432c855908b20d6412c815900b1fd63f2c7d58f8b1ed63d2c7958f0b1dd63b2c7558e8b1cd6392c7158e0b1bd6372c6d58d8b1ad6352c6958d0b19d6332c6558c8b18d6312c6158c0b17d62f2c5d58b8b16d62d2c5958b0b15d62b2c5558a8b14d6292c5158a0b13d6272c4d5898b12d6252c49))) else (if page < 101 then (if page < 99 then 0x5990b31d6632cc55988b30d6612cc15980b2fd65f2cbd5978b2ed65d2cb95970b2dd65b2cb55968b2cd6592cb15960b2bd6572cad5958b2ad6552ca95950b29d6532ca55948b28d6512ca15940b27d64f2c9d5938b26d64d2c995930b25d64b2c955928b24d6492c915920b23d6472c8d5918b22d6452c89 else (if page < 100 then 0x5a10b41d6832d055a08b40d6812d015a00b3fd67f2cfd59f8b3ed67d2cf959f0b3dd67b2cf559e8b3cd6792cf159e0b3bd6772ced59d8b3ad6752ce959d0b39d6732ce559c8b38d6712ce159c0b37d66f2cdd59b8b36d66d2cd959b0b35d66b2cd559a8b34d6692cd159a0b33d6672ccd5998b32d6652cc9 else 0x5aa6b5496a8ad505a9cb5356a5ad4a5a92b5216a3ad465a8ab5116a12d415a80b4fd69f2d3b5a72b4e169bad365a68b4cd6992d315a5eb4b9696ad2c5a56b4a9694ad285a4eb499692ad245a46b489690ad205a3eb47968ead1c5a36b46968cad185a2eb45968aad145a26b4496872d0d5a18b42d6852d09)) else (if page < 103 then (if page < 102 then 0x6a06d0099f4afed5d72cd85aeb2f3f699ecd5977eb4836bcecc2d761342f65e6cb79b552f536114d265a16b6926bfed999769358b63a8caf96d62daa5b1eb6096be2d7b5af0b5dd6bb2d755ae8b5c96b8ad6e5adab5b16b5ad6a5ad2b5a16b32d655ac6b5896b0ad605abcb5756ae2d5b5ab0b55d6ab2d55 else 0x5f18d17588a361c6caac01d920322f6482bccd896b3e25cacd375aab36066522c859a5f331e6682cebd7d22fb85e5cd31571c33766598d7a574cb3ad6994bd51951ae506696c105a7134555cecc349a08300468cad8edb54ae156b84ba1170fb4ad5deaca75a85b4de6c80b95da0aaef26a1ed8e97c1b36e) else (if page < 104 then 0x63cecb35a342f1d5fd6c6d1ad1b4176810c4499b232ad6ca8c631ad5ae526524cb71abcb5276634cf95b26b4896d5ec1b5b16afcc6212d63d7d4b2ea6b2cd939b1633ea656ed81d898b0cb64fecff9a5ab3535d02ba29a9333865d7cb9b1a13b4745e18d2017572e216c96d72d837b3c664dec92db543658 else 0x63d8d9298ebaf2b61f2bdd58d82edc6c2ec5f5878b3ae5dd0bdc17b3b4e76844bc956feb4095fcec9b984231545fa6c939b2e30145e26d8bd8fe301b6132c7edac4ae756126bb597cf2e7267f6d2f180035ba68f6b7f9a7b3549)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<11752 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-11752)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg92 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg93 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg94 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg95 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg96 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg97 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg98 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg99 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg100 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg101 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg102 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg103 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg104 : ∀ i : Fin 48, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<6704) : wantedMask i=outRhs i := by
  by_cases he0_52 : i<3328
  · by_cases he0_26 : i<1664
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
      · by_cases he13_19 : i<1216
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
        · by_cases he19_22 : i<1408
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
              · have h := outPg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
    · by_cases he26_39 : i<2496
      · by_cases he26_32 : i<2048
        · by_cases he26_29 : i<1856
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
        · by_cases he32_35 : i<2240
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
              · have h := outPg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
      · by_cases he39_45 : i<2880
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
        · by_cases he45_48 : i<3072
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
              · have h := outPg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
  · by_cases he52_78 : i<4992
    · by_cases he52_65 : i<4160
      · by_cases he52_58 : i<3712
        · by_cases he52_55 : i<3520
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
        · by_cases he58_61 : i<3904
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
          · by_cases he61_63 : i<4032
            · by_cases he61_62 : i<3968
              · have h := outPg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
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
      · by_cases he65_71 : i<4544
        · by_cases he65_68 : i<4352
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
          · by_cases he68_69 : i<4416
            · have h := outPg68 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
            · by_cases he69_70 : i<4480
              · have h := outPg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
              · have h := outPg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
        · by_cases he71_74 : i<4736
          · by_cases he71_72 : i<4608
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
          · by_cases he74_76 : i<4864
            · by_cases he74_75 : i<4800
              · have h := outPg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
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
    · by_cases he78_91 : i<5824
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
      · by_cases he91_98 : i<6272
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2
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
