import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
def prevDec (w : Nat) : Nat := (List.range 44).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x42810904201050410102040410003fc0f703c40e8039c0e603700db03680d9035c0d603540d403480d103400cf03380cb03140b502c40af029c0a5028409a02540930248091024008d0228089022008601bc049011804400fc03e00ec02e00ac0280094024006c01a00640180058014 else 0x87021b0864218084420c082c20a081c203080420007e01f707d01ef07b41ec07ac1ea079c1e507901e207801d806981a5068c19a0664198065c18e063018b060017805d817505b8164058415e05301450510142050413f04f413904dc13404bc12e04b412c049c123046810d043010b) else (if page < 3 then 0xc083010c002fe0bf42fc0bec2fa0be42f50bbc2ed0bac2e60b882e00b602cd0b302cb0b282c80b1c2c60b142c40af42b20abc2ae0a982a50a8c2a10a7c29e0a742980a5c29609c026f09b826a09a42680990263098825e096c25a0964258094824e08fc23908e023608d423308c8220 else 0x1168452113c44c1128448111044210e043510cc42f10b042b107841b105c416103040b102840910203fc0fe83f60f603d70f583d30f383c70ee43b70ed83b40ecc3ac0ea839e0e683990e5038a0e243880e1c3860dd43700db436c0d3834d0ccc3310ca03270c943130c183050c10303)) else (if page < 6 then (if page < 5 then 0x147c51e14705191460516144c50f143450c142c50a1424507141850313c04ee13b44eb13a84e913a04e713984e4138c4e213544c213004be12f44bc12ec4ba12e44b812d44b412cc4b212bc4ac129c4a112604941238489122048311f047b11e847911e047611d047211a8464118845b else 0x180460017fc5fe17f45fc17e85f917e05f317c85ed17a45e4177c5de17745d917445cf17205c216ec5b316c85b116a85a2168059e16505901614583160458015fc57e15e057515d056a159c565158055e157454e153454c1518541150053f14f853d14f053b14e853914e05371488521) else (if page < 7 then 0x1bb46e81b9c6e51b886db1b646d81b306c61af06bb1ae86b91ae06b71ac86b11aac6a71a9069a1a646951a4868919f067419cc67019b466c19a0665198c661197c65d196c65a1960657194c652193c64c192c64a19246481910642190063f18f863118c062e18a8628189c619185060d else (if page < 8 then 0x1ff47fc1fe87f91fe07f71fd87f51fd07e61f907e01f707da1f647d11f407cd1f147be1eec7b91edc7b41e5c7911e347821de07731dc076f1db87681d9875f1d547431ce07341ccc72c1c987231c8871a1c647171c547131c4870c1c2c70a1c247081c1c7021c046ff1bf46f01bbc6ee else 0x25bc96e25b496b25a8964256c9582558951254094e253493e24f492e2468919245c9162454911243c90d241c8f823c48f023b48ec23ac8ea23a08e423888da235c8d4234c8ce23308cb22ec8ba22d88ab2264894223088b2228885220c8822204857215884620d082b201c8062008801)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x2964a582944a502934a4c292ca4a2914a422900a3f28f0a3a28e4a3728d8a3528c4a3028bca2e28a4a28286ca162854a10283ca0e2834a0c281c9f427b49e327889e127809df27749dc276c9d527509d0273c9b926c09aa267899c266c998265c996265498825f097b25cc97225c4970 else 0x2c84b202c74b1c2c6cb102c38b0b2c24b052c0caff2bf4af32bc4ace2b30ac52b0cabd2aeca8f2a38a8d2a30a8b2a28a872a18a852a10a832a08a8029fca7e29f4a7c29e4a7729d8a7429cca7229c4a7029bca6e29b4a6c29aca6929a0a672990a632988a612980a5f2978a5c296ca5a) else (if page < 12 then 0x3be0ef73bd0ef33bc8ee73b8cedf3b68ddc375cdcd3730dcb3720dc636ecdb636c4dad36acda135d0d7335c8d6f35b8d653590d633580d5f3578d543548d4d3524d473510d4234e8d383454d133414d0033fccf633d4cf133c0cef3390ce1336ccd932acca32cc4b302cbcb2c2cacb22 else (if page < 13 then 0x41e107741d1058415d056413d04e413504a41250484115044410d04240fd03e4000fff3fd8ff53fd0ff13fc0fef3f7cfda3f64fd03f3cfcb3f28fc93ef8fae3eb4fa33e7cf9e3e74f903e30f7f3df8f7d3de8f793dc0f6f3db8f6b3da8f693d74f5b3d60f563d4cf513c20f033c08ef9 else 0x4c9d31e4c513074bfd2f74bbd2e34b492c24ae52b04a9d2a14a4d28349c9262496124f491924048dd21d483920d48211fd47e91f647ad1db47391c246cd1a3465918845e516b457114e452512f448d11644210fd43c10e443350c443050b942c50ab429d0a5428508641f907d41f1079))) else (if page < 16 then (if page < 15 then 0x51f147b51e947951c146f51a546851954635189460517945d5171458515d4565151452514544f5139443510143f50f143b50dd43550cd43050bd42e509941f5069415504140f503940d503140b5029409500940150013fc4fe53f84fdd3f64fb53774dc53654d713544d1d33f4cdd330 else 0x554554f553154154ed53654bd5285499524548d521547d51e546d51a543950c5429509541550454054fd53dd4e9539d4e653894d553514ca53194c153014b852c94af52b94ad52b14a952a14a752994a5528d4a252854a0527d49e527549c526d49a5265498525d496521d4865215484) else (if page < 17 then 0x58115ff57f95f757d95f457cd5ef57b95ea57a15e357895df57695d957615d757595d4574d5d257355c256f95bd56ed5ba56e55b856c55ac56ad5a756955a356895a1568159e5675599565959256295895621586560957955d957455c156f55b956d55a1567559956355895575555553 else (if page < 18 then 0x5bd56f45bb96ed5bb16ea5ba56e75b8d6db5b656d85b596d45b4d6d25b456c55b0d6b95ad16b35a956a25a7d69e5a5168f5a296895a216875a196855a116825a0167f59f967559c566e59b56665979653594564a591163f58e963658d163258c562d58a562658916215859609581d606 else 0x5fdd7f65fcd7f25f717d85f517d35f417cf5f397cc5f017ba5edd7b35ec97af5eb97a05e757905e0d7825dfd77e5df577c5dd97715dbd76d5db176a5da57675d7175b5d617575d417495d217475d157445d0d7425d0573e5cf57395cd172d5c9d71d5c717185c557125c457045bf96fc))))) else (if page < 28 then (if page < 23 then (if page < 21 then (if page < 20 then 0x644d910643990d6421905640d8ff63f58f663d18f163a18d863518d263458c162d989b624d87e61ed87461c586b619d862618185f617585a61658576159855614d852614184b6129847610d841610183c60ed83960d983560bd82360898106039809601980460098005ffd7fc5fe97f9 else 0x689da266891a236879a1d6871a186851a10682da0a68019ff67f99fd67f19fb67e99f667d59ef67819d8675d9d1670d9c266f59b666d59ab66a59a0667d99e66699996661997665198d662d987661198365f597a65d597265c596f65b196965a1967659995b654994f653594464c9923) else (if page < 22 then 0x6c79b186c59b106c3db0e6c35b0a6c11b006bfdafe6bf1af96be1af56bcdaf06ba5ae86b8dade6b65ac96b09ac06af1ab36ac9ab06ab9aa26a85aa06a51a8e6a19a8369f9a7c69eda7a69cda7269bda68699da666995a646985a5c6969a576931a4b6925a4068dda3168c1a2d68a5a28 else 0x6fddbf46fb5bec6fa5be66f91be36f89be16f69bd26f45bd06f3dbcd6f31bc36f09bbd6eedbb86eddbab6e95b946e41b8f6e25b866e11b836e05b806dfdb7e6df1b7b6dd9b736dc9b716dc1b6e6d9db666d91b636d81b5d6d71b5b6d61b526d35b4c6d2db496d19b336cc1b2d6c95b20)) else (if page < 25 then (if page < 24 then 0x73adcea73a5ce8739dce5737dcde7371cda7351cd37345ccd72fdcbb72e9ca972a1ca6728dca27271c967249c8c721dc8571b9c677191c637185c607179c597155c537129c477101c3770d5c3170c1c2d70b1c2b70a9c1d7071c1b7069c197041c0f7039c0d702dc07700dc006fedbf8 else 0x7751dd37749dd17739dcc772ddb976e1db676cddb276c5daa769dda07679d987645d86760dd7e75f5d7c75edd7175add6a75a1d677591d627571d5b7569d567529d4474d9d2c74add2a74a5d287495d247485d207479d1c7465d18745dd167455d137429d0773e9cf573d1cf273b9cec) else (if page < 26 then 0x7b39ecd7b31ec97b21ec67b01eb57aadea97a71e987a3de857a11e7f79f5e7179bde637921e457879e1c786de1a7865e18785de16784de0f7835e0b7825e08781de057811dfd77eddfa77e1df777d1df377c9def77b5deb77a1de77799de5778ddde7775ddc7769dd97761dd77759dd5 else (if page < 27 then 0x7e81f9f7e79f9d7e6df9a7e61f977e4df907e25f887e1df827dfdf7d7dd5f747dc9f717da1f677d95f647d8df617d65f537d29f497d1df467d15f447d0df427ca9f277c99f217c49f0e7c35f037c01efa7be1ef27bc5ef07bbdeed7b99ede7b75eda7b65ed77b59ed57b51ed37b49ed0 else 0x816e0568146050813e04d813204a812204380fa03780ce03280ba028807e01e806e015800e00280060007fe1ff77fa1fe77f99fe37f85fdf7f75fdc7f6dfda7f65fd87f5dfd57f51fd17f41fcf7f39fcd7f2dfc87f11fc37f09fc17f01fbb7ee5fb87ec9faa7ea5fa87e91fa37e89fa1)))) else (if page < 33 then (if page < 30 then (if page < 29 then 0x8656194864e190863e18e863218a8626188861a17d85f217985de176856e1578556146850a13b84da13284aa129849e125848a121848211f847a11d845e1078416103840a10184020ff83f20fa83da0e8839a0e582fe094824a08d822e08a8226087820607b81d607281c606c81a6068 else 0x894224d893224a8926248891a24588a2226889221287f61fb87da1f587d21f387ca1f187c21ef87ba1ed87aa1e9879e1e587921e287821df877a1d9875a1d4874e1d1873e1cd87321c9871e1c687161c487021bc86e61b886de1b286b61ac86ae1aa869e1a686921a2867219a8662196) else (if page < 31 then 0x8e263848e0e37f8dc63658d8634d8d2a3488d1633f8cca31a8c563118c3e30e8c323068c0e3008bfe2ea8ba62e88b9a2e18b822df8b6a2d68b522d38b262c28b062c08afa2bd8af22bb8ab62a88a9e2a68a962a28a8629f8a7a2928a3a28b8a2a2898a1a28489fa27c89ee27989a6253 else (if page < 32 then 0x946650993824cd92ea4b792ba4ac924647e91ee47191c246f91b246b91a64689192461917644e913244b912a44890da43590ca42c909a422906640b9026408901e406901640290063fd8fe63f78f5e3d68f3a3ca8f063c08efe3be8ed23aa8ea63a88e9a3a58e923a08e7e3998e62392 else 0x9ab26ab9aaa6a79a8669d9a5a6929a3e68e9a3268b9a2a68699fa67d99f267b99e267199c266e99a2664997e65c996a658995e652994664f993264b9912642990263c98ea63898de63598c262f98ba61e98065f2973658e95ba56d95aa5679596559951e53b94ca53194c252a947a51a))) else (if page < 35 then (if page < 34 then 0x9ff67fa9fde7f59fca7ef9fba7ec9faa7e99fa27e59f8e7d99f5e7cf9f3a7cc9f2e7ca9f267c29efe7be9ef67bc9eea7b99ee27b79eda7b59eca7b09eb67ac9eaa7a99ea27859c3e70e9c2e7069c127039bfa6fd9bce6eb9b666d89b5a6d29b3e6c69b066bf9afa6bd9aee6b59aca6b0 else 0xa3ca8e7a39a8e3a37a8dda36e8d7a3468cfa3228bea2ee8b9a2de8b6a2b28a5a27689ca21a885a15a855a152853a14684fa13a84da13284aa122847a11a845a112843a10a840a0ee823a08681ca06e819a062817a04e812a04280da03280ba02a809a022806a016804a00e8019ffe7fe) else (if page < 36 then 0xa5fa97da5ee97aa5e6978a5de976a5d2970a5ba96ca5aa965a592963a58a960a57e95ea57295ba56a959a562957a556952a54294fa53694ba52a949a51e946a516944a50e941a4fa93da4e2932a4c692fa4ba92ca48291ca46e918a45e90fa432909a41e905a40a901a4028ffa3e28f4 else (if page < 37 then 0xa73e9cea7369cca72e9caa7269c8a71a9c5a7129c3a70a9c1a7029bfa6fa9bba6ea9b9a6e29b6a6d69b3a6ca9b1a6c29afa6ba9ada6b29aba6aa9a9a6a29a7a69a9a5a6929a3a68a9a1a68299fa67a99da672999a65e996a656991a64298fa63a98ca622987a616984a60a981a60297f else 0xa8f2a09a75a9d5a7529d3a74a9d0))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2376 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 8, refAt (2368+i.val)<10813 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2376) : refAt i<10813 := by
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
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5759, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2376) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5759, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 117871780529644829 98588957881994822 44405703686691698 128151213437946618) (.w4 298549601233866550 59604308527226142 71997402471531798 334324710406031630)) (.seq (.w4 44404054205467386 334184174816266378 332916034401667754 137439887746730594) (.w4 330954234891800374 100109699703186662 58198192169747038 172901087620827686))) (.seq (.seq (.w4 321384210204526542 332499499671422190 54115971671333090 46655892632832398) (.w4 94789140219495710 272258073573524770 137438148436762234 251437665598507618)) (.seq (.w4 28931284120970366 332917481802763206 172940743090704182 235809572594065981) (.w4 152498003393880934 132231960883175570 133491992597040822 51440997377969986)))) (.seq (.seq (.seq (.w4 297915632691381722 54965202730688053 61018791757808910 45815135651436474) (.w4 91409344686263070 76071861640176906 101972494439089494 16678275146913522)) (.seq (.w4 332922201753717702 137439887746730594 95781960747519798 200455528900535526) (.w4 128423961185555270 200243991821097518 51161360807693437 100980743643268406))) (.seq (.seq (.w4 158262133896317478 200199079357781450 16255869292972554 128151514171247662) (.w4 277051196015747942 128144337242752238 5182133720785766 148550023436375609)) (.seq (.w4 52258854714149474 91412080412132662 93248771802207690 128144646411979982) (.seq (.w4 270471998801383222 115478190888262445 128147004557951554 22598397904751194) (.w4 205974950327591782 235245630343152650 93665018413385934 10910237149436718)))))) (.seq (.seq (.seq (.seq (.w4 26678006871689766 291541141182021634 281973659209370198 61152923638236966) (.w4 5146979371517766 59745342394403714 79588653973571778 46374550809414030)) (.seq (.w4 132365014442378542 94789140219629230 45389259524345554 274516779943920922) (.w4 137580625235091538 137434338773509246 332354501784570466 5181657161860466))) (.seq (.seq (.w4 50316553423230713 94795002940039818 137434076623736530 57914973338537782) (.w4 13588191185052358 92963044660942586 151645006895188622 131237710265913866)) (.seq (.w4 147428718922239638 293933055713025502 159531777888553974 62984559515993494) (.seq (.w4 66359969953155274 50596864433522366 246221633931904286 229199282888580658) (.w4 128425812232307358 137439887714228782 90433978920013638 47925038347388274))))) (.seq (.seq (.seq (.w4 57922158806237330 128151514171247822 313080101606204606 60737634637350591) (.w4 318843625404172898 330947036704608054 292911751996450038 45531478841166166)) (.seq (.w4 329678062792155670 235809572403612718 95781891849528166 37368244935528146) (.w4 313071554311554022 333903055463228102 57921067973155186 128144337224927290))) (.seq (.seq (.w4 117869143599812406 94792997021486662 95078349313647298 307021762344193242) (.w4 109714933155824078 318847976206043478 332924671578023038 117871776234409718)) (.seq (.w4 132506580873580102 93524135042027182 352318442770230 5139811178054574) (.seq (.w4 84097807063746903 332924559728249442 111501842757779602 19916495748275042) (.w4 287600139165178630 91409331654557710 331367500842864346 308151025221180942))))))) (.seq (.seq (.seq (.seq (.seq (.w4 308004682629841358 128426868788497454 137015936006693734 332354501562796642) (.w4 135463945283241330 60732149682736406 76217632831506002 85224986704808322)) (.seq (.w4 137432723875235102 206921619344527174 117871565774594614 109957458417618502) (.w4 95074467758149934 22592376460088290 51869355899424862 50316493295257678))) (.seq (.seq (.w4 277753398442922130 74100055275151626 128144337224272010 137017675249162798) (.w4 49049774516544638 117871776418694482 45530430881071250 50603427130973874)) (.seq (.w4 45812451267380818 137434355787832866 20623686775841474 318844690540596210) (.w4 147392981794492214 168397363405196950 74100055275147646 70159646014638218)))) (.seq (.seq (.seq (.w4 14991345117237766 13019229137994170 206822000596288518 232015153576738818) (.w4 137011864190911134 47922611665309510 117871780529377014 16961798720654918)) (.seq (.w4 17003610460201830 110270083583779077 45106882663615542 137017675281663214) (.w4 313072005367014526 22447631716352483 109708275956521410 54824615506675110))) (.seq (.seq (.w4 70305906707862442 16961193156483594 56930558233347610 45811441928701366) (.w4 128144049643265714 137012139246423618 90433979139690310 134766304889996658)) (.seq (.w4 60732149682736406 234545854472495810 306740888792009602 91981954071595654) (.seq (.w4 93521557813003966 332361609774829114 269829107680879862 105201768647431930) (.w4 37085395700616770 106469265230594050 313215191001277286 64393501990749887)))))) (.seq (.seq (.seq (.seq (.w4 49189751544416522 65093302476540470 45953682827707678 93528945407631418) (.w4 137017675249159738 328700077081954978 93386256945095362 31038429571910302)) (.seq (.w4 72411681960558778 284084403461360466 262828197984017954 76774982105242922) (.w4 60731127508829102 308151025240970998 93527643874853326 137439887714228782))) (.seq (.seq (.w4 137011181260967750 328700077081955898 290272558058769686 92826473495462034) (.w4 333449878416073974 233419783020972482 137011855568735058 328700077081954826)) (.seq (.w4 333480726930236098 93522953748423954 328700077140545082 91974781479362618) (.seq (.w4 332914685702248506 138698763253949670 247915895464330566 186126786541722018) (.w4 50597109249804522 271976594300929310 91137713772764850 91973810569549882))))) (.seq (.seq (.seq (.w4 90003112054037398 5144591353061434 93530160937247990 328696602512002882) (.w4 330988942686095950 329122577366718309 305471047055252434 235809572426812146)) (.seq (.w4 23717052380286774 209636135330358118 211468193146017530 93523984554071150) (.w4 137015141251223098 99124537284829266 10069402862298250 22595022172258310))) (.seq (.seq (.w4 328696585323872554 128571377458545314 225005406189823115 104078316935905586) (.w4 137017675281671306 96440521855278066 3308145096070294 331515192068341762)) (.seq (.w4 93520217949807862 23718448058142266 128571377432732518 260861060167139475) (.seq (.w4 211468193141298938 128144337242625134 23718448158150210 128571377432732518) (.w4 6317114860774 0 0 0))))))))
def a0 : List (Nat × Nat) := [(1183,2819569409158430408062960427991087),(2116,407090596278863039976559240326892384244610332457549848),(1628,2620643851183259202643851422278179023174885383),(1465,430845148013003542981243174959),(2369,5172640918530811610740504238063755),(1550,626460228246639550417976147996),(2351,981898523388108830),(2361,37887541652172023037365814100299735071),(2338,345761281730476880189826596071246412374045),(1598,41873258042752797800328873590661455886),(36,2810200183542391276937169819863717305932701727),(1470,23295224911696611190363419991725987063172998365215)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 248620734027470333 128426868784306042 318841503698590254 98983799624506354) (.w4 13446475543421786 200486722116062978 128148765462697730 23721463125184062)) (.seq (.w4 212763821708223334 260828067310413045 263400360859343234 224549452450305786) (.w4 137010798924466718 45952196846748322 332355502438162514 96476040273100947))) (.seq (.seq (.w4 318844690743233426 162456290873904950 164594861378703078 70305228260449978) (.w4 80019409296755230 261852239655144098 133492361838792502 272260710895782534)) (.seq (.w4 46656884787579278 46233680185984298 45952196600207586 91277252798914642) (.w4 187506511740740798 195705534326573626 109848579928165218 224972235183722042)))) (.seq (.seq (.seq (.w4 8655418120413154 207235953984077918 73960915448306302 109850177530431710) (.w4 109712605271629670 128145406874553038 137434338773509246 318850879506680418)) (.seq (.w4 82826638525270662 313079427029075230 250583508321476791 228916197222061946) (.w4 215068349235962 22733728104782986 128426868799638402 328696585291373102))) (.seq (.seq (.w4 251718728194001442 13449021326724678 15417427439983862 218080582964543774) (.w4 328696314631357058 128571377458545314 203580941108813635 31740265926040530)) (.seq (.w4 292666787547653262 93523984561411182 318841503790599746 281548521763577938) (.seq (.w4 330952581325589126 193769891375550010 298722635523496913 128145406697084290) (.w4 281549526902446638 330952581325589126 301532777050707331 80019409087307022)))))) (.seq (.seq (.seq (.seq (.w4 128150075410025346 137434338773509246 133499607405628002 272260710895782534) (.w4 78884764572912014 46375280936551726 281590084252796194 186407621557163561)) (.seq (.w4 178387697913111606 80574649546514558 228630860904467662 70020428876284494) (.w4 58342850835319378 286762642169203238 128571377423811930 137010790549360186))) (.seq (.seq (.w4 274518201307571326 46381311150591670 224126977845429538 291116897012745730) (.w4 294636764711029282 96062266375512770 318844690539027042 313220834573750070)) (.seq (.w4 23720939225523307 330384313223184682 142781538507891014 110270165202049542) (.seq (.w4 17241160820268302 10485632427819014 132232600580328290 45952196623142578) (.w4 328696585306703930 58344439150906938 294642524056134762 91278292222152250))))) (.seq (.seq (.seq (.w4 274511363951109310 313079427029337382 115481596851429559 193448731061718114) (.w4 79870528480027734 318843625404173518 133492340542082870 82826638328531590)) (.seq (.w4 78884764572911578 46375280936551726 313073027541959970 323065762995149863) (.w4 232850975510563498 23717052160999966 330384789763760998 19073367952530718))) (.seq (.seq (.w4 70383796945506 9782494546821378 116045792450254266 93525676753357558) (.w4 92826404594060858 45952196631267874 23714586965377666 250583164594365286)) (.seq (.w4 65660572239236678 9122306582710494 224976037196401893 9080581026552866) (.seq (.w4 137010790449090118 45389229502964862 26810798626113802 94787018585473030) (.w4 187504153809060482 19114668267865930 129267475400692773 70633066791150))))))) (.seq (.seq (.seq (.seq (.seq (.w4 197391231587392466 98730893812760642 217371492763370014 211211468610598) (.w4 10485129734592566 91272442468437574 86063867086701218 78884764572911922)) (.seq (.w4 46375280936551726 253583323874788642 79870528261661781 128149220627647366) (.w4 328696585501477466 70723115545725518 81418503219643678 94933982735737538))) (.seq (.seq (.w4 93242496802556670 313080273115875918 214134530531170247 234680558782319162) (.w4 98589636406739706 22595022196244486 93242496722862378 318841503877107510)) (.seq (.w4 313078529583417990 96475877095937991 128149194997438406 45531470271030118) (.w4 45952196629955850 74662657102645442 61159322873300262 44689840399426242)))) (.seq (.seq (.seq (.w4 259030751279647954 93245782372455802 313080573870154598 115475747102039235) (.w4 190350736703162006 318843625404170986 214176827365592886 129408234508850217)) (.seq (.w4 214132915512213518 2050423937237638 128144491891858386 64499490211434294) (.w4 138421901986832478 96054699593108690 61153245579649894 115336375383820554))) (.seq (.seq (.w4 313074453720272694 48490599589648371 23722227750997762 115625577141832922) (.w4 137011868458359842 313080101415494782 285065107700096195 204145871074434462)) (.seq (.w4 259031464169508614 90846742478395378 253404713363375946 98590130373201110) (.seq (.w4 93242501017439814 91278292222157670 81418503265128146 112626965275544102) (.w4 26251078690872606 93245782372455602 21998138813514318 95638349639909382)))))) (.seq (.seq (.seq (.seq (.w4 112664948605125102 233558219414245210 128142116896443050 81419469672094254) (.w4 250583302048778374 260861107353226822 318841503659265746 16405397479989954)) (.seq (.w4 62813586689560122 21465875095946902 65374429631942202 66886147688702662) (.w4 26249678379747914 93246491121093734 128145024369230498 201016223996126054))) (.seq (.seq (.w4 197532291217948678 93664236625920578 96060463433719070 107735202406931650) (.w4 2044819024585342 128285074875030774 23717052380289582 132507238071346022)) (.seq (.w4 253401389055805706 128567606307916534 200480567225516643 101120540491978906) (.seq (.w4 128426868779062382 94796428677812022 87470777890178822 45530624077661470) (.w4 72137073501504778 65658627619624498 21466012726003934 23718465205243450))))) (.seq (.seq (.seq (.w4 85218978070733670 91411483382319670 46656300658001526 82825818012321066) (.w4 45389229475432250 91269912822094062 291116897012746830 132372599548348958)) (.seq (.w4 261852196956347962 313073396980191030 199919803657520787 79870528383946602) (.w4 81418503262506822 253404712355340994 275216747743349986 128145406655269542))) (.seq (.seq (.w4 65100818634836570 59745664483657742 224549452295505198 92819158907033826) (.w4 91136407892722974 272260710914530342 137015936008789626 313459378133995330)) (.seq (.w4 115764317473937770 137011855601371890 228919091032204414 98730893812767078) (.seq (.w4 96056254489108450 70305662103263766 198652770936490210 235809581016354374) (.w4 86063867086701218 224131302911314486 46094360052303362 55149850))))))))
def a1 : List (Nat × Nat) := [(1667,708139787176623006626988924935),(2093,8043712756927003467835),(64,89728001479460072053796953294535491644),(135,10060701633917669277630650127868016),(1801,332154640649854795119912447773246614888479),(1532,46590895860087559165669714827386864152620328419405),(2207,356550004648994243759856271366),(1068,366702274926952179565291963433201502891548666678722622),(420,10684725719889582615633391021582004634665815235432135649022556965320253468)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 253541366318571601 274516779774582966 137434338773509310 260823557693573730) (.w4 93242501143532106 263393102241801062 22736524017570379 98589636550789714)) (.seq (.w4 59188100574945126 253541366472575526 137015936006688314 318841503658086210) (.w4 272260710895782534 45952196600207586 92826473270943826 26818026186842294))) (.seq (.seq (.w4 88037881003838674 112520311485440126 128144646498356438 82826904863706934) (.w4 59751986668571062 72554373621024046 318841503657822754 81418138290817614)) (.seq (.w4 45952196610426570 215724939517036358 103797336004168505 93522322483778778) (.w4 50740045999705658 253575270778078494 253541748656642033 72137993805827642)))) (.seq (.seq (.seq (.w4 93241371389272182 291540539955937954 46515163738736426 81418138290818886) (.w4 45952196610426570 215724939517036358 115336809170278333 61154619885952410)) (.seq (.w4 59224852441270794 115336813477830337 128143289417406450 45670713289281334) (.w4 74663644981822882 292384333271991590 23717112288708622 64537035522122598))) (.seq (.seq (.w4 137572314397476514 61152923374786098 65514703179155258 250549721043634742) (.w4 217653919554062 115616536229250014 128145406696689874 91278292222157670)) (.seq (.w4 326162218618559806 92677476530725746 218072744674006038 23717112323048066) (.seq (.w4 313078580963124070 20343351275853811 261141585868432314 327286551937092466) (.w4 187818269296495142 74103800380594694 93245782372456402 23717099624927030)))))) (.seq (.seq (.seq (.seq (.w4 132367643008246630 65514801977428534 313073448477199014 115621952133306323) (.w4 266634694554225190 137011855681462230 63262911955674238 70722836387268002)) (.seq (.w4 45389229490112186 91270475526375426 92826103840836186 59745033320860202) (.w4 199921800582595886 65092954603455862 65522185012053278 214599039816239670))) (.seq (.seq (.w4 218080273726898937 151507340127440082 332499486768958338 214556742945545922) (.w4 292384333284056382 224125951357949490 294636738689960202 86063381514094666)) (.seq (.w4 46374933061502990 94790737866982702 272258073573524770 93242496874258042) (.seq (.w4 137015936006688582 91271093816463170 313080273403052706 278592669331923127) (.w4 79871220024023366 98729811259492406 99149571371502322 249035997304258866))))) (.seq (.seq (.seq (.w4 272122245381691278 93524134876874786 137437353716289082 330944927875665718) (.w4 294637529032500070 109676528901623366 137017675281670634 73963276668216446)) (.seq (.w4 96442171074480590 318844690446483762 96483135422765011 278066205346172474) (.w4 72412132925969701 98700619497540018 318844690539027354 34699931135217398))) (.seq (.seq (.w4 311953849223158386 128149070219905790 285063784850201134 318844694857322230) (.w4 224972239450115846 212170970048695354 134765875370724922 249009008728542486)) (.seq (.w4 238207040260349130 10769387921285794 128149852149326206 23717099446405722) (.seq (.w4 271413644431139686 137438457446205814 294637529179295558 301716090362334790) (.w4 278029719525072797 287183020683761618 234970443146267098 261851827420340342))))))) (.seq (.seq (.seq (.seq (.seq (.w4 330946989240946486 46095451163397398 85642960122748466 313077382839338254) (.w4 41307816671486335 115616540349894698 318844699146128954 196089862162419510)) (.seq (.w4 241015626795255754 352447393500258 197526312798322978 37930030953861146) (.w4 72570019709022 212170463211886130 115334700347623242 235809576721386226))) (.seq (.seq (.w4 91271094035483226 134902086238405282 128567292773732086 93524242361813558) (.w4 145074720568706758 65656733592785285 313072885878687798 204569466359551443)) (.seq (.w4 41309263930005042 331933676314497066 41869714171167282 40890912601998390) (.w4 212170463335874562 328699600391179838 134902085963549218 128567292773732086)))) (.seq (.seq (.seq (.w4 61012555406838326 128145024369232630 10775972310880054 95915087430748918) (.w4 137017675281664610 64393501990749323 313073349682988874 225004388282566659)) (.seq (.w4 72130975809866978 92819219105514634 134765875370723874 137014466941488406) (.w4 40928978950883938 112667886599212133 48062455902440438 333336751992799698))) (.seq (.seq (.w4 3307595126345646 285069810650388550 81565550064107826 235809576721386150) (.w4 318841503655994494 135323207610471150 213712682948431126 85643187666093766)) (.seq (.w4 137015935759222806 72411836779006562 137579177754429238 224132887711518530) (.seq (.w4 313220834797756598 210194215847240963 239474038588114894 72130975809863986) (.w4 61014127203919106 72834263992440762 64952560709863166 271420683799168270)))))) (.seq (.seq (.seq (.seq (.w4 93242501017442530 137434338773503814 23717052160608866 294637529203942590) (.w4 110098741366689350 128149581553795718 263399939727494718 97327289766683007)) (.seq (.w4 318844690717671730 97320074333561215 128150182850920450 134760262123327038) (.w4 45535789941886726 308154310972218894 91409327342422786 301673127784943642))) (.seq (.seq (.w4 128150406201017686 91272459656564290 247214012096777994 128290258964128894) (.w4 301715544936221974 22729205524531965 128150182849216514 134906612859080254)) (.seq (.w4 145073204279578358 162349645919100469 137012139036579378 313072525021743670) (.seq (.w4 97603585061854423 97042847020027698 72839576646917630 45530022788531966) (.w4 92683919183906070 208368352141838982 48062545943005454 214557236700056322))))) (.seq (.seq (.seq (.w4 145032771341320498 137575088989736506 117871776130730530 247213385033125446) (.w4 137014467127878502 224133656525081186 313220834763941054 21042030567657499)) (.seq (.w4 258328287793846494 99152539150911938 78603809336139090 45811442104997298) (.w4 271420683759583990 94786700641370750 212170463335882050 137437353716025954))) (.seq (.seq (.w4 23717052202290998 261705489333292794 318850810995351382 128567292767182142) (.w4 330951043883927238 313220834624610486 78609100852600663 273392194047116558)) (.seq (.w4 48064173768640962 10772965628644098 261705785823398438 318844690523822306) (.seq (.w4 330954234891276098 231273718840631478 128144831182209410 231347277507797862) (.w4 116041411383595053 8455932288706 0 0))))))))
def a2 : List (Nat × Nat) := [(1801,4315541321318671226021679989243067273866485791),(2093,981898527481897019),(2077,67707483634178955783282695),(420,6110751312459207557951118026871564111268544544),(1524,7379400270195695296543),(1975,495228609743338058005749137415),(1669,594271671568078780985399042055),(1396,10953689685487529338495286048579696),(512,4973651507151310414170392762859367541077295166),(1598,5111481694671972387735458134761486),(2143,512559769850589025881467346975),(1592,981898527884550203),(1643,6369300605033907978928899802751002),(1968,15019258333436524163045849098787479392116081565360268067242088384617209882)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 10062736880377537 95918626307250246 93245782372585018 91271094035484470) (.w4 134760262123324066 34696233153171206 115760112781690086 137017675281665070)) (.seq (.w4 247494983380477054 110269838626198622 128286131311810030 91278292222155310) (.w4 90427966004858618 117874121205417322 313080273116925510 92118284850077379))) (.seq (.seq (.w4 128144337397687046 128567292775310182 313077850777912682 102529276924825627) (.w4 277049053849390130 85224918146551850 41870800840492446 94786700807577138)) (.seq (.w4 128286131401203622 92820572028473154 134906613145207458 128567292773732086) (.w4 294640771651929450 79877468040962754 45811441961999906 50596667046830026)))) (.seq (.seq (.seq (.w4 66078516453246358 48768299359735618 254490104429610322 211116990472158) (.w4 237360721235214778 50600725733378618 260999070173299842 76772993695292962)) (.seq (.w4 109848777293891642 95914138167348450 235809581016353378 328696602512002882) (.w4 135323207506922062 48768299351346454 91417990409553234 330950876109144362))) (.seq (.seq (.w4 259273851888804710 115625474085028718 137011855583808730 117877376768091262) (.w4 302661566162112070 116604189587219634 92820554840345830 10491782662522218)) (.seq (.w4 6967745068603462 330566730237550774 289709208583217213 66079792085664998) (.seq (.w4 45811596547263034 330529591435402786 91409211325483066 137012139068823622) (.w4 318850879506681670 90427759830699782 294640771651929450 82689280050438850)))))) (.seq (.seq (.seq (.seq (.w4 96054781106128694 78651725120790 91415473615473286 115618112326140550) (.w4 93242501017439438 328696602512002882 134906613145207458 128567292773732086)) (.seq (.w4 224125912687643146 81566366072769078 196866116283471942 279866487857155297) (.w4 276487211904861818 137017675281664610 61011163724844870 74104959911796918))) (.seq (.seq (.w4 313076549429696738 172054369293213459 74100630784379526 23724297771095514) (.w4 128567292944655550 196865553559782762 213895829853169 94792791016808094)) (.seq (.w4 249035679323063258 115337904425470014 328696602512002618 117871776405586594) (.w4 65516107674750534 327256346596549318 80292938428650918 64952560695314390)))) (.seq (.seq (.seq (.w4 275776506486523514 93241440293953202 91271093857488706 48775270271746722) (.w4 65522292400260434 279901234330142778 94794298642205925 91977955350355730)) (.seq (.w4 137011855568738374 294643662428504738 284086210729842914 94787113116441466) (.w4 128144337350890990 328696585424145982 134906612859079202 128567292773732086))) (.seq (.seq (.w4 87892904451574438 267756238243996358 74104294215975210 93529765598137394) (.w4 328696585501478458 204954975092147562 35680911119811758 155445417117680002)) (.seq (.w4 115766211573390538 137011859895946286 135328825324151934 287147575287680278) (.seq (.w4 239468188754053350 50597740809359386 271420683799168270 137574805632649862) (.w4 93524255175286034 128567292944646818 224131122620865738 277086484662526134))))))) (.seq (.seq (.seq (.seq (.seq (.w4 66078958834749697 94789140328156390 318841503698587194 74099750100863498) (.w4 177545084412994242 249041163988435846 66079603113009926 45811596547263034)) (.seq (.w4 277044535543799330 128147489900791866 137437353716289086 330944927697669942) (.w4 135463962278568806 48768299351346454 218644679882769746 46093457133773506))) (.seq (.seq (.w4 333485499762676230 115336633078974914 128144337229259598 328696602512002882) (.w4 61016373522924882 224130456778645686 45818334526546626 80157599762156166)) (.seq (.w4 128145002981034046 328696602512002882 90433566824923810 294635793943823698) (.w4 318003194857588550 91415472508216002 318841503659266074 116148039422512406)))) (.seq (.seq (.seq (.w4 58345689851304598 275776506486524454 74102713835658930 196823239629413286) (.w4 137012139068823622 47922603299376966 218680426961246434 199643289090195741)) (.seq (.w4 264519637776007814 328696585501478458 261709397747764502 172054369293211099) (.w4 117877677480807046 182862887369510470 34551055641281702 212170463399056878))) (.seq (.seq (.w4 137015141251092026 318841503655994494 117871776234147578 116293050527321670) (.w4 95076422046124490 128148799875386366 92826103905589806 95212834434780934)) (.seq (.w4 33143689277801510 206814742013084018 34833792194814662 42292686947680902) (.seq (.w4 209066550537682954 128426868884577650 117877376768084514 287851443243650630) (.w4 20621359971501478 110135019788896842 131808751742820918 246224730699930526)))))) (.seq (.seq (.seq (.seq (.w4 10492916536122618 93242496868616742 93524242406646910 90427759830699782) (.w4 45530920632911186 87329821332283058 85224918195701014 137575089156195614)) (.seq (.w4 218641694740783950 23723258510640490 313073375685583718 195001777254539974) (.w4 266629033618510342 62982180039892902 276480193928299934 93241440337337890))) (.seq (.seq (.w4 23717099446931266 95210373354169190 294640604286879802 70624589145777342) (.w4 208365216705224465 116601702772054686 318844690620024790 128572687236402998)) (.seq (.w4 330950876342983998 112526882589939163 8655877397222598 92113191017840758) (.seq (.w4 31041350245482498 6129517500374866 128149555635093802 137010790549360190) (.w4 318841503655994494 263394133019397894 92117639545987782 265790299725564466))))) (.seq (.seq (.seq (.w4 284080009919137534 318004376047783586 128285074713151938 23724297811595074) (.w4 128567292773737318 261709397672658282 218643760620049882 224134550095858186)) (.seq (.w4 273357092602192578 78322557679110538 132366397625535094 206398001530998446) (.w4 93524134876880438 328696585332526658 128567292944646818 74104294374573394))) (.seq (.seq (.w4 294636691591994718 209110277687420094 94228243357436817 16264798569431338) (.w4 128144337255996790 117877677521314662 313072804390440518 182332956084575607)) (.seq (.w4 186128118028245878 91973948204326298 45811441928707446 318002735365562034) (.seq (.w4 261707366354847802 48767002355113278 294637529115724298 318844690556462270) (.w4 328696602512002882 26820229604549314 111534727976517638 319163415749525734))))))))
def a3 : List (Nat × Nat) := [(1034,63143482155812318770684345022241415227),(358,631422265859888470837221744752),(1842,628941247440607348154681483295),(1879,554659704639719221798904258576),(2351,119860659593275),(2267,6708751006736349659806721165996176729069433237043119096134118223813810595711829647372)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 2323128780262609 96063224986272058 138840695651507882 308709864777387054) (.w4 323354049912834198 137439887714224806 69455344262909766 45952196631267542)) (.seq (.w4 98589069518902054 313080573870149178 178386667075707695 115477967600161258) (.w4 92957813382384202 232294330763908630 1338352735036618 24424866979577950))) (.seq (.seq (.w4 109705364066474978 318844690742841142 52992956989547202 128144272739076994) (.w4 313080573870154598 16115187858310627 115757930746679786 318844690742841142)) (.seq (.w4 91973952526258667 52992587633631938 94790609066861358 45530624112002590) (.w4 173461413341103370 65095269821125414 316915193601656094 9363902731846761)))) (.seq (.seq (.seq (.w4 37788138037253390 100982551666697074 31463648504515794 178387697889510034) (.w4 292673315905017962 49052836581541950 115336809176179502 137580625335356986)) (.seq (.w4 55100275085741778 79025502061267250 328697667578561806 316915193616076598) (.w4 33143740976666569 240034003355507666 98587493224220130 137011855568735814))) (.seq (.seq (.w4 318842147904758910 84944837806228446 206506845560572162 16256264407028550) (.w4 235809581016353838 250593129040388966 65522600730922566 309702303014914614)) (.seq (.w4 190772828730631046 95210278851904994 172477320400937774 328702134389116474) (.seq (.w4 93524255175286034 94790772437361854 55100111860473466 291116897012746042) (.w4 320110768707576514 101128524795806154 79309794630764138 215540616653245066)))))) (.seq (.seq (.seq (.seq (.w4 2323128590994534 195839146383180090 276206742004765026 61441665456998766) (.w4 113789495685096362 95914941390194946 137439887746730594 330954234891800374)) (.seq (.w4 45536954904940242 79589169291920650 291116897012746678 101368597567316782) (.w4 88877487088934766 16118937197021866 110270169613410574 93523310261242626))) (.seq (.seq (.w4 328696585501478458 45389229504794322 103901068976136274 251146539953887690) (.w4 24419300821241414 23157008917570406 190779705043782318 147284493889242730)) (.seq (.w4 128144337224933646 73961624213327670 71182643560486 44124095282617122) (.w4 248334516384932710 23013407664834890 331367208852982354 96764687628441866)))) (.seq (.seq (.seq (.w4 3308145050323902 24425412440424486 137573740402511430 93524255175286034) (.w4 132231247731827902 45389229494574650 291116914193140034 8622725890508006)) (.seq (.w4 40040053996717266 193446995764117618 100282038459238970 109987053673972606) (.w4 88883435605657194 297732031656300634 105204607678351498 93521678108395850))) (.seq (.seq (.w4 328696585501478458 94790772437361854 46093458066441486 316872712308458778) (.w4 53032403148277982 1337107095951625 88882636754583554 251146539766581930)) (.seq (.w4 99012381737427214 93523984514091982 330948385315163706 331332850384576122) (.seq (.w4 44121947872887442 109855026611028426 106048710694472934 128145406649502882) (.w4 272266770966586214 79315245062752902 293370118481020387 293798442754442554))))))) (.seq (.seq (.seq (.seq (.seq (.w4 100143736017717158 11332118876852738 96766500222992698 272542374667029438) (.w4 79870983593201754 137439887746730038 94796798151036726 55107035428490934)) (.seq (.w4 47219955005588838 83388347019888086 51440971524016018 91415834169771286) (.w4 328700781511903842 291116897012746430 11051059554394818 113789495685096002))) (.seq (.seq (.w4 137017675281669698 330776600538588350 46093514114405186 26644666336740634) (.w4 24141210387023058 192885377191447478 330806694146280394 148695867499940522)) (.seq (.w4 73959987824101194 137017675249159738 94790772492013382 46094055085246214) (.w4 45389229490111770 52990149090025554 274518141229801026 283096542986478274)))) (.seq (.seq (.seq (.w4 223992120169794782 261852128109339494 133492361838792502 272260706600815238) (.w4 83810576665348286 46657022200186126 330954007401530666 67910808790470202)) (.seq (.w4 129408199076972410 214414205607809510 90988549313334074 89443623930758718) (.w4 201187527579477178 65373269865333630 103795854297729594 76914547376202198))) (.seq (.seq (.w4 321236862953916394 321518264727571190 52990471183862026 128426868765826626) (.w4 137580625202584110 93524255175286034 132231247731827902 57071789630365242)) (.seq (.w4 79025502061267382 59744448976193870 316879339215193390 194574737054606018) (.seq (.w4 39196668445397422 37788975668203070 105594239801557586 24418690914522474) (.w4 105488685314677538 96056224309775306 309701882089378766 80574228843137874)))))) (.seq (.seq (.seq (.seq (.w4 61440067833891038 148551646725999558 128144337227155514 328696602512008038) (.w4 274511363821872318 82825998370801414 45530989149881630 313080213236417802)) (.seq (.w4 199781015958358223 160658309298591386 112240915092144710 88180804903963814) (.w4 19919742847355694 495370801054202 251152497096334310 128566691454059318))) (.seq (.seq (.w4 235809581016353378 272266771145099866 45536954904940242 46093269118944522) (.w4 95922268704146714 318842147943687406 160696585853273054 136061890554043365)) (.seq (.w4 25826611200197369 31455981865600146 321940021918237330 192925642498313786) (.seq (.w4 102536565335065309 192881610533446574 332635946475130426 272574393873532154) (.w4 128141820313013017 10910089933333350 176562607337055166 156576329416903206))))) (.seq (.seq (.seq (.w4 319546651380752042 128144337302914770 137575076145996646 45532651567654014) (.w4 87470090686760202 79314458870875422 81144832227216038 135992502193823354)) (.seq (.w4 308710856925184314 99018622132102010 330953934235308502 46094196823231110) (.w4 81138089328182554 137010365437779578 2887861116768727 310537613884853022))) (.seq (.seq (.w4 251152660198918694 96760233774089014 128573846917417934 137439887746730594) (.w4 94795007292673846 160689447632445050 193865905265115837 113927879459149686)) (.seq (.w4 198513072832449514 128145767497013806 193902137882903802 326159144319124157) (.seq (.w4 28923317137908654 92959183560050238 84940118828717502 69456843383444870) (.w4 61151948431099478 65100857328339514 193905359013349958 0))))))))
def a4 : List (Nat × Nat) := [(1232,129968417997675888721125535),(2273,745941322544824258476900853762315684929664),(1705,42207532638482066199110010677368561670),(2251,76170591758965187367510046),(1355,49328367819617210071379020987128027398540924026910),(1152,1247918824234990389607791911063),(1382,702384681037038746182079985926499283148829),(563,76170370348458772055826462),(966,2920983929731963059059241712353297),(376,7379400274593741807633),(1141,5172638436605070694514413273718814),(1377,37460924208335624852060065158449354070095555510955604789228184447161935373630378751081090614424764446)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 95916779550479749 87470825132985914 313071606147777786 98164743966463367) (.w4 56226699086858606 76782030231379942 95916779550478230 25798914036665914)) (.seq (.w4 21187586961771090 245097885840380506 216814869167672490 298576537989220162) (.w4 93245782299190154 57071038078591846 59744466156587446 79314458871399726))) (.seq (.seq (.w4 61152915034146950 160654649849486970 330948114524606262 145989730064999110) (.w4 24984123284062862 270990048946755006 168258116521495498 34833410999259490)) (.seq (.w4 106330125321569530 61154723218394046 76774776096098870 93245782372453030) (.w4 137575076145996646 69462327925351614 83388364200282550 316879339215193390)))) (.seq (.seq (.seq (.w4 266033941434140878 98167733196889058 148945217148227142 99150267091197842) (.w4 93242496729811638 41416553542124794 31463476764804210 110270951031636034)) (.seq (.w4 320116834118732494 318842148125871674 71499533091806 114211807093133234) (.w4 318847976206043878 137018096157795454 141370809234921335 128141820399525346))) (.seq (.seq (.w4 328696585501481518 210338478161103506 99155506961646262 128144337176562358) (.w4 44829071411449410 102492839357653862 308567705666388282 89441532239484790)) (.seq (.w4 148973421213978714 128144337195041758 330954235060619866 274511363821870650) (.seq (.w4 89722551902995726 95217795055027486 137010365437776342 308395568950347914) (.w4 99012381737419574 330953934335577658 137018096324774534 232147812074029767)))))) (.seq (.seq (.seq (.seq (.w4 28929218259259314 148973584312110034 332633816126260190 318844699145997894) (.w4 160654263260352310 167267241601696455 176837047201759970 223986442258154430)) (.seq (.w4 283375965839230562 94646963914735618 142638563486668442 250583160427452130) (.w4 235808515864858902 78746698817407578 45952196602956278 76914100479270994))) (.seq (.seq (.w4 204421964238889774 44825772956257858 79306083897510534 330949106679096166) (.w4 298543781380951862 224555628570936874 11048238676904750 128144337287055910)) (.seq (.w4 330948402325693286 65092473533701690 59744466156586582 91980832823379246) (.w4 76921414795724490 313071305249202990 99995748612870131 102253393989407234)))) (.seq (.seq (.seq (.w4 283375789661553754 32866165638889474 142643983725429686 153904090707728098) (.w4 235809572394176070 128423840930399198 28122043589132762 28079918663927265)) (.seq (.w4 298576537964320058 143632023648805334 137434338773503814 272260706433436258) (.w4 45952196602955578 45389229494569158 291116914193139362 61153245525379730))) (.seq (.seq (.w4 316872802487306506 143667345416717694 95633230081754681 215539710556178970) (.w4 31464558917387514 10912260005730287 250583164789393958 23152277048334286)) (.seq (.w4 71286482330126110 143625602698650178 128145406671783294 272266770967105334) (.seq (.w4 57071171155069574 46656300646204702 160661513347597610 24983388878604854) (.w4 34842258658107002 64356600929913038 33708623712029270 128426868856654762))))))) (.seq (.seq (.seq (.seq (.seq (.w4 153904090707724854 128564578525315546 297842254479952514 101970853789369974) (.w4 129830335419188162 36668654993867686 250583160485646294 128571364420028934)) (.seq (.w4 45670713202772578 291116897012746042 61153245540197166 204422264863787274) (.w4 44825772956257858 96757532453571206 79309485383553010 100105829937652582))) (.seq (.seq (.w4 91409344596091154 93524444116358882 328696585501478458 45811437629017810) (.w4 91981619030197522 313078920203405002 101262386111483891 11047963931120546)) (.seq (.w4 204424378242500418 44412094358299094 76914547094127066 106330194070539434) (.w4 91973814879326194 128426868841579206 330948402325693286 65099465786334778)))) (.seq (.seq (.seq (.w4 59744466156586582 316879339215193390 160696581776148686 501040182267861) (.w4 25826143034736642 58480388612227678 183599207027510218 93242505312537254)) (.seq (.w4 78746664274699390 23152379880605754 267193233375699814 45952196601121726) (.w4 313074453541757010 24426632427373255 44834920960565858 55101954607876946))) (.seq (.seq (.w4 45533110863725854 137010799190803722 313080273109978682 309980384936231623) (.w4 309695718639600310 24983693982634074 328699600391176654 74100690776559278)) (.seq (.w4 101965016867996922 46093209014574506 45389229554861338 128145664385294418) (.seq (.w4 25025643001619302 10912676528063221 93100904435227426 64396852173015994) (.w4 81422132702549554 24984114716936006 267191489684636306 148551646725998290)))))) (.seq (.seq (.seq (.seq (.w4 316872875395713082 318843625404172898 272266771145101110 45536954904940242) (.w4 65092769891288330 46656300646204702 316915193829983530 177965979348309137)) (.seq (.w4 176844133864902894 57493027312569134 46093513917664826 61160246519334170) (.w4 204425898616225850 318841288942226054 313220834609267510 112242448473034991))) (.seq (.seq (.w4 56370954047130198 318843634082846698 57070702985282830 105773106681677086) (.w4 64356519325535802 256220077323126594 45952196610429858 153904090707730514)) (.seq (.w4 128564578525315546 298544095085929154 100706638818248234 140951375788314902) (.seq (.w4 88599237630298490 152493937187032922 45532612729048902 57071480392713482) (.w4 128429196635866786 81418503218209710 16686805089977726 46375281202897818))))) (.seq (.seq (.seq (.w4 132366049567245602 261843516615231682 150950746665979714 291116897012746430) (.w4 113655574323863098 274511363784647806 105767145443894118 128151583058239242)) (.seq (.w4 298545636979052342 224555628570936874 11048238676904750 81418146884946470) (.w4 16686805089978058 320680157701538614 332496922663527570 279577462412610494))) (.seq (.seq (.w4 235809572602186402 261852128109339494 330947058001317686 272260710895782534) (.w4 86062960593929486 45952196602955966 46515163738736834 291116905602943050)) (.seq (.w4 23298322048983746 146866477713395314 10348515610657046 1337107095945350) (.seq (.w4 231161326777466894 323911455016032102 98594258025120202 137015141250965994) (.w4 284533886 0 0 0))))))))
def a5 : List (Nat × Nat) := [(2274,4056942487018534638304190060249120),(1501,23203814157129828616587090682318966920350699831326),(2251,981898527481896990),(2170,12656034902108427832126230827727131799913763361262273409695748)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 128571377246609897 146833708323898034 498849723649650 210761443505930434) (.w4 135178398370562806 268605143958355970 128141975152829430 24281140428347950)) (.seq (.w4 155025320915870566 219907769568004858 318709759829940554 79870983602771714) (.w4 98729223005866038 128144337159654118 63265699473853018 79025502061267250))) (.seq (.seq (.w4 24285383663879438 133492400650003302 226380558951883458 492622014513910) (.w4 16122639577055234 251711783429410362 128571343098806962 98732963843317203)) (.seq (.w4 324196765274283474 305470926822245014 133493688975034978 318841521000090246) (.w4 296183880400806379 73959987797362514 98729476506453714 214557236699663078)))) (.seq (.seq (.seq (.w4 93522850603270450 137012139246423610 63265575098322758 45530018487272734) (.w4 267615119665071370 159218096192692934 109991189745173646 147283557615602466)) (.seq (.w4 313495630887590146 26670950423796058 78016176396650 249880757240142182) (.w4 184016523132601018 97323325604699170 93523984749235246 235809581016485434))) (.seq (.seq (.w4 133499538728756070 291116879832353414 274518141424836022 248897805747594430) (.w4 99018622197236170 93529383346316202 328696585501478458 316878621997342802)) (.seq (.w4 69745296673187006 323347912148067310 93242496708971726 137015936006693734) (.seq (.w4 132231247730642754 63262886185082426 46094055108183866 46656300681069850) (.w4 316878622183458090 323389118307706046 32863417007543873 26670589414539286)))))) (.seq (.seq (.seq (.seq (.w4 64670690623263151 159251054492189138 111675899272299090 156578725862774206) (.w4 113788851414569646 128144337224799342 137012139246423618 69455937014009670)) (.seq (.w4 83388364200282550 91980115563840814 168296405931460298 37788653574362105) (.w4 116465822964449934 219907769568007122 116181053717022538 318844699145997486))) (.seq (.seq (.w4 94790772311920438 81418503262510518 175152315213914818 138839501560940278) (.w4 150382376712738922 93522318091814730 137575076314942042 65093019040419538)) (.seq (.w4 82826440746403854 45530989149881630 46515163738735882 81418503262511186) (.w4 112634215180477122 111675487101977122 207518128808597038 45952196614496898)))) (.seq (.seq (.seq (.w4 24562615406633042 267615806590624614 64633982802791994 64706867098486426) (.w4 179936286974084973 93242496627575370 112667822225695590 92113186592589614)) (.seq (.w4 113789426938609934 14285402857218274 19632894658543670 214024690533202) (.w4 204287433224164938 136589905034419114 260856937047464298 249885735146559846))) (.seq (.seq (.w4 128146617947194042 137015935997513278 132508419150122818 82825998378409530) (.w4 79026146306229534 91277145380553998 198653449509085198 274511363817146934)) (.seq (.w4 253407947648604718 313220834609275694 113788439193096879 137011855568737390) (.seq (.w4 81418039363307958 73959987663115087 96054682436701414 82828193344720442) (.w4 173925905432642846 97601450346746165 152349080844045050 65657064327025614))))))) (.seq (.seq (.seq (.seq (.seq (.w4 98732963819882718 323349686085159654 318843625404172898 94790772311920438) (.w4 45952196626941702 291116879832352966 330953874255322550 313078920464632074)) (.seq (.w4 95638109393691623 24561623309031782 79876257838862466 321236338851907638) (.w4 91978011287686358 93523984733643242 318847976206306874 274511364003663670))) (.seq (.seq (.w4 291116897012746546 330953874235656738 324194492305875650 152210520686267490) (.w4 24280740845128578 219905256956042226 292673071161482918 79870983571966014)) (.seq (.w4 128567163906098898 318843625504443962 133499538729275190 89722079669979782) (.w4 79025502061267250 91277145380553998 288733057271668150 244254752831414978)))) (.seq (.seq (.seq (.w4 103796983838999186 58337473504814078 234401639185713702 93522988203709538) (.w4 328696585501478458 46093930593849006 260894380588205338 324189124575171645)) (.seq (.w4 234261103687303858 128144337273031742 267622064442907182 186409939954016962) (.w4 58338839378595954 289570184845002930 228356296806964350 128147807720252250))) (.seq (.seq (.w4 328696585291373102 251718728194787386 99967639364898374 10634431531126950) (.w4 128144337238425898 45538608506676070 50737275492041994 91277145381078302)) (.seq (.w4 286797371119831562 109289388023024481 244390650943578150 178391477604254394) (.seq (.w4 128143920616507222 132227068767970150 78744306273423026 72833052573632818) (.w4 267613719277013190 94794659198208522 313220834760658642 207245669267706831)))))) (.seq (.seq (.seq (.seq (.w4 24280384289440638 113789611665464746 318844690679665614 55101619475910454) (.w4 267621218290304286 76775844562576066 96054682547326938 78746806182415930)) (.seq (.w4 313072804189504798 103090534633344987 26670267578260734 267479054830076390) (.w4 291540548334328870 266633272750311206 61151939842476298 310119413078231606))) (.seq (.seq (.w4 137017675249159738 94795007327670086 55100275085745786 72833052573632314) (.w4 46656300645680398 316878622183458090 313220091544413374 71181855597250)) (.seq (.w4 22870591557145786 116603940525902954 309842331751877518 80574228843141226) (.seq (.w4 61440067833891038 115619328054069306 128144337422197358 328696602512008038) (.w4 274511363821870650 46094055075940102 45389229490111770 330953874235662418))))) (.seq (.seq (.seq (.w4 248904046124180162 292668144753648542 88737445575464146 321236785528506422) (.w4 79027022697138402 82833682100985270 291123872039503134 137017675281664610)) (.seq (.w4 274553209872131198 109714941921272829 274512068380402534 137011855573454406) (.w4 64925237216748670 79875124067109258 91973041882205390 95915074441913506))) (.seq (.seq (.w4 117871780700559918 98596710314348102 49338520692264506 352941119834146) (.w4 274511363890152366 317718042165355202 44130546387321490 3597466788105434)) (.seq (.w4 94793009892622346 117872850147412578 53552119797059142 128151582890724510) (.seq (.w4 149780970675709054 325424830582687894 202033172204423146 129412692643218662) (.w4 11048853025791058 149856255924568722 0 0))))))))
def a6 : List (Nat × Nat) := [(1131,97021019935556194615984184),(459,1064700371771600645917091643561),(1950,119860660093005),(255,581899526353739897117441237069),(1064,16084728029525457455419739948307083958561905577294601236478074368854330896856757690561735348078049857480306180113)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 59041298414112929 276480193928300114 49330123937095202 93525324600380146) (.w4 318843625404304954 328696602512002882 274512068198212798 36003166890823238)) (.seq (.w4 324192015154744369 330948385137560162 95916522022440214 293509666296205475) (.w4 137011855527584486 73255741820970174 101933634874842746 91411749750906310))) (.seq (.seq (.w4 128146811251921178 134761348580710958 3589813123092230 247211709781442570) (.w4 211883130145940326 128572073056078502 313221380038659650 128572983487005611)) (.seq (.w4 23154239679303230 280140905115394918 305752444792668470 97884428587046242) (.w4 172202223436237494 211883129862161322 137011864190913122 95775784388207806)))) (.seq (.seq (.seq (.w4 30892976129641126 8937653036193514 633449724968970 32862205713777590) (.w4 274516015235405558 34842258658108542 198515889196606150 128146055170951886)) (.seq (.w4 137017675381935682 352984124031998 274511363890152366 73966224121168811) (.w4 208505400222878310 128567292773213374 274514993030562814 326413970161340214))) (.seq (.seq (.w4 91409336001955894 76782331090902810 73255741825418238 93528438544861442) (.w4 137008952169402262 313080642581367462 61582166747416279 73256789742652986)) (.seq (.w4 133497812099866234 91976142803372642 305752443691172778 93669523905907238) (.seq (.w4 172202223436237494 44825953218400734 198512106462059378 37929760367253434) (.w4 37366625652899962 351863048307890 33144698593018734 94789174648575722)))))) (.seq (.seq (.seq (.seq (.w4 235809581016353378 330954234891281254 76775227007245946 230742197049590782) (.w4 187679176781536418 93663729857266382 91136197613133382 5705651663477382)) (.seq (.w4 30611380861469538 211129855312074 30892739872489474 3307436206653546) (.w4 93524371204675342 93245782372585018 90011723724951350 117871776234148590))) (.seq (.seq (.w4 95915521159143034 78610187313678470 137571902289937686 34701521143009090) (.w4 149851338176139426 326448475017513809 328696585323874914 105166860449555646)) (.seq (.w4 128144337255603362 92119576544775990 196541867534525654 140392686432356622) (.w4 11047963842386778 128144337176822418 117877746240791398 35961351119773306)))) (.seq (.seq (.seq (.w4 59610763824138918 45812717560071990 137434355740253730 311947654924968642) (.w4 35962609544794274 100667061643315878 49335917985072626 268178395000180534)) (.seq (.w4 274518502060789306 56366998425869767 318844690523423402 71500600350219) (.w4 198516693583856622 266067011327567062 330948385137823290 28922921893433078))) (.seq (.seq (.w4 318847250486986106 313219657788230934 238907669868225751 70585668535182) (.w4 28219096926454638 235813330607609614 44832434276731390 128567292944652170)) (.seq (.w4 53552227175537639 140393313383679554 212029210313434326 117877746240785978) (.seq (.w4 35960771268775494 33011223906420306 149822600592297798 331833844362845818) (.w4 97604276475204905 30334196521698014 214041847726842 298299199065359978))))))) (.seq (.seq (.seq (.seq (.seq (.w4 53552798331635266 324614012721104250 247206766552224542 45530147346518178) (.w4 33011224121246998 93242496690227334 137575076145996646 134902086249686142)) (.seq (.w4 128572073056079622 174269203491128318 44689703871119474 7813054538255018) (.w4 45810321149072986 61292810709305398 76915818399072322 114212017548623878))) (.seq (.seq (.w4 3449011309192214 93098593812153466 207101577240450830 128286131290702282) (.w4 137575076145996646 134761348761330814 95775784534084886 40366028971377662)) (.seq (.w4 80997317277196057 116183080938841122 35961677520243886 274509701774640042) (.w4 313074453541758142 108721520252854043 109285921828962418 20337367060292290)))) (.seq (.seq (.seq (.w4 199920443434142510 57774549358547010 162485431219458138 73537259695311502) (.w4 45811442062526262 271420683769545678 202029942375120898 7813741675094634)) (.seq (.w4 93664747842771190 31463502521506066 93522842025001026 328696602512394842) (.w4 246363896217274878 44125113294726334 117871561548047206 49330836987776582))) (.seq (.seq (.w4 146482099747102330 78322166817688345 272124654789267122 171634445972476062) (.w4 92957813309645554 4292671900295786 92112696866570342 206820102163071926)) (.seq (.w4 128426873106270818 328696585332532070 135463945098826478 49330836987907350) (.seq (.w4 102493097159630458 131104347105466370 217934902119960214 213943071479186) (.w4 3454212441702402 93524371205193822 134761348536929854 246363896210984214)))))) (.seq (.seq (.seq (.seq (.w4 44125113294726334 45536954862609254 45812296640569010 137434355797794338) (.w4 325426909571916482 137011095367911402 57496218375065239 217934811896677718)) (.seq (.w4 94795135912969982 146447318879241142 35968459258005642 330952581238823770) (.w4 313079092098174774 26254802318823491 325455572904904670 202029959554990098))) (.seq (.seq (.w4 7814880035545706 2323128747759198 93241440126042770 318842126430441222) (.w4 274512068191655522 330947431655083590 201505080222747566 213716024562879313)) (.seq (.w4 146440584400407470 128144337190854426 313078920488357686 52993134102611067) (.seq (.w4 48065848835378038 147282389585826006 494318582170102 45811441881778806) (.w4 276483226403275198 94787787313323554 23013382026368590 41729930389555794))))) (.seq (.seq (.seq (.w4 37930031128842262 228065102056063070 128144289931401510 261852128109337134) (.w4 170506321276243766 135463953688628986 3169383102745250 11057812250625254)) (.seq (.w4 128292320282223462 128426881832520982 277711523720405698 314345484827037358) (.w4 128144337277620382 76923068409909058 109253607731037562 268037070003180118))) (.seq (.seq (.w4 276482805268677902 76914542959336994 137012139068820066 274518570958786374) (.w4 268005494631761974 105767433082050490 326442861284365902 40324080005349466)) (.seq (.w4 137017675281664610 313071640466236606 328834531032466555 49330725376690418) (.seq (.w4 96202223082444079 155028036421618390 238340326034443002 24418755418726066) (.w4 93525315938093658 211924515752678 324613961113212458 177710270))))))))
def a7 : List (Nat × Nat) := [(255,67707889611159667240181790),(1049,175868157769935217408316373811413313670971948215271441),(58,2329671614797203485932005563548059604263943158139967479834),(179,5172571587842949004719550936350737),(1639,5172571584517185637286890422255646),(1905,631415314130376595078664912913),(1410,37818830520910286626923177556825491400375266566174),(234,77077064713173043344154654),(421,39097399112709206228784648024321851953474498174997),(933,40047739996672270068464464831374016540),(286,539804424352816161675400167441),(1355,734743711585119678116617038031428824258441657478425147988765581639687)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 40324316259357997 318844961050398266 313074466554711318 325457677520508207) (.w4 97321976875386858 313072413350629174 272119969146635427 137012139073800434)) (.seq (.w4 38215903103911990 98873675560714822 238340334624376402 190772455336779298) (.w4 211705419334326 73958256693941802 76914543026177522 98167411137252098))) (.seq (.seq (.w4 93521291680621578 137012139246423610 135041737111310150 95775784534084886) (.w4 37050375422149630 128431159495950338 141406874129474406 102530011259801701)) (.seq (.w4 94796291423275894 274518570780266042 53552789772608231 332180165628726114) (.w4 309975260848133742 92965368320824874 52854303668505634 54962497020560726)))) (.seq (.seq (.seq (.w4 276480193928300114 76914543064981026 137575089022372450 28922651310362374) (.w4 328699948474632742 212030945565940570 318842147848520618 274512394599466106)) (.seq (.w4 313074453541758142 101970832470868991 141371904515574702 128144337350763542) (.w4 274512068380397366 318842147846819398 36003166839178206 34273506343060425))) (.seq (.seq (.w4 79914441310606 35256018600133666 309975582970677894 23152276947408426) (.w4 98167342420264654 44825953079075850 95772868033190770 318844699146128954)) (.seq (.w4 90011723724951350 313215204043066646 11051055036342978 62981703416616418) (.seq (.w4 276482328527045302 113649041875870538 137434068033801430 134766245021945654) (.w4 16118366124969238 114182988977218406 128144964324498878 116004106666970934)))))) (.seq (.seq (.seq (.seq (.w4 128144337378548898 36003166858710838 172614651936445489 35961986749632718) (.w4 90995889457399402 137012139068823230 134902086249686142 49332413230944006)) (.seq (.w4 40323160877369482 324999143714004602 56930433639580366 46100862724277686) (.w4 15270994619991318 774071471119922 28220707558850562 3307449091426950))) (.seq (.seq (.w4 141236432752023294 328696602512398894 135041732666926270 16118366124969238) (.w4 32053970438792038 137011426187742069 103099519658661935 197111874191036786)) (.seq (.w4 17663162729301490 56930712837621274 45528583925859766 276479266187576598) (.seq (.w4 229897580020702754 3315991912848062 325033974783737858 11057855036065846) (.w4 317857964679957030 128426868779058554 328696602512002882 135041736961893566))))) (.seq (.seq (.seq (.w4 33006864727608598 313080273109846582 11051003762025158 62981703416616418) (.w4 276482045059203766 106048942626774462 16124142834486206 137439887746730594)) (.seq (.w4 134766245021945654 33006864727608598 71293477776106178 115619314977410094) (.w4 328696585323874914 278594394788439230 109285105774430262 137012139055713442))) (.seq (.seq (.w4 325740474128638658 128144337393486910 314593412877455158 325740458107144642) (.w4 274512652274831254 330945181044245198 73259378804100666 65656510137836578)) (.seq (.w4 172588947860424058 57776056925487218 69322316250679142 184718570034077143) (.seq (.w4 268741075201494042 353164451709090 3588808101265422 95631224272781418) (.w4 69458260602587790 176275274028619230 45529984170526546 276909510471648534))))))) (.seq (.seq (.seq (.seq (.seq (.w4 88743269509963314 110137137074079974 318843633943651054 170513498166726466) (.w4 117871776234147578 49332671048650310 32020125823993330 325745294251467966)) (.seq (.w4 325781655355990858 128146051071546061 69884540610350902 42156105969148610) (.w4 22875023739519074 107737955486728658 56370030752630378 56930296231829790))) (.seq (.seq (.w4 271976594301453750 69878338527108642 2332109367741490 137575089199843870) (.w4 128567292773206526 53552119832845146 317856594627199694 274512381913007018)) (.seq (.w4 329400100077281986 93529976248147394 76913808588473722 313074453722366862) (.w4 32018116059104143 32062663187309414 69878609255538365 106048908062820170)))) (.seq (.seq (.seq (.w4 317856594789731262 328696585323874914 317900356008092862 172195338819799797) (.w4 137011855568741194 268037709038453674 137011855568735390 313078920488363134)) (.seq (.w4 276481456826385295 57498095209487058 103240918519973342 137011855568735402) (.w4 49329467081822022 221698342657269370 93522953977006594 34555366818684538))) (.seq (.seq (.w4 28928750194074174 333592445565732078 44412090134497830 56930433898980374) (.w4 271420546360214814 52856842059061406 93521566427973770 137575076145991226)) (.seq (.w4 328699948194669758 318850480250094390 313074466554711318 308432727736485343) (.seq (.w4 268178395864047042 93526531429567422 117877746240785978 317863161591303750) (.w4 313080574039498362 206823108701619679 235809572395360986 128567292773207862)))))) (.seq (.seq (.seq (.seq (.w4 268220499626236786 95350827579671485 38493045330613526 37084351986730010) (.w4 130112862423811010 228071411334316482 269443006226832882 99150915631260182)) (.seq (.w4 271976602913153770 235809580982672838 135463945101315906 247208303961246998) (.w4 172202348195816266 274518377468988002 98165405389883330 330948114562876894))) (.seq (.seq (.w4 242988287195849410 313072675605907722 5560339848399115 20618164605616862) (.w4 97041476870406794 152917322054698602 64952470720153154 45811459109357138)) (.seq (.w4 44405162467466802 97328024180296450 61292810478886342 99011767329686906) (.seq (.w4 98591865787714278 317858523226113502 93242496690226090 137575076145996646) (.w4 134902086249686142 313074466554711318 278594645185168299 137432500365892906))))) (.seq (.seq (.seq (.w4 278627299832434486 45812034654504961 24565016145632802 213712348080704686) (.w4 113648994593344546 137575088989735522 10774584824505470 134765875580181338)) (.seq (.w4 330952581321002262 284967783821545270 79871116697082065 249748605258893346) (.w4 129417511596525550 213712347851071374 128144337425599694 267615119700070198))) (.seq (.seq (.w4 318848366938760382 128572073056079606 84979812780023714 25131148769042305) (.w4 128288695493264082 128567292773208814 25441224042414386 26250472935072421)) (.seq (.w4 182325418330489590 112950731618322990 266211060285246038 110274344095385854) (.seq (.w4 128286131290703506 328696602512001626 117871776234147578 318841486476119622) (.w4 96060226251760322 81564742693095994 266212129780205702 247958118))))))))
def a8 : List (Nat × Nat) := [(1004,316951037621280706602939326471),(286,557138911773379906318627635277),(227,8265123243549629456412),(2191,314474250848205607549892960263),(234,981898527884550174),(1979,42374031015686142322288113103840084045),(2024,8043712763519979216913),(603,67707889611159667240181777),(180,43526458263987374249992209),(1891,11321834375199678684980559901434378842050760920142587081703758231335789548640608510599250826847485939912796129034887281868807)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 2330842530913677 93242496690225810 10769203451596598 117871759225723802) (.w4 25404175446773318 38215559464592066 58901810794660422 93525475022408158)) (.seq (.w4 328702134389116478 137011855578302518 23011359103031379 94224042901183902) (.w4 33848643916732498 44127630103347202 104219256462186102 196546003549358678))) (.seq (.seq (.w4 213711879745250338 272687007878024070 82685196457809378 59041195344201914) (.w4 271976594300929310 94787757369532082 93522983816463058 170507665601007166)) (.seq (.w4 91272390935252730 248620291529973174 128567292773213030 128145664606412410) (.w4 84979812780023714 93523589630987469 59647541714292282 110130643217489645)))) (.seq (.seq (.seq (.w4 137011855568735458 333481023327673978 92114505295143974 149680793723273914) (.w4 137011855568734854 248613102052908470 274512068197688166 84936081657630278)) (.seq (.w4 236940527484442407 115764888596324498 81002046126364210 58760034038646602) (.w4 115624769585875842 267615119700068954 318848367158165810 330948127429955318))) (.seq (.seq (.w4 59040946254712378 137579177754429238 45530499532002786 137438534906879666) (.w4 93521068447305526 88881136683950786 9648457287142634 633630101012990)) (.seq (.w4 29485416491319302 112806412125799242 199925726400678486 213711879745250338) (.seq (.w4 116041420057806902 134760261945986622 117871780529639166 246369140331318854) (.w4 45812034706416830 54964004432584226 274516908542723838 313073396979797826)))))) (.seq (.seq (.seq (.seq (.w4 92119113812321315 80152707853127810 93241440110058942 134760261985177398) (.w4 128572073056079622 10776517724015138 271413644382118758 284925177754619718)) (.seq (.w4 70865991044670146 88597786044337282 9643393607731882 29628099599860002) (.w4 200762119695176258 3308364074388470 73179815542962 24565540239514498))) (.seq (.seq (.w4 263818943832067302 69884338657495942 72837665380574242 46093509622433306) (.w4 276487095941006606 284925637382315554 93520389808659290 318843625404304954)) (.seq (.w4 328696602512002882 135323207610471150 91272184906714390 313080642492767670) (.w4 235949210435231651 233280566779118934 91409318861671078 229904580808868742)))) (.seq (.seq (.seq (.w4 272122245381691278 93524134876874974 135323289208819262 98168321836125462) (.w4 267616515523676918 24280023621772478 313080101593088938 207237010599221135)) (.seq (.w4 54964004504275638 276488315711457022 318843633897379726 128572073056079682) (.w4 98730344127073010 33011108027244450 212206502341846206 206397589048989321))) (.seq (.seq (.w4 235809581016487670 24562615280406278 96441333781300454 276488186862443762) (.w4 99150529149731802 213711879745249006 318843634072357582 328695412798197014)) (.seq (.w4 61292183597812470 128145664563546854 212206502478161086 99018759547460213) (.seq (.w4 98589606424549262 93521068431187874 330954234891275834 254807239201293227) (.w4 113788520707196526 137012139055319998 313072005328210442 193304329722305611))))))) (.seq (.seq (.seq (.seq (.seq (.w4 137010180518781778 193347678827513194 4011024865628793 44684803344242218) (.w4 257769615645023466 170507661265146838 23155240396852986 56929884147221390)) (.seq (.w4 90425371804240174 47363742115760950 50596615331448894 328693866777871638) (.w4 276480185423564346 33004811527460214 43106309635120762 186548341845333870))) (.seq (.seq (.w4 257798739733447670 172622395960657557 5419318902850774 201612617680486406) (.w4 34697243448378598 45530499632012814 91412080505855666 182749164165603350)) (.seq (.w4 31456226703377822 32019413123531410 128426873106273062 328696602512008038) (.w4 135323211938604222 90427759830699786 61294098948621674 33004957575618170)))) (.seq (.seq (.seq (.w4 128992158495253186 162490890056436342 493287919125830 306459130080856102) (.w4 45534176262554546 272122245381693166 80574649773662162 93524134876874786)) (.seq (.w4 137439887746993726 117871776192466742 61292638660529734 254810675189844030) (.w4 328702503925121962 304460081823551034 257770801169762902 211632401745110))) (.seq (.seq (.w4 31455887542785646 100136069624824466 91410766283218446 50318606506205794) (.w4 50597049234956782 271420683799168270 74241041760985938 318844699146127970)) (.seq (.w4 135323293511782210 90427759830699786 61294098948621674 328702503700208714) (.seq (.w4 313080101551803962 50599677853602775 74106609160881474 57915110980913290) (.w4 178669477832369158 137434068033805386 170513567064198966 33004403501107722)))))) (.seq (.seq (.seq (.seq (.w4 178710980083129978 203158998994714993 306038816131845286 246220732018003522) (.w4 78603624818214158 45811596639407082 306881428614356514 117870552130069350)) (.seq (.w4 74102481782771270 328695872338462318 33004429309707602 128151582890729082) (.w4 24427456056107714 81707451503022058 45811789841369130 76916372641750562))) (.seq (.seq (.w4 105773587744228974 93242496690228382 137575076145996646 128567292955927678) (.w4 274509478251529578 326274048921242258 309983460048308374 137010790449089158)) (.seq (.w4 128567292955927678 48766516841745058 45812786287682406 274509478251536970) (.w4 260438124972843714 100979790011894770 91410757747671774 109706592359612878)))) (.seq (.seq (.seq (.w4 128144337402274114 51441186537146970 308849816268113490 199636133699454290) (.w4 117869134733574802 138564494791478854 271976602892967370 318842147848522226)) (.seq (.w4 33007139477850770 306882274815578918 313220834745193430 312793597014875567) (.w4 47788565780962734 15413488974890270 45816144931258374 172474769372152466))) (.seq (.seq (.w4 137575076145991226 48769463277528190 95217288236827986 306879156660143354) (.w4 272646434428359638 50318202690675246 47359709144355018 53560039696565526)) (.seq (.w4 318843625371928174 170513498166202178 274509933518850570 178675606731950754) (.seq (.w4 313071550099687482 180074112517312655 21322552032821982 73820053195523374) (.w4 183593065117581970 58483549766229946 183635542443493926 0))))))))
def a9 : List (Nat × Nat) := [(423,581899526353739912509261742157),(225,5152076225046452586643365017534495),(234,119860660142157),(1810,36225661804484436736228300474624196638),(1373,596758130965173397839309578379),(1269,8043712729987223756830),(2180,8043712763522395512862),(636,8265123243548488605726),(1059,8043712748679793844254),(1304,9583145570739282107145399384049152497091701876637501590171115974025313977184091623566649747501421167190141550608)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 73259113362035809 128144337277618822 328696585332525658 44833267420301834) (.w4 74103740365874022 89581754381697962 260437940366058178 93520703129062314)) (.seq (.w4 260479461025320506 175573223168084937 260437778125232066 93239374334462906) (.w4 76774561243538558 45812451246017010 105201768742460962 13161878140427670))) (.seq (.seq (.w4 23157409245758202 137432079540751186 45530254698415442 61294030344756914) (.w4 128146033792983570 117877376912393466 313220834609274490 105068783640810643)) (.seq (.w4 234405801040087118 211507984534054 101972631834138154 78603809295504266) (.w4 276480193928299934 128144337313537570 328696602512002882 48768299351346454)))) (.seq (.seq (.seq (.w4 318842147905275218 274513923783853774 149112376165730362 306423431633773250) (.w4 206400986599981714 93524134876880438 117877677521707878 33004403501108806)) (.seq (.w4 178675606675725946 149115550146563026 34103010210680378 34279124005623186) (.w4 70839234134414 309975595855578090 101965016982165034 45530499532002186))) (.seq (.seq (.w4 106474062766874290 306879963955923442 95777313328530398 128426873106270818) (.w4 330948385146217318 47925038347389438 313080101551801258 128150848560993239)) (.seq (.w4 33011318661260414 177823223197639187 69878609013841458 128145011570575006) (.seq (.w4 328696602512002882 61296628670465362 59647065100984850 66077833765002965) (.w4 50318791152699962 56930713051009226 76914435442148766 93521828441039434)))))) (.seq (.seq (.seq (.seq (.w4 137012139246422618 48768299390411902 74107653050926418 276867459567387562) (.w4 66078383537326310 59603960652303310 33007122289330786 59647065131127766)) (.seq (.w4 95350827480976593 36944907187063426 26670885808182730 205269597463576598) (.w4 269724141826277826 34552129321902778 272124195212431022 69454446713316074))) (.seq (.seq (.w4 45529984186910462 276487096203675986 308850550951445782 128146746737623950) (.w4 318847976206306878 137015936006688582 135463945060290370 47922603110894870)) (.seq (.w4 306879963983446954 313072361853755002 153477440753476294 46373477081227962) (.w4 106468921485885450 313923272288440686 94788934012307810 137439887714488018)))) (.seq (.seq (.seq (.w4 59606250026765590 308850052529850306 306882004092915510 38635680111370946) (.w4 88600238285987006 262828073434416354 205268502246916118 269724141860749762)) (.seq (.w4 128285027412157114 34554298327702062 106468986127058158 137579156356271926) (.w4 166396442372804162 20337265003271374 155869824245238710 91410783344069166))) (.seq (.seq (.w4 65521717048185930 159388454996478894 175996857110568502 50597525861631514) (.w4 276480193928299842 106329304982429218 59611751693223410 93525513758901966)) (.seq (.w4 137439887714225722 170513498166726454 90427759830699770 274509478251529578) (.seq (.w4 50283921541243590 114218159292090918 80579984086205106 128567292944648838) (.w4 274509933518850570 66086281784789050 128146935857745058 313071550324477750))))))) (.seq (.seq (.seq (.seq (.seq (.w4 307723577192782919 183454801533272762 45811441928708590 95779632821903026) (.w4 137575089199843938 47922603110894870 66086281784794746 128146935857745058)) (.seq (.w4 313071550324477750 275637263797361735 286475832695654950 40323736480318138) (.w4 74100304343403690 128144337259138210 117877677521314662 47922603075374662))) (.seq (.seq (.w4 178674408603059114 162454019042780350 317576378079317998 73396964630798002) (.w4 91127843917595918 115335348881393494 137439887714225722 48768299537731382)) (.seq (.w4 91276638562878802 254674584960966070 96060204558820034 94228316285902122) (.w4 265088527594225842 264240911727794002 318847976206306874 135463953688627710)))) (.seq (.seq (.seq (.w4 267615093743881494 32020040209339350 272124500239518370 137434338616741586) (.w4 33004403501112390 8937305143836962 206814750603280786 265123798099757702)) (.seq (.w4 103796799179392405 208793532315667002 24559660446322706 15551924354353830) (.w4 280701931989827874 272122245381691782 128144337277618822 137012139246423618))) (.seq (.seq (.w4 117871767644211710 47922603075374662 330949656577777274 33003918193400902) (.w4 202281972333224642 4011759460877522 91417161366572094 104221674342651082)) (.seq (.w4 66085577477653910 328702134421753402 134760261985182910 90427759830699782) (.seq (.w4 32020040067515754 271413644365596062 62985396963446598 54958996417220418) (.w4 137010799177172238 313219052333762254 147007179669086914 228496630365882938)))))) (.seq (.seq (.seq (.seq (.w4 76780432520708786 116179116633949054 318844690497211270 178674408467139862) (.w4 175993206362416318 33004403583682302 229903124734084634 274510341622925922)) (.seq (.w4 76817043011214406 172619771619775245 5278469737749010 34691793313661046) (.w4 187254018090146026 128147163288637522 137010790449352254 134760261985182846))) (.seq (.seq (.w4 128567292773863174 274509933518850570 33003918193400902 137579177754428830) (.w4 276480185354620738 44126655083256198 76817038721616006 65516468652149809)) (.seq (.w4 175994572178786134 276480185354618394 318844690523822470 128567292775305026) (.w4 178674408378139986 274516242837480638 266317529534898882 46657095233114294)))) (.seq (.seq (.seq (.w4 162483674495386902 310262203457407606 128147760488324434 261851827553111618) (.w4 135463953688627710 267615093743881494 32020040209339350 132369906435955078)) (.seq (.w4 93524135042031402 48773311586438966 14144592204334418 94793009892622346) (.w4 206858477956701818 208787231816754193 272124500239909562 128144337277618822))) (.seq (.seq (.w4 48769720993784678 267620711472104786 229902459279971286 87896571335254722) (.w4 116041604709550430 137011855568734006 254674584960966070 276480185510069134)) (.seq (.w4 140493181243428562 30188343730575870 326586613805810422 324895582097316738) (.seq (.w4 187254018142574826 66081930923937874 328696585324006970 135323207610471150) (.w4 48768299351346454 187294184429258066 0 0))))))))
def a10 : List (Nat × Nat) := [(1850,10952996418511650467967443105202201),(1269,119860659593246),(1809,119860660486221),(227,123159933739085),(1633,119860659986509),(948,129207247691853),(461,119860659994701),(1330,1819972489108504609245450224390500920607307656623186855997135764570143)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 32020040075517561 45811596714509226 62984220202704418 24562765751977230) (.w4 313080273261233974 186547770756597151 88596033586531130 132227098949912754)) (.seq (.w4 270572840076641014 174167269751717890 10491314697213722 50598668360943554) (.w4 47785748213727930 78603809295501334 271976594300929310 229898761257688754))) (.seq (.seq (.w4 254666355667044410 48767002317888950 117871763349767082 330952581285090030) (.w4 128286131290705478 137575076145996646 330988946980938878 165156110667814533)) (.seq (.w4 254946224383393794 93952003731560574 137010799227903794 274553209593203362) (.w4 324755102394159701 2330546124954338 318844690556453178 93530160889406590)))) (.seq (.seq (.seq (.w4 232823368810827574 495984996057674 62557927490783174 316455885646530386) (.w4 91972668281127370 133780017442393670 93530160889401054 274511634338088710)) (.seq (.w4 46094055130467058 137011855752758554 242183591828726910 16395945460826185) (.w4 100988217015733234 57218694696339910 153759986093331174 242142196921730890))) (.seq (.seq (.w4 133775177014254126 57070982202990386 45389229472941374 53129795613689270) (.w4 82827480338860930 172482676162102558 250583160401503422 137011855573454406)) (.seq (.w4 313074767034000510 19915503520619235 20058375745245658 251146458200867310) (.seq (.w4 93100616758266978 183175860593304354 280006254714226250 93527450588479578) (.w4 149401878480888678 45811622323357214 274511634329961746 46094055130467058)))))) (.seq (.seq (.seq (.seq (.w4 115761847925802266 250587008890507062 93949469889728070 242183587371099326) (.w4 100982581774588677 107594276140949322 316448343560093698 251146539756362394)) (.seq (.w4 296051037090941494 46093269353828502 113650785600472346 98590534278905914) (.w4 93670829524192826 2577061199810398 21322229850378726 100988216825940978))) (.seq (.seq (.w4 170223738341755334 299983960174825362 318847976349174830 93528636038909762) (.w4 45952196602956082 45389229472941374 291116888422548918 115766683948484070)) (.seq (.w4 98590534278905914 93670829524192826 15665647616855902 163330762255041582) (.w4 111534989968739314 112527286321743698 316456594217568786 56367092981238830)))) (.seq (.seq (.seq (.w4 91409095584325842 138422709333860170 296050087944069990 93528636039040838) (.w4 45811622323359894 274511634329961746 46094055130467058 115761847925802266)) (.seq (.w4 250587008890507062 93949469889728070 199326858739786942 14995403722785130) (.w4 15271299537765482 211121265640574 27092802119860226 21186886864929530))) (.seq (.seq (.w4 251146458247010150 96056022404760222 176276515282553902 2048083149001302) (.w4 93949469814627282 330952778894347990 46094055113820770 113646215755269402)) (.seq (.w4 115759047427826534 128151514171247822 129133050661544642 91834069537723310) (.seq (.w4 332075144061723270 231304868919183178 36099842227377242 29625256331510738) (.w4 135466062579041102 115763973782179590 296044173865717310 65094011176689458))))))) (.seq (.seq (.seq (.seq (.seq (.w4 274511634329962070 82827480190618354 128150367330174238 330948385324340006) (.w4 13590450349908674 82266102173600814 94085306754338662 34691793066067098)) (.seq (.w4 44131250927900942 242141775757771894 98594988023154150 296044173865717310) (.w4 93528636038909654 75508585536098454 45952196629170482 22732624255721554))) (.seq (.seq (.w4 328696314749193374 303894812587795302 289718167981457794 115759515575976606) (.w4 322931098710772782 113649041798141918 328702134521892410 280991430052613802)) (.seq (.w4 45532758720718014 45952196626941194 72240906754924626 75228424563659862) (.w4 104217864670742634 228072747070986538 114211836929186786 235809585291135746)))) (.seq (.seq (.seq (.w4 149395711076797018 75507876864396858 291116897012745814 330953238625978938) (.w4 304177739058974518 235809572613718398 330953238418760550 23155660372676406)) (.seq (.w4 75794939433359631 132085283233531366 23155660249342658 155307213700926182) (.w4 227791899256097770 128146042342802102 44131302342599806 213294519696597862))) (.seq (.seq (.w4 211911578027066 23856230665361738 271134106458194566 128145406833530682) (.w4 93245782372716094 330947071064346422 271175685978131106 38114405243361617)) (.seq (.w4 188940883512204761 109285921756742310 211920164553786 200770486104424450) (.seq (.w4 44129476979920650 316451053684465706 184016523286352470 235809581016485434) (.w4 93952304670247514 93530160889405662 78744306303700790 45952196629170482)))))) (.seq (.seq (.seq (.seq (.w4 291116879832352854 19465800320621282 20055906139045890 233563970235204078) (.w4 90851406943161474 149397038200067158 136169904473842814 128570655840474982)) (.seq (.w4 318841499363514926 75790373786682978 330948385137560454 52007322282861250) (.w4 166001592177591746 275073811285739930 331229915958413402 103795652205676650))) (.seq (.seq (.w4 66224635462359338 23581193963379026 235809585277632970 93946304600935002) (.w4 280986482287255774 330954234902809186 57071355851376158 60588891086718818)) (.seq (.w4 59744448976193622 45811622313526574 113793649097639186 289711665366895558) (.w4 254919051239427642 128573606483001526 64078522982933350 64291402020882138)))) (.seq (.seq (.seq (.w4 140254010507724682 93665649790095046 91410753277598798 49471716157497110) (.w4 137433703126993970 328696963437365870 57071300004095166 51440954343623094)) (.seq (.w4 242147732897727766 289711132797766818 75197278601416502 57492885518487386) (.w4 330101043901958770 34691793035134118 40190601257886094 271133698377843366))) (.seq (.seq (.w4 113789495685087878 93952003812433962 328696314760732894 75508585536098102) (.w4 291116897012746614 218048243276514 193171052572771290 104216829563443798)) (.seq (.w4 128144968616185070 330947070885831526 303894662264064674 128151531516789122) (.seq (.w4 330953238418758190 46939024635170614 229338882228554730 105767372963645038) (.w4 128144337176044278 26672015471223654 330947070949261314 8951))))))))
def a11 : List (Nat × Nat) := [(2351,14631428173),(1950,10060671918217647497028376132296721),(1720,554659706373825781110122586142),(1603,792320315380849830560279011345),(985,359221761283003764731881050742518532178423449490243612),(270,4685878361023108734983),(2353,197481339165348805655984954741036278801800072644375570247651147804),(1811,309512213604112259283788472337),(456,129968307114531869636542510),(2058,512563396628043372768782819358),(1685,23204104066817409514717641208079052399250644631604),(2237,12455149243906735162490628212090860601788717523878700344795166)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 40190601033750377 79978835282786 70441932788799174 88878625233372506) (.w4 167135412005833386 214978530226807594 93242505312408686 296044173769122662)) (.seq (.w4 93530160889401046 45389229505711926 45952196615670066 291116888422549530) (.w4 215021252259420898 8661057262125281 6410520009703542 22733019351810430))) (.seq (.seq (.w4 186865160173855590 40463086611666793 135323229149798086 330947070877830718) (.w4 186794075455947398 92394404004298814 128566476757469138 133915802624002650)) (.seq (.w4 137010799227903794 45952196615670434 313221010604367954 92122346591199938) (.w4 250442603290633414 50744899276573746 61855867814741534 45811622313002270)))) (.seq (.seq (.seq (.w4 113788520906687762 283237036481644142 93523971780053958 330948385288035042) (.w4 94084288756884679 302239496499167234 116180143147000974 57922120166614214)) (.seq (.w4 214979986042585734 46098917197416506 93241440312296730 128146042342810470) (.w4 95781960569005182 16115162036083427 11047984373801830 90143828110150530))) (.seq (.seq (.w4 65656510291320630 98595451885258438 280992426694479418 73118328681073250) (.w4 29765993823014646 128567292773733962 330945842485071422 145566327893984634)) (.seq (.w4 49337069171582062 128146746735789558 137010799181374590 353134550779934) (.seq (.w4 117871776295617354 330947070877699654 315471921629138987 330953238418755130) (.w4 3064963934129974 296049843201972637 137010799227903794 183314566595647455)))))) (.seq (.seq (.seq (.seq (.w4 318841508012562766 331262098051762850 93526582981106573 313074724305314014) (.w4 331232239509480231 22172453069324374 31878374706709682 200762931229819798)) (.seq (.w4 128567292773731902 137011855620770414 316599011171050686 16115604311670871) (.w4 105767218340502690 318844690523816022 117877746200678198 95776304264318534))) (.seq (.seq (.w4 23582322174171874 318850888177224658 42292291900344830 32300226428338386) (.w4 128288347434319882 93946197039582982 330948385137561750 255201046085704238)) (.seq (.w4 109286145114964662 3027344511410174 318845223081550630 73116048012943154) (.w4 15693129747470058 32300226415362062 128288347434319882 128571085213601542)))) (.seq (.seq (.seq (.w4 137011855620770414 145638147191415998 210897318897454209 92115587549700090) (.w4 21607651970188910 324338383236825502 128425764907319682 34695912026212382)) (.seq (.w4 493060125425666 22732624193848142 331229224377459558 149393829613866146) (.w4 7390052032125486 29625252056859826 128567292773733962 242141595539148350))) (.seq (.seq (.w4 128145926599412334 11056565750697782 293481522650090082 313073289522775650) (.w4 92115544597630903 141514712389853070 254385499202849526 116188694491760326)) (.seq (.w4 115344479962727802 31881484362124230 42291840766641370 200762931229819510) (.seq (.w4 117869877925318406 128286144314018302 149401878440385070 330948385324338746) (.w4 17386063273239234 112527260557582654 192177042600566994 189223690058401254))))))) (.seq (.seq (.seq (.seq (.seq (.w4 49055611195689858 209212708161128970 23581172502174674 128566502597001678) (.w4 296044173774101038 93528636039040726 242140216970645654 45952196607411798)) (.seq (.w4 59744448976193210 45811622313526574 22734368122930450 328696314749193374) (.w4 331129684469293926 322362749980320909 98596388112892378 137010790449089122))) (.seq (.seq (.w4 95781960528897150 74530230374304402 67485680959792019 306319423405891686) (.w4 50174673511980954 280006478304708386 95921469869328654 296050087944063578)) (.seq (.w4 93528636039040838 95211833905844374 57071789630358778 67062970208421850) (.w4 45811622312477966 49478957426476306 172477260463933254 242147732897989918)))) (.seq (.seq (.seq (.w4 328696585512881198 189196207709556282 23858167519714150 322362749883586366) (.w4 331088289581304330 128146746735788678 330947071064346422 46101257910289658)) (.seq (.w4 1030452046005530 11329370043777062 216673483174777094 128142365997203514) (.w4 91973316675964482 239753958624526798 228177266291712870 189221555457297962))) (.seq (.seq (.w4 250583340694837262 128564389473092254 44827757237964354 250449750316483022) (.w4 45952196607412790 137018044805226578 111253717104501651 75792203631365238)) (.seq (.w4 250023298515535334 28921891022509942 320392120000258954 93529718307752494) (.seq (.w4 128146042531023450 95219010615583870 57070733040223482 291116897012746082) (.w4 318841276023383234 228180431854443234 189221555457297962 23581176496193918)))))) (.seq (.seq (.seq (.seq (.w4 128426881598036638 16256547939624062 91979591760028518 291116897012745950) (.w4 90428017727185118 92677479704142738 199777236387171306 112238681704962782)) (.seq (.w4 36951736232870387 33848497847476578 93242505312404214 34833896403700386) (.w4 107282857733587406 241998645961754446 92395241463676930 91128483700873174))) (.seq (.seq (.w4 280986482287250010 70721650992155234 45530426509165854 44830188078171402) (.w4 228072747265363742 330947070977838662 250304460162793934 91973368170350242)) (.seq (.w4 313074724116434038 75795253093500891 103232955650868710 49052153759343486) (.seq (.w4 74102468868245102 71848645250491074 188062628196321958 319687363247279802) (.w4 93104808774934342 105772866174649714 250452138090365154 93242509573685710))))) (.seq (.seq (.seq (.w4 93528636190034542 137017975929376918 44827795675751614 55100275323771618) (.w4 45952196607412414 291116879832352062 320433635354289346 283419847434248053)) (.seq (.w4 52004084875858313 138422473211450066 7991033667323462 78181261820105097) (.w4 295620823084763546 93946467641659226 93105354231286171 175711284679083218))) (.seq (.seq (.w4 255653004215656922 86491581253880266 7953860905995290 128285147964966014) (.w4 133915798517255850 95781891861061426 55099789992461562 46093269115930814)) (.seq (.w4 45530868904428826 46515163738735882 291116888422548918 105202893949307438) (.seq (.w4 283380084687310394 330947058000923246 138276877179396802 75796442782438626) (.w4 283380084670268902 105210929870210906 93945118980121838 304946863600771294))))))))
def a12 : List (Nat × Nat) := [(2058,3320760742877774094343),(1997,596754806419119909765833662523),(1527,5172611204039826442830383310815262),(2353,34897589160304538706235532577908983269662415634442),(2249,8892344067255360905293),(2019,5128757846430309392401),(1005,306291020403244857070290202863313582383134),(1720,7637789784773438840862),(2352,67707483688211154920382494),(1539,37783101173927430123225105),(2271,359216280518286611774317730908005691102622045362700316),(2276,62568773975417952965877790),(2013,4612194974668471640081),(56,889390002881638143386698041716304028697345678167710995931730590427191311688531998),(614,7285886608953014381899039946819645174247177203688567416887042280151658988776178057246),(2166,68140963879370261119390066661748772683724339063886101572630864695905220144011612648751134)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 330948385324343769 242140216751098530 85218578641527654 331093825538557214) (.w4 220613659396514706 641777644277510 192600530606555138 96200556665308286)) (.seq (.w4 172200861925312106 93523984494042998 93946192754314810 95776042284687582) (.w4 45952196846748922 127588292631437394 21884793489266198 188658605288263430))) (.seq (.seq (.w4 128569324192072450 22730472536084026 184481393125688118 290555665204445917) (.w4 103098213947214730 331649126284198554 91410753398309338 49471424293439266)) (.seq (.w4 149401878439729710 330948385324338746 242139911761496738 45952196631267130) (.w4 22738882170789970 215999349276222310 185985404798304809 59464812222153454)))) (.seq (.seq (.seq (.w4 105062530345142826 203862407389974830 93945119112632122 330952778894479062) (.w4 16679241397504610 128144723997297342 41834814631907126 279020529812176898)) (.seq (.w4 95775780102934278 11334725877535987 149398472461978150 78744009904170110) (.w4 75796021661992222 40467785614035794 95922376116080246 96757905875602082))) (.seq (.seq (.w4 304917872630241274 44825583797735222 295871014820322018 60588929759381146) (.w4 353047403668162 33566537400124498 106187029914915102 184437193700089118)) (.seq (.w4 188664987799064338 16687513581847678 212449829389796150 93949469784213774) (.seq (.w4 93528636039040726 137017975929376918 34833896404231358 87469734182197986) (.w4 331093825538557214 304917498791404434 209496399425872347 330947070885826106)))))) (.seq (.seq (.seq (.seq (.w4 303645351002019735 104217864670742634 137017675249159738 75515762205729918) (.w4 246783914004227283 35255872729713334 128147872218021890 330947071064346422)) (.seq (.w4 185607293038167290 212448901895621585 149401878636863122 330948385324338746) (.w4 242140216751098530 45952196629177190 106864244462526546 309273459138961274))) (.seq (.seq (.w4 318843625404170990 313215461793669342 295623151032902231 309271135419041078) (.w4 71855513912282138 57914973341026302 318844690523823986 330948234821963586)) (.seq (.w4 45952196602955966 59744448976193622 45811622313526574 71883933748888850) (.w4 93804742326029257 243975589593027454 26391068658043466 132084978456925342)))) (.seq (.seq (.seq (.w4 137017975929376918 90433566558463166 309315369248688186 105623817889579753) (.w4 105066266874284830 93242496891158998 74108017909239606 217061830756337014)) (.seq (.w4 59464795038617558 156572416546245578 132654521052234394 180638067471093446) (.w4 37226266180258734 211507836945174 235808442759977282 328696314760727150))) (.seq (.seq (.w4 44827813074636598 78744611204432862 45952196631267374 291116879832352854) (.w4 302486991033008774 168816088357996650 149395697940633594 330948385324338746)) (.seq (.w4 45670713025430798 304914711405469778 313077932646015890 105209409456084987) (.seq (.w4 137011855693518842 45952196597062370 304917546323222610 280844386602951362) (.w4 295620677033988606 168396461654742102 137431924803704034 89722551907979078))))))) (.seq (.seq (.seq (.seq (.seq (.w4 51440954343622230 313072804189242646 209495888513238463 227503728426027950) (.w4 287740661919982042 280986473700991198 328696314760727138 95211833905844022)) (.seq (.w4 50745595026015482 331093825538557214 75198309565801362 280005636361621338) (.w4 93944028020803690 51694246855116898 283377928806926334 105767557797579638))) (.seq (.seq (.w4 46101631645327834 93945119164138778 133634443799633906 128146042342416178) (.w4 95781960569005182 318848169401977490 71988692298409155 96477186843543238)) (.seq (.w4 98591865576036842 318843634104995754 137017975929376918 492695093971454) (.w4 117871776295617358 330947070877699654 93102612870963906 246792314960284302)))) (.seq (.seq (.seq (.w4 109710024055265770 318843633924774974 328696314760732894 73118328637296438) (.w4 34411211403630314 135325221852217358 93946188459609366 313072031136818366)) (.seq (.w4 105203272156349395 128145788896871378 141134070911274806 141516245469697281) (.w4 213711737985899366 115759949378292626 224835007567826858 40472136287061146))) (.seq (.seq (.w4 95774714852743838 90002687104582906 29343768661788702 42292291735584774) (.w4 32300226428338386 128288347434319882 93946197039582982 330948385137561750)) (.seq (.w4 22210893248928302 103238466179633077 247208394228307718 44829449236449890) (.seq (.w4 328695872308061030 105765728193283574 137011855707144822 293479156117742786) (.w4 35398319611513394 328414264134408530 280992125794453102 73115871971314274)))))) (.seq (.seq (.seq (.seq (.w4 15696351098246890 135325221852217358 93946188459609366 330945842703699102) (.w4 242139525271192954 313080646884593210 206673884557383431 22172483280505574)) (.seq (.w4 128148872947111658 93952304500908902 226665371337335998 290696093466434530) (.w4 188801855334189654 273244511629151106 115619366501425874 137439887847001670))) (.seq (.seq (.w4 137579929599019630 93528636038909654 137017975929376918 87470876681249982) (.w4 46656884761756958 46233680185984298 116005553852063826 93522739095609542)) (.seq (.w4 137018044805221946 95632434457976914 70303540377225898 43849784385144942) (.seq (.w4 70383779643638 210761301781974806 16122107019204410 132089329158922282) (.w4 137579929599019630 93530160889401050 72833052573632910 98595494775031054))))) (.seq (.seq (.seq (.w4 328696585312338598 169281568571067962 170933326915633389 234126722689997302) (.w4 91128213062615106 23858919258263110 26670018187699046 22448198500393999)) (.seq (.w4 257342640176306066 128426873246783290 33848179932600878 302233758427055158) (.w4 318841508157918838 112485008033122926 257347566466826822 16400691349756306))) (.seq (.seq (.w4 90145279739232346 103655305774964038 3308363952497678 93670022050283522) (.w4 235669964484577746 169240177735436542 115337904409608870 328702134421621974)) (.seq (.w4 133639279744585386 137010799227903794 45952196626942350 45530800184952126) (.seq (.w4 324796493177881866 142362989635896053 22592277540965618 43424427048018790) (.w4 142363634051646198 23574218861383238 98700018132656998 170968717487711402))))))))
def a13 : List (Nat × Nat) := [(138,1337045367505270229817426739344),(367,19435464176817761219272653771863384529924075773829338586939422),(1956,27520358943051099450428683057529513818253439170554660291084318),(1720,932347385836314654),(623,5172526999633861471539283053994014),(1202,5152358504694886189161668132954159),(132,154908396409920970674433246143193996884157906819358732),(2307,5152286699032348586960970591084603),(1634,23204148658772920922129691147551579262031155666970),(1828,22931779353040909020289699547327897611),(1214,12706122971399672214224654221591794071349829706361316382580747)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 128144337312487817 6403965971271478 330947070970633170 170964787729203870) (.w4 207523823973504253 128564033001429290 318841499297061422 226693104791388542)) (.seq (.w4 172195330229865213 330279882067872354 242287233604063993 330240853582873218) (.w4 170964787517137766 93802165202393117 160092155133102882 73959562388244074))) (.seq (.seq (.w4 109848970571226978 242287233398936314 316455885547049550 133915802812223046) (.w4 128146042342416178 78752724478010494 291116897012745950 22591147954086926)) (.seq (.w4 330240587589681466 170970422720928482 207562165175652949 19495550212443265) (.w4 92121372800255946 26670550937043690 93242496884604930 133639279744590694)))) (.seq (.seq (.seq (.w4 93530160889401054 291116879832354614 633599121531586 26536663769619574) (.w4 91130369245649638 20758850409661058 63692742801466214 92113186643446774)) (.seq (.w4 101122262799031014 277326628930396370 115899462826004166 96054686836923686) (.w4 106049238722352418 91979295203989258 22596078505104122 287741989274978846))) (.seq (.seq (.w4 133775060881318110 149395698156637918 330948385324338746 82826260392642310) (.w4 47218829692962390 78884747392517818 45811622313526574 87759734897706258)) (.seq (.w4 170970418359903402 116322946498106737 74950514382146218 156714489671130762) (.seq (.w4 57492885413890226 104077629705492774 132085377777339634 328696314760732894) (.w4 78744306522722102 45530868890797342 23576340626736394 302341700873954150)))))) (.seq (.seq (.seq (.seq (.w4 95071091911366310 128568366669832162 287740661952613946 133775060881318110) (.w4 137010799227903794 45952196626942350 313080273116799058 95634054824235263)) (.seq (.w4 221872665670124766 116181964395710414 250589529803133182 128564415232023522) (.w4 132091863289499194 137579929599019630 93530160889401050 45952196629958454))) (.seq (.seq (.w4 291116879832352790 168781824424741434 78323764594286562 296050087935419170) (.w4 330952778894348102 46094153936472674 87759734897706266 313075759309726890)) (.seq (.w4 26247638232369331 20480162877342454 115902928844423170 275918596936245646) (.w4 96056039532465282 295624955018806802 221874271795090518 49471535755364302)))) (.seq (.seq (.seq (.w4 106049238772941478 78323219224140474 87759734934147834 132086327153986138) (.w4 137579929599019630 93528636039040730 137017975929376918 86062655834498238)) (.seq (.w4 46093269122746558 45389229484344602 291116888422548918 295200422033859266) (.w4 82828193348521166 170969748162282782 91412282328943413 26670555234638334))) (.seq (.seq (.w4 229475998784094802 111537360861465042 70167303838179454 115619366517409138) (.w4 93242501017441062 280985262698210150 50740045789865150 90425238618048818)) (.seq (.w4 193165498221044418 79025275609110 51305817558031546 72271601610328542) (.seq (.w4 283235962989125758 106330713761580402 132091863156723262 78744838837701230) (.w4 45952196602956082 74662622741858390 170934563790456102 296044161022892770))))))) (.seq (.seq (.seq (.seq (.seq (.w4 128151514171253950 292629989543708730 183142554385058266 57918001273573066) (.w4 106050071945617266 149958055190666426 137573740502778526 57071300011036822)) (.seq (.w4 242141526786640150 318841469330596990 296043194626806350 280986477992544798) (.w4 45952196677412030 313220834576638034 109707580422394023 128146059537484858))) (.seq (.seq (.w4 291122884460351286 43668383415208382 19355727551857766 255793286347824986) (.w4 26673913735352842 75701050085066 20196995814199390 51864537141808350)) (.seq (.w4 112668655316698570 243971367461653494 75648588552278454 57918413799098426) (.w4 115337912929951602 147564757855833030 128285001766865462 93946304600935002)))) (.seq (.seq (.seq (.w4 149396930678693874 57071579184957630 75085496632280350 46656515394045198) (.w4 87755040498451754 296044161022892770 128151514171253950 115343560886227111)) (.seq (.w4 170935409942795046 93528636139833790 328696585512755422 104044692753288762) (.w4 93241830991274350 242141526786646886 330953238418366258 149959704716447542))) (.seq (.seq (.w4 301115752933925231 87758708248744034 23862349883740326 87755040366985886) (.w4 296051337948499514 137010799227903794 45952196626946786 228074580028137554)) (.seq (.w4 251146793240693738 152632801946173898 301955766807368174 207519735365836642) (.seq (.w4 114073350050613722 87753292274142370 93946304600936006 93528636038914270) (.w4 137017975929376918 45389229642032318 45952196626942142 219166133018763346)))))) (.seq (.seq (.seq (.seq (.w4 103653162331471966 169244494408522178 128145406707829490 296050088122191426) (.w4 330952778894348102 46094153936472674 16257986937292058 1025512859435678)) (.seq (.w4 153340805828640802 232005751702487134 128142365997203514 23574025453899330) (.w4 232044857611854694 127861062623239373 44403762263037678 232008771338177282))) (.seq (.seq (.w4 13444577054757578 66224635545851750 16255899606784338 128144337273031222) (.w4 93245782372716094 330953238418760550 45952196611739446 163718049189929042)) (.seq (.w4 37088303206040554 73283171451842 23862011598277278 70301908196990278) (.seq (.w4 255094731476902610 98589958546851198 93242496763759830 93946304610116454) (.w4 133775181287989234 137010799227903794 45952196633364878 291116879832352790))))) (.seq (.seq (.seq (.w4 36775703934470802 129693579102061610 155172854135071662 16678275074559950) (.w4 250583293439836802 320287262874212234 116323603684729117 96054712420469154)) (.seq (.w4 328696963289654118 137011189851038910 161220188544536122 19495438525465174) (.w4 86774434790968454 104078463065194562 280000022717728362 16678902127069182))) (.seq (.seq (.w4 106330194064507702 318847976206049478 280986482287255774 45532758720718014) (.w4 46094196811695370 45670713031066906 333726418428829778 44411080776548666)) (.seq (.w4 99012381540942298 296051037090679758 137017975929376918 291116897012753598) (.seq (.w4 169239477839792786 190033335424190910 34552129293452070 204712244085853974) (.w4 263674435449331450 178885970 0 0))))))))
def a14 : List (Nat × Nat) := [(1610,1940360857847310309319075065454411644089278475),(2346,62567224385858219754635280),(1474,18300255614539254063279),(1721,190661506577107106954876231697),(1214,42373889016530553193734622968411848776),(1838,116972908185707888833077360),(623,7637789791920264421406),(1648,356560886309657958015626780678),(1202,4198919345176931305218818984861743),(1870,37222582697334044167352058019360129054),(2275,3164372844974713125442385470529553),(616,42373341181000593174854310377946464286),(591,623984348573834105246714388510),(1364,19091027666245643359053012961753457229222760353413640029107704920023841984627783059506772863783259887420756336644)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 57493409378800977 71182950404798 110268704783538558 128573846858435502) (.w4 128426873106270818 132086314269088302 86062655917197934 45530800171320606)) (.seq (.w4 332818530014135562 277328772275049305 45115120417179594 250591733346667178) (.w4 128564204763676986 287741989274979898 133775060881318110 137010799227903794))) (.seq (.seq (.w4 97856375176104478 167553084547727942 196261217102924462 91130429374801166) (.w4 318842135018279710 22026703288570515 90994261838860510 20055622796902922)) (.seq (.w4 97604435409438478 91833352211210458 162349379479608050 37933857766179286) (.w4 70731686413046 99151070268692862 22596078758335262 318844699146390046)))) (.seq (.seq (.seq (.w4 133639279744585538 149395698156637918 46658658846576186 78745251166225706) (.w4 47218829692962390 51440937163228858 75655284173374742 282997463451772094)) (.seq (.w4 46096559048040345 313220834760656154 20904630276097755 26391416625366498) (.w4 61716225535050470 44409684815315702 93242496700193806 133915802812222062))) (.seq (.seq (.w4 78746805972574002 75655284173636894 313080273110377662 245938763277308571) (.w4 255790915539113982 167698546513216082 49470981701837010 235809576701201646)) (.seq (.w4 133914587188759130 45530624088016414 46515163745289482 75647793750541750) (.seq (.w4 70307199740740058 167554750985472682 149395492046446442 46094154114993722) (.w4 296050088087192858 330952778894348102 263252012569397858 313077932419388106)))))) (.seq (.seq (.seq (.seq (.w4 35255872591136271 229622779291435990 263674615837951502 16682505594149026) (.w4 93946304600933174 133775181287989234 128146042342416178 86071073872487550)) (.seq (.w4 45530800171320606 282955626154886410 263252119893517554 313077932419388106) (.w4 26677560237265563 167688719779826398 44409685045092562 96482671516911078))) (.seq (.seq (.w4 282957833657322242 137439887714231538 137579929599019630 149395698156637918) (.w4 330948385324338746 51440954343622230 263258356151026966 242141526785067426)) (.seq (.w4 57781897223833918 37514364131150658 321374061102301434 128147446734586626) (.w4 2322505728328502 20621965694147538 921422084154214 277325503666656090)))) (.seq (.seq (.seq (.w4 216386819703508206 6405696930775626 2329880405018330 128566476801376570) (.w4 296050087944069990 133915802660966214 46515163770199858 291116897012746430)) (.seq (.w4 128144509260204134 56336784591753014 216387068823143910 112943344104311810) (.w4 23855719607503934 86767202354137686 133639975599414586 149395698156637918))) (.seq (.seq (.w4 330948385324338746 57070436697447138 87758708172195102 32863348324340427) (.w4 129693540446961678 158264040881849090 155207995547388562 189616031899917081)) (.seq (.w4 10914978634203726 244112607666441014 6406959608565506 70164069671174206) (.seq (.w4 228070131667375930 91972444730891214 296044173865717318 330952778894479066) (.w4 46093415127648866 22591045064262938 242142377323596674 137011855642268362))))))) (.seq (.seq (.seq (.seq (.seq (.w4 313220834786485374 16543249986001691 96056417461410486 91410757583445526) (.w4 280002711459531174 244112521750055182 318847976176033366 149401878481014594)) (.seq (.w4 46094196819174590 46657022231381274 46233680185984298 115618606282121298) (.w4 172475289001070138 273282182839739518 40744368441336569 142646062533379030))) (.seq (.seq (.w4 16256264419745270 149400040226622006 95213092329164346 229613214433739746) (.w4 44412777279193766 60271898052993894 112523953514808630 10909983677551254)) (.seq (.w4 133640430891108902 95211765139836638 137011855578169986 229613214424048766) (.w4 44412777279193766 141978495594210150 46939386211797813 92684288349767322)))) (.seq (.seq (.seq (.w4 133915798517261158 60590343050960690 65522185011528974 128145664604310514) (.w4 28364905958449858 7674322752969682 36522488746024794 115482288337260322)) (.seq (.w4 90147848176207770 309131325648865894 10910237142488386 107602462227761702) (.w4 109706871612441046 18789268618413026 23862011515437394 22596705667843310))) (.seq (.seq (.w4 115617343772625794 128425812249744166 93952003812432430 137017975929376918) (.w4 57070600089314494 60589092950050078 291116879832352790 313216445117172158)) (.seq (.w4 132935578511188674 78746818910163454 45670713031067222 74099784469123762) (.seq (.w4 313071945196176802 108017454959595691 116324059017842378 150099462728255902) (.w4 49055658367455922 235808516020046798 296045501087943258 137017975929376918)))))) (.seq (.seq (.seq (.seq (.w4 57071299990725822 45811622313002270 313072804417832210 133213622695528863) (.w4 148268441042224750 86624991515577298 281692514743291666 23581172406229970)) (.seq (.w4 235809585277632974 93946472104659546 149395698156642526 330948385324338746) (.w4 57071300011039458 45952196626024158 74100965619867730 313220834647154262))) (.seq (.seq (.w4 110129281777567759 128144337428220878 281725448774164702 106330730874209725) (.w4 296050088113015386 93528636038778694 137017975929376918 108124220143772862)) (.seq (.w4 235809572469412142 35011313121036890 250584427348301845 128572313590501306) (.w4 149395711076798018 330948385324338746 212087662221335 135182332747784990)))) (.seq (.seq (.seq (.w4 95077444103510038 133216856889952850 46938815010508894 168395336214841878) (.w4 150106120109625782 128426873032607342 93946304600939054 133775181287989234)) (.seq (.w4 128146042342416178 86062522592601214 46093269114226878 45389229486441754) (.w4 74099698559027274 291124091120715878 106160840471815358 280280995227566682))) (.seq (.seq (.w4 92680504702212886 333764943051686198 328696314760728234 45389229486442686) (.w4 75648661375486610 93528636133283898 45952196608724790 71182701502546)) (.seq (.w4 44412777279199614 105595476746773350 187113731340180266 187817234089579702) (.seq (.w4 26676928801606570 65513990171722214 218214830970963318 128151071761173422) (.w4 280985262689028698 50740045789865150 314233476151575838 0))))))))
def a15 : List (Nat × Nat) := [(438,39216972472071111159253283651223388298),(1202,62568774002446697555779614),(1102,1739632368834666562436095062188659317319876620),(1941,67707483688211151699009566),(1066,958242969961374421736093900945),(515,62568773975391563478851614),(2001,5172571584516115721633612710658078),(615,64306556652124422390799467222152093726),(2232,14909076400989886816269795765855565456735821547305158785499958688369328144)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 90425221437661921 291124091120715834 235350909819888326 281688726582271858) (.w4 93525225964767246 330948385315163706 217620507223071458 251152312413266454)) (.seq (.w4 128564440822514746 235809581016485434 307063745483179246 285352969340782297) (.w4 133780017442392606 93530160889401054 35259191758655286 95634600405435350))) (.seq (.seq (.w4 103235958033549782 26670886032974918 287741825983119362 93528636038909766) (.w4 72833052573632910 44411561758229774 109292389971854134 295200367282692630)) (.seq (.w4 93952304479150302 229652307319137470 321374069726715933 321418969321243394) (.w4 245376599093218393 11055604507150930 296051037090679326 330952778894479066)))) (.seq (.seq (.seq (.w4 128145664389614178 57492983282377410 245385781810241562 112238741916296110) (.w4 49476234482746030 28922063096581154 137579676015463142 280986482287382230)) (.seq (.w4 45389229555649122 45952196602956174 114209826961039442 296048696352907462) (.w4 169246860749251774 87759554357301046 21181496838887807 46939429242476542))) (.seq (.seq (.w4 283661546795239894 49055658367455402 44409685112981562 114076743076351150) (.w4 87754988793564094 78744065766262858 45529992721925662 45952175118026014)) (.seq (.w4 318847976173805650 128146042531024554 242148948458546302 281126651723489986) (.seq (.w4 328696585323877158 84234069151489847 106049238743320678 280989437300508942) (.w4 328696314760727138 87757213788999478 116047720780437919 110239199518199354)))))) (.seq (.seq (.seq (.seq (.w4 137011855589843750 65941163423470471 194430981461969466 211038687959518226) (.w4 282391078243734662 88736492055235214 318844699128957870 93528636038914270)) (.seq (.w4 33988509323431690 19634213240635406 31877940908328002 200762931229819798) (.w4 128567292773731902 235809843009360022 206396893272679550 313220834797750894))) (.seq (.seq (.w4 112667886462600327 122374967780902858 122797197473287570 121812047939178222) (.w4 121530585846975914 121249123754905018 120967657367866818 120686195275795914)) (.seq (.w4 120404733183725018 250164710331977186 119841808999583218 119560342612545018) (.w4 119419613719236022 126597315822944898 126738882216791358 48065518145703226)))) (.seq (.seq (.seq (.w4 230323713777404418 118997427127261938 271274319863939538 127307226663159286) (.w4 61019362841529286 118575253134972858 118011989721156902 132085927539838698)) (.seq (.w4 134758376460455638 135463683108179414 19633916871380806 31880870103285766) (.w4 235806565830296470 289718150794907798 492695290187286 128286350433911630))) (.seq (.seq (.w4 170507390704880238 93528636038914918 281133232675819318 175852219988648642) (.w4 289716699191515102 330947071055176874 128566373634480866 103655305802063671)) (.seq (.w4 109706377756477126 172477320386910866 328702134421621346 242143030174228702) (.seq (.w4 313074466380778774 111823461533522579 141521120236079094 49334960093596558) (.w4 106330194064508406 137012504297409122 211705448569570 117871776295617350))))))) (.seq (.seq (.seq (.seq (.seq (.w4 308152034465353286 206401557866158962 128144161367853678 101932539658182454) (.w4 75225826146064266 87897315356379230 132091863148340338 137579929599019630)) (.seq (.w4 149395698156637914 242143030172126778 87752055344794902 282357157932763238) (.w4 149402574178943978 206395708129873466 135463962461276782 175254434457259286))) (.seq (.seq (.w4 219201427791742926 137017675281667978 29765993823014646 128567292773733962) (.w4 313080642549517886 84232462772669186 308152034450016358 318844690698541938)) (.seq (.w4 87756122865209142 109678268380023406 303087374658511622 128146746737626318) (.w4 93528636001821822 87752055450570550 161751809040000190 106049238784477634)))) (.seq (.seq (.seq (.w4 95076585343623978 315463799568138654 280991430262065718 328696314760727138) (.w4 134762443895279414 29765993834155774 128567292773733962 48775639418211902)) (.seq (.w4 281132382270851518 328412567705911683 175852219734892958 303078595852441566) (.w4 93528636211269178 330946435328577334 303116043719214442 328414277019311209))) (.seq (.seq (.w4 318844690597348854 137010799181374590 15696342575024158 135325221852217358) (.w4 93946188459609366 308117357899097278 308189645493830094 106330533314372725)) (.seq (.w4 285487071120753027 93528636012299886 137017975929376918 206400930742339642) (.seq (.w4 163573223112247918 105626115909159594 58483974859852574 53695421592569610) (.w4 65518676237818694 75647475937125494 255933384161427842 281124621240574374)))))) (.seq (.seq (.seq (.seq (.w4 328696602681347642 280986482287386846 73120514819426914 330947070839953130) (.w4 47928318780744386 92113177987844838 109283404920200318 235813532561771694)) (.seq (.w4 93528636001821542 117871776234145822 128145664404033094 49338589334152318) (.w4 246370548162077378 114209633893288822 98166968896001930 296044173943048802))) (.seq (.seq (.w4 328695872359697686 330945842623089834 105772093132572026 281127314259773886) (.w4 16256340698440386 328419641520098478 113788829942220398 114069372887964834)) (.seq (.w4 73121704503610302 128571085185551638 93528636001821542 137017975929376918) (.seq (.w4 42011395703809214 26815351287383002 20904080447572594 91413235693454386) (.w4 96057740422089826 86908923143194470 80718702835735514 95922448900884466))))) (.seq (.seq (.seq (.w4 296051037090680386 75507782155440278 46094196816152150 172475435075568922) (.w4 137011473537768162 262098239577067066 183169873411506522 2887908103096826)) (.seq (.w4 19637838252539982 204290117286955662 73680634381405758 242144112247899734) (.w4 1337068611247074 136172743426113630 128571342998146838 330947070793685550))) (.seq (.seq (.w4 98587102474470070 318850810892717626 128141902190121483 137016979674569262) (.w4 330947070793685970 258467830400519750 91831651489881370 65938796798480702)) (.seq (.w4 318843629708577058 93528636038909654 45952196626941878 328696585311952978) (.seq (.w4 95078273049759290 20200812817523394 111540556519115902 167127779714339134) (.w4 17808512812388874 2920902032949458 0 0))))))))
def a16 : List (Nat × Nat) := [(2181,4685981950963309994001),(2283,97020983006019457022033961),(1527,623989789514763096481432444974),(1249,628941549671904618680540569646),(2189,5128703818078188167215),(1720,113811936354334),(2293,42374254129619120088943145211308408862),(2161,62566597201060564478328879),(20,126243571896092068583026633362269798932968118297978222000056104657947500391264447353322550882272037263694702254432794163750317977290051139343645596558460605894221725707)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 211116970410065 316308516574399134 304210199552923310 136167666900600766) (.w4 225678994293197698 38078168814917434 322784962194637494 235809581016485078)) (.seq (.w4 92819227837794926 45952196626941878 53835609107275858 16124542257795878) (.w4 128144492006024038 313074466605174582 313499217276609495 24420756887503862))) (.seq (.seq (.w4 238764681758968490 69885459503980346 16122107086441122 128568959202429682) (.w4 328702134421753402 280986482287381102 92820554808108222 87470653342948066)) (.seq (.w4 45530800171320606 313214087367034122 66221473591435970 57500264244255758) (.w4 168116021587019638 318843625562640290 280986482287251266 63271532031185046)))) (.seq (.seq (.seq (.w4 60588929760429654 45811622312477966 250867427170518290 137016979464062962) (.w4 46093415124633526 242141445294195994 56472947939943614 156291354040403846)) (.seq (.w4 138983778185712242 71572668669824874 184017502591190522 137433011474073970) (.w4 128146042531024710 92826473313543294 57071355842730722 45952196631267038))) (.seq (.seq (.w4 291116914193140034 274900592188131894 69737180230387994 225676816839936562) (.w4 263957070086742886 93524259618365426 45952196629958454 73961473817256018)) (.seq (.w4 202873091636529806 128288454781108662 313074462312303214 283099725334160070) (.seq (.w4 57494358740241298 140812987485588006 318843281774158110 57079082563342146) (.w4 53833483055465910 296050088061897970 46094153895972678 92822556446885146)))))) (.seq (.seq (.seq (.seq (.w4 250583160490892002 128144509071726250 202873091614773046 82024325802035822) (.w4 211327582672529 26670203077591478 250583100166046086 128426873199335518)) (.seq (.w4 128571360067396454 225822781307126179 147001013111424850 57494358752430994) (.w4 140812987485588006 318841228779790622 149401418878881602 57070982202336382))) (.seq (.seq (.w4 53833483055465910 296050088061897970 86063828263183550 242147732897989918) (.w4 137011855573982178 141195107748613702 915435782476282 108159622466442074)) (.seq (.w4 150663035431231126 318847976176157942 296050087939084098 280986477992283974) (.w4 45531135223080126 46515163760755978 128145028711910146 112911970715373366)))) (.seq (.seq (.seq (.w4 92962662315270846 128142288598537646 195311282292984410 51160866887764801) (.w4 93106951861375658 108160313906238894 15414815927896542 328835652027482870)) (.seq (.w4 204282966166274054 128288450674890618 137439887847001666 280986477992282734) (.w4 73678195026497686 45811622323358002 116181053692773650 128566721650955098))) (.seq (.seq (.w4 287745850272976114 93524259650871518 45952196629958454 291125345325882082) (.w4 310681099070972610 128144509037119082 15693378873893567 112942205933788442)) (.seq (.w4 203862407554995286 318847976299108154 91981979675462254 251156147811190266) (.seq (.w4 128567876882598658 2331709992243707 135324646320440190 101404540908670502) (.w4 51159831802742630 140812987671579154 21185933444063518 65938225667050734))))))) (.seq (.seq (.seq (.seq (.seq (.w4 328835652027485894 130252766752214658 137439887746861338 280986477992282734) (.w4 69456783340408982 61855867818543150 91973342399759798 174306924892456442)) (.seq (.w4 116604932647361506 296050088061898298 137010799047812286 242140251065092494) (.w4 313079427286897286 132793622165752091 195273611007298450 128148365977262350))) (.seq (.seq (.w4 53834208913592118 21184915684009150 310648781804741478 112943395720200514) (.w4 195276106236233286 1337107095945654 204290014207606790 128288450674890618)) (.seq (.w4 93952003945205314 53833831211274390 99157225223690978 195312373045333562) (.w4 75790232052638333 132084299790357478 57071454868410518 45530868890797342)))) (.seq (.seq (.seq (.w4 330951593408922890 137017494893038338 15693378873893567 112942205933788442) (.w4 203862239886647998 235812621747558202 91974781258638182 287745850262226426)) (.seq (.w4 93524259650871518 291116897012746638 128144509185891042 313074517958397750) (.w4 11334837547860387 70469807442470 312933913620324038 130252994319289482))) (.seq (.seq (.w4 88879024687224238 138983370101426002 251148305137731866 128566721525255410) (.w4 318844699146128954 82832586923904726 287747645695788630 137010799047811294)) (.seq (.w4 291116897012746638 330951593408926342 50885622621905602 69737180025129954) (.seq (.w4 230320020087708054 328696314760728386 46093269096927030 45670713031066906) (.w4 33857465790563834 102780585245738074 92818540560586086 255652715457127106)))))) (.seq (.seq (.seq (.seq (.w4 920667145571186 155311817957773642 1621283595688342 128151518425583290) (.w4 73678194771693122 128571360207242746 26676641034469434 82263074154160998)) (.seq (.w4 133633146520668638 291116897012746546 93530160889401050 313220834558414646) (.w4 26389531197735251 149535894488025994 7393938682482538 353855995838514))) (.seq (.seq (.w4 95069184925436202 316313623348576262 304210968352069294 128426873106269414) (.w4 280986477992282714 75508495161166434 291116897012746546 136169904678176250)) (.seq (.w4 210758531433959190 93943435485453266 39196204472149182 128571360192692226) (.w4 11937056589808310 149578332986479129 149534670164530905 318841525131480638)))) (.seq (.seq (.seq (.w4 35716061158251474 74805065300386429 116321546574433278 35679884654481594) (.w4 128145406834049362 133634276148192102 83812007108218586 46657022200186126)) (.seq (.w4 296050088061895978 86065155367046982 242147732897989918 93944775331091078) (.w4 313080393422808254 237355026274091347 33848562174466698 316310522293193358))) (.seq (.seq (.w4 284362807775273678 99016096626188742 133634155829985618 263955687260360410) (.w4 137579929599026134 46094153936472674 166851682207597850 135745432961357626)) (.seq (.w4 235809585425356646 24428053932737594 11937056589809946 57493559781954785) (.seq (.w4 313495922938939498 44130486436043022 24418317262457590 93952003812428058) (.w4 75515693518098582 82023552700325198 0 0))))))))
def a17 : List (Nat × Nat) := [(2293,554659704824299271769345613854),(472,347125402995628322641249240808476473950238),(1185,631411987259992848813091315742),(1238,4315539960189203448170478916570548347190247438),(1062,316951038027100076174133936186),(253,2596462903517413469650905043689486),(582,123947745716466249089752805469884249181213447112585289667940795821122392547358)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 93524259618359577 45952196629958454 242140491695726674 250268941851632830) (.w4 295902882160516926 147002563682835470 92113178211058118 132091863120021786)) (.seq (.w4 93528636039040726 137017975929376918 78744555548124350 47218829692962390) (.w4 45389229486442170 291116914193139362 82024325794433590 106192329844923017))) (.seq (.seq (.w4 82544549195353002 135748263306791202 39196719925890818 70375382909890) (.w4 313498989689902906 24419116229269782 16122106826924486 96760268191238198)) (.seq (.w4 263958251170499526 128286131323347926 93952003945205314 133634443799633906) (.w4 93530160889401050 82826638495125302 313079427029075230 80995934289437655)))) (.seq (.seq (.seq (.w4 109706729812723530 313074724157721806 166290115063744295 57499851926211610) (.w4 225675691526391914 93946304390830410 137017975929376918 46093269118944798)) (.seq (.w4 45389229486441754 44131302440502778 168080821337531238 147005407096145506) (.w4 137010799227903794 46093269122746118 167170506219914522 100276166994887389))) (.seq (.seq (.w4 91410753234735806 318843625404172898 100277077797671559 183175310805895686) (.w4 71182795874110 93946304494114438 57071454868410518 45530868890797342)) (.seq (.w4 330951593408922890 82018952609073870 27378245406753977 93521815661646526) (.seq (.w4 318844690539283686 23151387911688839 100280612315800190 183175310805895686) (.w4 34693008658210622 167127779713681690 166284183635168282 110270792198849766)))))) (.seq (.seq (.seq (.seq (.w4 318846395607619338 128146042516999850 57071579189683326 263954544579774550) (.w4 93524259618365426 45952196629958454 330951593408929874 42151042199823042)) (.seq (.w4 4011256943804666 69594715928595558 107735253887418434 103801609333312314) (.w4 57493027095382546 167979295666407974 98730700369626494 133634439525895394))) (.seq (.seq (.w4 149401418916105946 51441293645382926 64395456176260374 128151514104275926) (.w4 93524259618365426 45952196629958454 330951593408929874 250310652142265026)) (.seq (.w4 16401017766610914 207522501174430266 133915798538485982 137010799227903794) (.w4 45530426510346546 46515163738735882 46093514159359782 328699793816225050)))) (.seq (.seq (.seq (.w4 207520636001553978 322783394497760198 330952779075882554 65098477983173218) (.w4 291116897012746546 235243358359167959 12317229703302354 13721920254706086)) (.seq (.w4 206536591381832134 250589529863294906 128426881612322250 205269146577607214) (.w4 229472476942369526 115757329657301614 318844690742841142 295589900413374014))) (.seq (.seq (.w4 107600447990859146 95072659660145094 316731734303378306 53833586245699646) (.w4 318846043458837598 280986482287251266 328696314760727138 63268890815172406)) (.seq (.w4 46093269122745762 45389229472941338 51440971524015778 313073349650089238) (.seq (.w4 241999436249209951 108157466334536034 128144663679274122 304213733053801318) (.w4 135888429603556590 235809585425356646 116505555689216338 205269524460405157))))))) (.seq (.seq (.seq (.seq (.seq (.w4 116602097981656062 128570655840472302 93946454747319866 174693962665895102) (.w4 38210230267484562 107878555723432518 289007986437983234 71011084538546710)) (.seq (.w4 283235962831440470 137439887746860538 328696314760727150 51441293650365006) (.w4 55106584376313110 137579929599024462 95073789279275406 46094055319605102))) (.seq (.seq (.w4 93530160889398554 292666319396212534 313079427286899806 100136155607633135) (.w4 227790623770348458 106471150515192502 88879278080854866 184016282784303786)) (.seq (.w4 133633112381001274 45530426728058590 46515163738735882 263954841129912886) (.w4 296050088116690014 137010799047812286 291116897012746638 51689398049250018)))) (.seq (.seq (.seq (.w4 283238775964371626 255516965428726726 296050088113015386 93528636038778694) (.w4 137017975929376918 46094154034390206 313080393625044250 201748523184856159)) (.seq (.w4 19633483068669962 26393611280127142 289005057290996702 26672522251274774) (.w4 147425360239206610 57914183082770434 88881983861366642 168817518662060714))) (.seq (.seq (.w4 292666972244347822 128287836498895658 137439887714225730 50740423921568366) (.w4 45811622323358002 322783111262438674 65098885937438030 296050087935419518)) (.seq (.w4 137010799047812286 291116897012746638 283205272223161058 205128125638051818) (.seq (.w4 93529911757571878 330954234891275834 45952196610431714 132649606749855826) (.w4 36806381607784638 240028918397207510 35537377690189826 143342487238024674)))))) (.seq (.seq (.seq (.seq (.w4 261423048109919450 287740662052754214 280986477995958494 328696314760727138) (.w4 242141681554493238 46094025028471182 91974854456706330 313080393650864590)) (.seq (.w4 270992101907534631 75229257880373410 250868810108048394 95915194688538466) (.w4 296044173774229314 137017975929376918 57071355842726478 45952196631267038))) (.seq (.seq (.w4 291116914193140034 322791159806495286 330951593408926502 181906045087813487) (.w4 185849310285728906 75796403965726558 266067402244161858 251154695928486850)) (.seq (.w4 128566721525646134 128146042342804058 95210652532941950 263963010214855118) (.w4 137579929599021862 46094153936472674 242140491811456282 303685869782901950)))) (.seq (.seq (.seq (.w4 250592381750154989 24419038744349438 138987536184189462 235809581016354374) (.w4 318841276023376494 287743058670724054 93524259650871518 45952196629958454)) (.seq (.w4 139023008503242834 92253430076998149 93102704241214558 23011217284727858) (.w4 50882849169279926 100137473975718782 69737738567353874 91409344510887406))) (.seq (.seq (.w4 250028267798072146 251155417705153786 138981222639928118 93945119112629830) (.w4 92826404585803926 61856529231054366 322791159806495286 296050087976705358)) (.seq (.w4 137010799047812286 291116897012746638 51690085244017378 283238775964371626) (.seq (.w4 280986473869806170 95218941887844502 287743058670724054 93524259650871518) (.w4 45952196629958454 313074784352149586 219516622664014787 0))))))))
def a18 : List (Nat × Nat) := [(1394,42706601651289453584904015432301010973),(2293,932320996684832798),(1225,8265073666016214900766),(987,7637600640733565804574),(1776,7637668194727976362014),(1559,1280063249770750670858239459332)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 185707009477116661 16259099182436666 130262275742827770 106155986869224430) (.w4 93245782372454702 74806224030245734 46944947231492554 139265412034791246)) (.seq (.w4 155165870503168798 228072747258941202 280992426617146950 45389229472942270) (.w4 91973368170350242 214699013547295182 93943336568031910 257482346679173778))) (.seq (.seq (.w4 318842147867397998 263960789518853078 330953238599242534 86065155367046982) (.w4 242147732897989918 161043607617343034 199636172334633378 211121265516230)) (.seq (.w4 27092797785833474 260435510352872186 128566485248314142 93245782372716094) (.w4 90424332379292942 92819300790505078 31455535257027550 55102968211114834)))) (.seq (.seq (.seq (.w4 263956404558824698 93524259618365426 105630273305381262 155165922329559722) (.w4 46094197064667286 85081075464340762 128149113465150178 18192106294153014)) (.seq (.w4 105483325199156274 26813306944815110 260438778822204378 93241642050584886) (.w4 78744744387612330 45389229486442206 44827151356594742 257482346671449046))) (.seq (.seq (.w4 263956404309528430 93524259618365426 105630273305381262 155165922329559722) (.w4 46094197064667286 85081075464340762 128149113465150178 58521164992941878)) (.seq (.w4 219565207261609 41166993135828994 267052603251688498 105630273305380478) (.seq (.w4 130257280761004714 128285147735332822 328696963249147458 87469734182193742) (.w4 31464679187350778 138986127488516754 250023393207977502 296050087976705358)))))) (.seq (.seq (.seq (.seq (.w4 137010799047812286 291116897012746638 139023008397073122 38078774441481965) (.w4 138981518916387826 250023392952779742 128141979376885070 318847976206306878)) (.seq (.w4 330953238599240302 242143029953105734 291116897012746638 303329736625562582) (.w4 178107820598035422 314064924520025302 261423232643570798 137017675281664610))) (.seq (.seq (.w4 92826473308955774 75507782129621730 291116897012746362 261464623307498454) (.w4 93523031245918909 330947070885826106 140809929481034863 49471716257636638)) (.seq (.w4 75794951265816386 66502700303191098 71573656617559278 128146042342803826) (.w4 57071355838669950 45670713031068086 263954802396046294 330953238599245062)))) (.seq (.seq (.seq (.w4 86065155367046982 242147732897989918 266911607235912386 137011855745549182) (.w4 318842148124297838 21043305258255326 26670542418414426 57775575990730754)) (.seq (.w4 61715383938779686 252701975171895974 133915802624002650 328696314760732466) (.w4 263958422945990406 330953238599245062 86065155367046982 242147732897989918))) (.seq (.seq (.w4 322791159833108338 95640689586053826 313357148231633494 110270680556048218) (.w4 75788892129924322 149395710866694578 57071356084162106 263954802396039826)) (.seq (.w4 330953238599245062 86065155367046982 242147732897989918 322791159833108338) (.seq (.w4 252698645644288706 328702134388071270 137010799227903794 291116897012745990) (.w4 161220188592644802 212021097093857306 19495318359837694 298295896203921002))))))) (.seq (.seq (.seq (.seq (.seq (.w4 28923729304031910 138424581986651194 133634439525898798 128146042516999902) (.w4 57070436697449598 322782823302497718 261427939881325350 137580994758647794)) (.seq (.w4 46094153936472674 313077932608783642 150099462694281651 261427940094976434) (.w4 296050088113015386 93528636038778694 137017975929376918 46094154034390206))) (.seq (.seq (.w4 322784335359444250 67910894625202882 74804060327318038 11329417297988102) (.w4 41447978567141926 66642419835667018 95640690399579066 133633090788722610)) (.seq (.w4 270148166600034106 90143746460943678 132083990459781530 250584375857980334) (.w4 154181159165826730 105066923821171742 133913650882483058 318842147848527666)))) (.seq (.seq (.seq (.w4 53410102475948082 33143689258276238 92820292922316498 101969664089334474) (.w4 172477002532200310 96757905947561822 328700077258771406 137580994758647794)) (.seq (.w4 45952196629957218 261424065996202066 313220834790149690 199777481200272303) (.w4 93100011207723962 19632894674535342 209206282913648414 204145961195869882))) (.seq (.seq (.w4 313358385196114862 175151053548620714 283378044670642110 128286444826329910) (.w4 93946304523603522 92824948597264090 105203130183649030 263956404299961126)) (.seq (.w4 296050088122194922 86063828263183550 242147732897989918 318844690680188726) (.seq (.w4 162872683864859606 175009349608605570 93106810094683954 231730577526952630) (.w4 69458028794417110 45389229494568254 295760963527444294 217258810344822)))))) (.seq (.seq (.seq (.seq (.w4 128286139940017766 41870659098840010 132650131597493214 70633170736354) (.w4 31457695637247806 176135717698208402 164876091567834886 280986477992543938)) (.seq (.w4 93241491632102550 263956404299958330 93524259618365426 180083467155081614) (.w4 149400517073766202 46093776159974526 261423095379199258 138419501067473702))) (.seq (.seq (.w4 187080682913342146 100135459570385206 105068478774184890 17100418895512022) (.w4 69601076853800962 101969341966779026 74099788877858630 106331396637006998)) (.seq (.w4 251430733680674498 86070824797412614 46093075823396666 93242496874251546) (.w4 287740662139265894 133915802664640734 137010799227903794 322826168361491170)))) (.seq (.seq (.seq (.w4 172518706614961209 329820307638391785 109714800086424658 133780017237267238) (.w4 53975681051725534 352116535141046 117871776295617354 49331356678688326)) (.seq (.w4 242141681528671450 328696585505154238 304178825890172474 236090665133869626) (.w4 325316167075701878 328696314903989466 137010799181373662 93948572114815566))) (.seq (.seq (.w4 330951593409054414 325359443160794490 98730515629938445 93946454924791354) (.w4 183876471968605374 128144405914522978 29765993854477158 183909616999269554)) (.seq (.w4 128144504854481805 87897920028124006 328552746921039754 279717942405828534) (.seq (.w4 149395698156642526 73117306657377850 49335879210043086 134760266406241310) (.w4 29765993834160998 128567292773733962 308776510 0))))))))
def a19 : List (Nat × Nat) := [(989,9736188034436771639681392936427616),(1819,512559770293333408248119271470),(1275,3126612705387770306979471581974858470455619813995985616926),(2293,113808715128862),(1225,4685878361023041380359),(2311,1008920126655406110),(2334,594273786524180334778667081776),(1506,623982231846845127528920227847),(2355,2843643134563360834144386897221968082978070558)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 93952124293420777 104191043915818174 93104185903087930 235806823668714242) (.w4 328696314760733542 61297474816380726 27936870552897022 135325221852217358)) (.seq (.w4 93946188459609366 325324554886784190 151126432585026102 330243542271335509) (.w4 151082189833175470 217405099025614 29765993834152774 29625252066296714))) (.seq (.seq (.w4 117871776228120138 149395710899594198 235815761482550842 90151317680923774) (.w4 235811999107058214 200762926934723070 128286144198283014 91411857244848967)) (.seq (.w4 31458812237254598 81558274387416418 318843702635994222 37509373261456054) (.w4 26952519685439502 4152659997425918 200762922639623222 128286144198283014)))) (.seq (.seq (.seq (.w4 141521571174622414 53974697310619634 328696314760731362 280983901190430478) (.w4 206395708099463778 313080642549523414 137010627345548031 328552489249180099)) (.seq (.w4 280990931868650774 73115309323264222 149394349325485774 87894742934687290) (.w4 330951593659409438 195661117037546082 98730889292087362 26954040306377482))) (.seq (.seq (.w4 279717942228879810 93528636190040934 137017975929376918 312649977558403102) (.w4 8944220088240638 135325221852086282 93946188459609366 325324554886784190)) (.seq (.w4 316592108156461762 26990594662147194 93520883563307733 53974697370132702) (.seq (.w4 322782935237204706 26995967855633438 316591950035490573 128142305718641786) (.w4 330947070885831526 26996530490581974 29487529864923829 318842148054566890)))))) (.seq (.seq (.seq (.seq (.w4 137017975929376918 53974697434744862 353134484724450 117871776295617354) (.w4 330947070877699654 312658447477441914 85611393350435582 75651002294667694)) (.seq (.w4 256078329497494210 325319306510535958 280986478093345750 296044160889331698) (.w4 26987236186591030 137010725970191061 102501652889667278 44129395543450406))) (.seq (.seq (.w4 92120230402398174 128151600234169086 135466131417670502 200762931229820082) (.w4 128286144198283014 133780910639090286 313778428886720306 242148699273102714)) (.seq (.w4 93524242471002334 71567506190673103 291968877000328470 57923498988215754) (.seq (.w4 325324821173438522 296045337710364026 128146042342416178 73115871959786622) (.w4 242148699273103054 55208840280483006 62563313338616118 101966438514493546))))) (.seq (.seq (.seq (.w4 318844690521850170 330952778894479066 322783300128803426 328696963395820258) (.w4 106016014174724802 16121986624725798 128144436105385742 330947070885831526)) (.seq (.w4 328696963395822550 305894299066731199 313777440875023186 96758511756319406) (.w4 149400516988701646 492591961277618 135325221852218186 206393173918551806))) (.seq (.seq (.w4 242148699332610078 318844694851030598 296050087903569022 330952778894348102) (.w4 242183587369781858 324754685771061801 221032569923636438 23714956369534586)) (.seq (.w4 330952778894215790 45952196626942562 10770341547810898 98586681685386086) (.seq (.w4 128151514171247822 5988598784303810 250592579277357058 107594551031175006) (.w4 147987481299984502 115342749146746962 93530160889403950 45952196608723490))))))) (.seq (.seq (.seq (.seq (.seq (.w4 10770341547810898 2329880397161318 137011855573453698 320221349079491710) (.w4 274516509317595810 128144491782146946 242148579269873462 129553013616582267)) (.seq (.w4 248622658280301330 253400633378277998 242139572427361862 218782551639696230) (.w4 3307333133075266 109709912404334102 128286131225699090 330952778857260158))) (.seq (.seq (.w4 82826797311003234 253406731966416158 242148578973781574 225535348045619906) (.w4 26672273131112902 72831909167198 248900594057809114 128425764907983862)) (.seq (.w4 280986477992286766 253400633157166270 242148578973781574 128151514171247822) (.w4 60870967571941623 113647650078395438 328696314729005338 82828193355997406)))) (.seq (.seq (.seq (.w4 313079427029075230 43424237864460998 239893506407071838 274508774075997622) (.w4 128566704473178418 318847976206175802 330947071064346422 96448742528453154)) (.seq (.w4 13729698428953362 135890070153664174 24285224941197158 128286131323341366) (.w4 93952003945205314 242145396477994174 77357738987318 2324180943965150))) (.seq (.seq (.w4 109846333369025154 93523396348940990 93952003845066298 137014492899778782) (.w4 128571085339820314 8665411201245890 2328523160879106 113789426895749294)) (.seq (.w4 128571428776384266 93952003845066298 82826866211102514 274517355219715358) (.seq (.w4 80752315320047570 80715962684607181 330952778889101594 46094055152224866) (.w4 80756511548704026 255371340330503057 262968003624632710 262412642921551742)))))) (.seq (.seq (.seq (.seq (.w4 128144337273031222 318847976206306878 330947071064346422 263012065729382946) (.w4 184014972836187197 168817969606754370 137017675281664610 27515391426927330)) (.seq (.w4 233563248734700298 81564171433217246 116182771708790766 2331654204886118) (.w4 116040896039685110 207519309983976326 128286131448518582 133773849869359662))) (.seq (.seq (.w4 76493494320434910 287745850379147218 274511097537700062 63269212704673874) (.w4 280991279684060446 313074724084196542 44128154290265395 98730369881277114)) (.seq (.w4 80721005027855030 287740662130085434 93524259650871518 46094154034384694) (.seq (.w4 313078920451261722 114214087576029431 128144337385104146 242141634129240934) (.w4 224972235168391250 207526190563396642 287747525310223470 280986477995958494))))) (.seq (.seq (.seq (.w4 86065155367052478 253399250133518642 114253210446928610 6685037148704845) (.w4 221453979361025166 128144410442667902 328699600391179838 137018044805220974)) (.seq (.w4 23714595472612386 43108706232244962 221880697102863006 214647473637326) (.w4 154887840386717198 6691432346091574 129552786012051258 3311641161305842))) (.seq (.seq (.w4 257201305697583106 315888778085466786 235809581016485434 296050087903563434) (.w4 330952778894348102 46094153936472674 45389229484344602 80715730818768978)) (.seq (.w4 318841108553735202 205380821301926626 137011503456655626 26669854976320502) (.seq (.w4 139404465991778306 10344220441117062 204288197632661578 128571343023964166) (.w4 129863226 0 0 0))))))))
def a20 : List (Nat × Nat) := [(624,631425892895655800794691100811),(1071,5132053815798301329752749300473995),(2229,579418507823836867238395232395),(1720,13892165662),(1950,8265073669318843670576),(70,512563397070792259280052813871),(573,62567667197802277331640368),(1827,42374010701084654531102587988400635921),(2244,512563396628043365619608190993),(990,394198045271281359054563530499816079220626278569370461147051793824920164397975537635943391238)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 91972277449592697 328699600503379838 318848169382840866 128433057827327550) (.w4 12600826408898427 184017807441988170 15692687450902394 204283206684836230)) (.seq (.w4 218776432222339366 210761666637267702 248901895345739646 91972689766455062) (.w4 235809581016485434 133915798329042046 137010799227903794 45389229472942626))) (.seq (.seq (.w4 318841108553735202 248336578035948258 232853492428900938 305196194924530742) (.w4 110127834150934758 128147099010534462 93946467732360766 133634443799633906)) (.seq (.w4 137010799227903794 83810576665348402 46657022200186126 242148578973779242) (.w4 66643608524130894 155306646740995174 44128081206383034 116182084518740666)))) (.seq (.seq (.seq (.w4 60874317553534706 262407591908936930 10776057978233190 287747525410491962) (.w4 133915802664640734 137010799227903794 86063093754567394 45530624077661470)) (.seq (.w4 91135901314909450 67106152019855606 239051246153566933 135182500110995814) (.w4 98167187740623962 329265079960803174 302236773690971962 96056048109822406))) (.seq (.seq (.w4 238341906522508030 73963883350532066 91129836612422390 235809572426811638) (.w4 287740661956158310 280986477995958494 55106116309944930 46094055097960846)) (.seq (.w4 45389229486441754 330952581272510546 43417615090819778 253398176572184694) (.seq (.w4 23717052193640006 26641294813240758 9927832148313298 267613057896093650) (.w4 99158569332450150 211605537769201886 330947070877703438 242141312185211438)))))) (.seq (.seq (.seq (.seq (.w4 250548217641111098 128572811893080446 330947070977838650 318848169609462434) (.w4 226799787506835755 318848946771399998 128290207324641398 328699600579791470)) (.seq (.w4 250553754004560610 202879216438546182 128286144108888898 242139572725549678) (.w4 70025250967364454 71182776470230 96199431354647150 75792976572514606))) (.seq (.seq (.w4 295199903355961626 92817097477524226 80720936312706942 128286131459262590) (.w4 328702134389119534 137579929599019630 93530160889401054 46093930696085302)) (.seq (.w4 274553209835029786 208228348934558757 93946188459212866 10770341547812030) (.w4 115445464483046246 76925036597542 224969568793595098 133781013697202850)))) (.seq (.seq (.seq (.w4 137010799227903794 318841108553735202 324723127640726242 103659716548961394) (.w4 113648955695371302 199222983679871590 107599004686029398 328696314729008174)) (.seq (.w4 133775181287989234 137010799227903794 82825495867235042 60588929741292830) (.w4 92121570310685966 318849157217976778 129274638403347138 208228349063135234))) (.seq (.seq (.w4 93946188342034606 10770341547812030 181525906080203426 253407578121378041) (.w4 22454107513130566 154460559572665430 221875354163547358 39202419456937186)) (.seq (.w4 71182672004150 103801746822994878 107735142293902374 128573353039826082) (.seq (.w4 287741714219601466 133775060881318110 93530160889401054 86062359298641718) (.w4 291116897012746546 16403306894658106 313073014897057402 227788355910804259))))))) (.seq (.seq (.seq (.seq (.seq (.w4 58203573604650038 290978122456959658 184016523188439546 109848970572800978) (.w4 75788767675483842 147008018246076958 16398389441797454 93242496613155274)) (.seq (.w4 296050087903568742 330952778894348102 63268890634553954 46094055104775710) (.w4 45389229460489498 313078920265932882 91555282127135430 97046888715192882))) (.seq (.seq (.w4 15981416587269834 24561623121730546 238341447028775934 98729605279851170) (.w4 128145406675585778 93952304670248510 133915802660970718 137010799227903794)) (.seq (.w4 45952196626946786 45389229472941374 313078920265932882 8661326656152262) (.w4 250586119526219838 261991843478569134 23717275612285622 16262711327263490)))) (.seq (.seq (.seq (.w4 47225414084133338 128286131323346554 93952304670251566 242143030174228702) (.w4 63125425822015099 82686807062028842 286053985332175274 48066626226031206)) (.seq (.w4 213711738155764226 133774893356878894 137010799181369054 3736864281266722) (.w4 134763732187676686 318841108596460058 328699793554610734 200762931229819798))) (.seq (.seq (.w4 128286144198283014 156474457142004334 235809572577938465 330947070885831526) (.w4 103762049631324706 109292321342823082 137017675381935674 29625252044544738)) (.seq (.w4 128567292773733962 8982114585742910 150664989622340009 133775164092910030) (.seq (.w4 213712365169450767 85078653092170802 93667256147575058 171213715411509802) (.w4 128144315735543998 137579929599020714 137010799181369050 134899113907915298)))))) (.seq (.seq (.seq (.seq (.w4 492695249289426 90990898884445006 235815391997793118 32309284699177250) (.w4 135325221852086282 93946188459609366 313080642607712382 213711738155730639)) (.seq (.w4 214978659056815154 48068610630294562 156431588773530142 141235393262324250) (.w4 10773738862485378 328702134521892410 93528636038914270 73118328778985270))) (.seq (.seq (.w4 29765993823014646 29625252066296098 274512068198209098 330947070877699654) (.w4 91413810133967554 157417825151423306 130396304562129466 88744613612691958)) (.seq (.w4 311951916557341522 280991430262072102 134762443895278178 29765993834155774) (.w4 29625252075602210 274512068198209098 330947070877699654 137011855491664626)))) (.seq (.seq (.seq (.w4 97006323838821502 213430396141901742 99016027886781566 213711737985500502) (.w4 23723473140130930 247206452977142530 98735386356293046 42292772754492146)) (.seq (.w4 29626136799805442 73119423896163914 128145406855810326 318843625404436030) (.w4 296050087903569022 330952778894348102 313077932465261154 100979781427043963))) (.seq (.seq (.w4 274932115977603666 107596612582838502 318562773093260414 10492787823018742) (.w4 48209592802410498 95071104933626546 292666955196730586 278177500831745878)) (.seq (.w4 128286131323342030 328702134389119534 280986478143539822 242143029953111230) (.seq (.w4 46094055083548282 313220834760656154 257063286787841763 128145406834579902) (.w4 93952304500903486 318848169382323390 110134036215273919 191204414))))))))
def a21 : List (Nat × Nat) := [(1565,508958440107008017),(2122,7637515058596750426159),(1359,7637515058596750426144),(155,2314964016311148603),(1800,4686035987010804768785),(1950,13892714573),(1976,1008920125246406733),(1647,42207187711238039781150902883784720431),(1458,1557204056577708868218284773972840623686140167979897446429)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 23721342937666237 137017675281664610 231907586236942958 255368355169638589) (.w4 91275457535476010 128571343098806962 104084656505134171 135886170560993794)) (.seq (.w4 24284176969176934 235809572394176070 330947070885831526 55100657534573282) (.w4 45530800171320606 135223096363255050 110127834321986081 231869137538714686))) (.seq (.seq (.w4 292671503420820138 207527281677371222 280985262689029690 242143029953111230) (.w4 45952196626947706 231909750851313746 113793228165549281 24284176975207378)) (.seq (.w4 318844690556460018 296050087903569022 137010799047812286 45952196629961442) (.w4 228391313642430546 232712725020871809 96060325949413994 2187398934364914)))) (.seq (.seq (.seq (.w4 4152020071813190 226805525558402002 128564419320283778 328695249689316926) (.w4 93528636001816234 76492673988758050 103794217706136766 109847609194128230)) (.seq (.w4 313219657787838262 43424925265535682 227362162115151078 147003847895878146) (.w4 231446272327226366 10491911569213254 128286131419548550 287746369932174182))) (.seq (.seq (.w4 93524259650871518 274511230779068214 65093018994410766 291116897012746638) (.w4 231909750883950306 330947070787527649 242148578973516466 130818366638433251)) (.seq (.w4 256638789349612310 249461761781597494 29072154846366718 208221116195865406) (.seq (.w4 128286131213376650 93946304610114094 75085853155985954 74100621976077582) (.w4 95076662627869658 45952196626948906 137010799227903794 291123872269273770)))))) (.seq (.seq (.seq (.seq (.w4 24281140428343810 208265852845497058 92964943017087565 99994309894282162) (.w4 102252736963740982 208224294541921162 128571377184211398 93952003945205306)) (.seq (.w4 242141634126352090 207525121254826970 316732619010017850 280983797851162930) (.w4 96057517040280766 291123872269273566 208265852840255202 24565694702622841))) (.seq (.seq (.w4 168817982491656490 258748773681141534 207527281677377662 93952003845066298) (.w4 137010799227903794 82832389315042018 278176529916953886 313080101512088122)) (.seq (.w4 233556033238770651 132795683760577298 243971977485291194 263954677727824698) (.w4 107738020088317238 91972436358405118 93946304610116454 133634443799633906)))) (.seq (.seq (.seq (.w4 242141702982799070 46094196831881614 45530868904428826 46515163738735882) (.w4 74108387305922642 231867823377161954 137011855782382470 180077087882453698)) (.seq (.w4 220471247768846510 226798464640158770 103794217892776458 93952003853192762) (.w4 313220834715051198 150245092206222671 96061648928443194 301817567769205714))) (.seq (.seq (.w4 170933026257176678 91696153841704270 70632900592094 132092163837335854) (.w4 137579929599019630 90426690535755482 86062960593929486 291116897012746546)) (.seq (.w4 278169907342805118 103794217853061690 109847110977921894 128151338077589206) (.seq (.w4 231909755178786426 24562164366773477 133633597631300258 137017675281671130) (.w4 46093514114407138 322966905829262618 21894066090345205 66083494353243298))))))) (.seq (.seq (.seq (.seq (.seq (.w4 74945549440584250 250450755213794302 58343825783722430 76493086522154410) (.w4 328702134421626594 93530160889405662 274511230779068214 61856529217684898)) (.seq (.w4 313079427029075230 103662168964636387 16264296212532110 93952304670248506) (.w4 261705541055619294 16297754027433398 185428562288378613 90433935971385642))) (.seq (.seq (.w4 267613058054954618 303752344232991458 234405732311304810 191333309141418286) (.w4 295202394512756410 102530440761378874 235809572479765378 330953238454281342)) (.seq (.w4 78744173326176054 75084852387317806 263399093639120142 278175812636712206) (.w4 75119130775329506 17663218377889409 13862949693358706 168961576238258238)))) (.seq (.seq (.seq (.w4 187114448701168234 26670885774754030 2181557779104230 221175884523569154) (.w4 128564015593357954 328695249689316926 90426621862808174 92824360307334778)) (.seq (.w4 318848169609462434 158827780016415430 5278469728567422 73514808967286) (.w4 226799963651642838 104224079534169366 16536841956166498 128564191751244346))) (.seq (.seq (.w4 274511230681157178 45952196610426274 261707817325371474 235815761442442814) (.w4 278175812636714110 143728657422293730 203865899198775486 251716009670022930)) (.seq (.w4 211606851893136966 330947070877703438 242147015617747502 328700893071874918) (.seq (.w4 155307101063324518 111537541185479250 70019690047930370 115624533433451118) (.w4 109714890230007622 296050087935413466 330952778894348102 50738624196184674)))))) (.seq (.seq (.seq (.seq (.w4 263399093639644446 242147015617748238 318850811024186214 251717375272355162) (.w4 22733825842062018 74951858924227638 275074786332183146 74100068131344830)) (.seq (.w4 48210271540545662 261709526499131854 50738267845369150 128150367330174238) (.w4 328702134389119534 93530160889405662 313219657894006582 328132633709093570))) (.seq (.seq (.w4 128150212962356102 280985262689032750 242141634129234530 278169134248691742) (.w4 10488092461080186 236089913462690178 173183937066633778 328699600390923014)) (.seq (.w4 90005805041000242 47922603183376414 15696342508445306 7389029551505422) (.w4 135325221852086282 228067911021563454 93946197188873494 318848169382847678)))) (.seq (.seq (.seq (.w4 46944668222726850 115337659598833722 259277159013617462 74249038870552986) (.w4 173180269012389070 91839043221788822 91129149647428422 228065587444392710)) (.seq (.w4 235809572392731314 280991430271247206 90431225887132258 47922603059251710) (.w4 10207580462587514 200762931229819090 128572184725229318 313080642549517886))) (.seq (.seq (.w4 103660734445158611 128150358963849030 93952304670251566 91272442657317086) (.w4 274516960085351138 109819302204473554 47928319898486614 10488092387156674)) (.seq (.w4 236089913462690654 235809572577942362 93528636220449638 48767771176144694) (.seq (.w4 352829425393274 117871776295617354 93946188459613922 32343992111277246) (.w4 66086264780948885 109708224463963770 91129149647430774 7427813085348758))))))))
def a22 : List (Nat × Nat) := [(1976,13892665421),(52,11752138378453465587118296651773443554474110639078541821059088)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 280991430271238353 73115884844681826 278169108216095934 144011098761272954) (.w4 213429520128476238 95631817184052382 168824566852422714 74101077443681950)) (.seq (.w4 23722996595886206 267620406530872814 47924020575673614 33989248085984310) (.w4 29343781354799106 135465959340573514 206395643524747014 90432325429955862))) (.seq (.seq (.w4 133778372257980026 93951308202582002 137012143550571710 128286131290705478) (.w4 318843625504443970 226665577397854914 91975872318610386 98446210274495678)) (.seq (.w4 318844961239273018 115062004315887915 235809572604158882 293227959338076598) (.w4 45670713051123510 278282934764634426 306605090456542206 76352490538731982)))) (.seq (.seq (.seq (.w4 45952196631267702 72973807242381506 46375280935765270 306641357180044578) (.w4 26676636938607881 207095216263594078 115194379606629574 113514519008715274)) (.seq (.w4 251146539754133802 318844703413312526 178951219075287374 293227942157682710) (.w4 46375281167113822 93529048467703074 291116888422549530 137015141250960254))) (.seq (.seq (.w4 92677395147168043 193163003873004526 93245782372454814 184121579131315046) (.w4 27241502237852574 22589086330193510 26643369282437438 115200671547195394)) (.seq (.w4 83536403179571786 11197428671782198 128426873106270842 178950274183666222) (.seq (.w4 293227942157682710 46375281167113822 93529048467703074 45670713051123510) (.w4 22589086349598802 155558908610552678 157416158478277814 278452636230157430)))))) (.seq (.seq (.seq (.seq (.w4 115058280690289322 279295313278999762 23582327646789526 46515163980041794) (.w4 81841179575519422 294496001187448094 74664091852152414 103521306868253990)) (.seq (.w4 128144985904449366 288345483550333486 250583164795558021 29344034943468446) (.w4 27232706144436242 31318014636524282 318841486432993598 26248003311272711))) (.seq (.seq (.w4 44966334331421446 298442547915852994 45952196631267930 45670713051127950) (.w4 128144642106395258 298478758805576238 273808294768351853 82830748640546398)) (.seq (.w4 46656884761756958 235809572413965610 44543756602249014 83531205311570790) (.w4 128142284212603466 83818904650848814 45389229484348382 74670212161413262)))) (.seq (.seq (.seq (.w4 294500944695067942 45812279527803490 297978207354291474 80158355618596238) (.w4 23152014873791582 160370855559759462 27937407339927154 29765993821831614)) (.seq (.w4 41876083812931146 24417956401972122 115199670836861238 128426872997355810) (.w4 81841377125802854 45530426509165854 46656300676875530 253969772157011242))) (.seq (.seq (.w4 45812279487307954 90426995487868178 113508287115495254 128145664396828674) (.w4 288345488009271854 128289172161369709 46937857455724875 234120091180537062)) (.seq (.w4 94928181284640114 31455535276821698 234401218253758186 277894092931928982) (.seq (.w4 114639366801917550 103519339791720450 82826414978573158 45952196626024570) (.w4 59744448976193210 114774228558218542 273530504955628482 46233680185991334))))))) (.seq (.seq (.seq (.seq (.seq (.w4 137010799193955378 291116888422549530 23438698676069058 243410607963704474) (.w4 94224665523324506 27093347540867082 496088077370274 3738247192707094)) (.seq (.w4 254245788147712110 94365364273882018 46093269088142614 128145664396821786) (.w4 320996756829837870 288449722329663221 76072694947191758 196406279769493498))) (.seq (.seq (.w4 78744555394369998 85218879276516950 72981336550869430 294079329229931798) (.w4 46233680185985634 45952196596015202 105908458291798098 313077739183476534)) (.seq (.w4 92678184143135430 128148365856804034 137017675249162798 181341952678988103) (.w4 137010799047154146 291116879832352790 26360210435148318 115056175959186670)))) (.seq (.seq (.seq (.w4 273109860095691930 233135671822063166 26672303116978994 226516989656629342) (.w4 115199670818118854 320955340498733198 98454774658171338 86070704464531014)) (.seq (.w4 81840591134066178 91974506336027934 45530800295185598 128144715383506186) (.w4 74670212161411630 294500944695067942 45812279527803490 313077460162381074))) (.seq (.seq (.w4 212388583082263 44969546712158638 55381800494408550 107456149747080314) (.w4 26812250500694342 44969134405517906 128147477013667754 50737258311653934)) (.seq (.w4 273532295886604478 46375281020838054 318841499297187106 252135387367542454) (.seq (.w4 66079057586750750 291116879832352790 329226164627376738 41874164059808566) (.w4 230598376845804442 23577448576648054 50285506130027366 114639366678971954)))))) (.seq (.seq (.seq (.seq (.w4 196402680671967642 113508961318016082 233983584375870774 66083438455490142) (.w4 226660506063800842 293229789205961778 114780396362208222 318847976206043746)) (.seq (.w4 55100275085741878 83811397003969822 45812279442474254 46233680185984274) (.w4 313220834575196242 11611184329169195 81878215298325038 96617245888422773))) (.seq (.seq (.w4 235808159533042450 224801808551977830 257345809661105790 99293869302022458) (.w4 144610700870486934 252421737083767354 318847976176034034 45952196626943798)) (.seq (.w4 128571781121908818 71646505009246 250726728362696038 313077460147047022) (.seq (.w4 195699641702326327 154605106804232418 24427233547982974 96624005961679738) (.w4 235809572383300666 128571342929470310 71358742200414 27796124446301542))))) (.seq (.seq (.seq (.w4 128288454781109462 88742662761844290 92113177995189258 22588562326361530) (.w4 235809572394173086 91976130087815770 264797586512871670 186691315924959294)) (.seq (.w4 251575980729895390 193446514594611658 93527768491431914 318843625504443962) (.w4 63262886185078582 291116897012746546 264797586512874038 93947957940788238))) (.seq (.seq (.w4 264945973401427582 149539148929540802 92117515840848522 71182937429994) (.w4 93947957872368998 250590749589184126 46094055144365418 6448294518129946)) (.seq (.w4 251146746117948125 24418416031634498 93245782372450486 3307371906147174) (.seq (.w4 2189512050541302 313074466545802194 230322983735165111 99574764636013126) (.w4 176978136929997910 146376834 0 0))))))))
def a23 : List (Nat × Nat) := [(973,1695821),(193,11843512325589388861469),(1656,4624946523102417030279840073334861),(1638,5111484171158284899859484197167151),(1610,7379319187810216697886),(581,702640713217187873),(2061,5172611183183531760221143016267806),(1323,42207066016782230448142502253696507910),(45,345766931862197110622124006191614264606749),(1116,1311446539297715728333689650560754199705487705357571867376924768178787490555739251529638151836628472667919124222917607430)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 252980881767598769 10907415427353282 93520256518259002 78752355202829882) (.w4 33848179974014550 4582049352582234 128426873177178118 46093041498005602)) (.seq (.w4 186270247260063002 94795080123490358 39237492170628054 104646695716067593) (.w4 144612139497098938 206542312325974906 160093254632541090 251146539766588110))) (.seq (.seq (.w4 102107996394555522 235809572343581590 79589452826747750 291116897012746546) (.w4 250587305065384502 26669854976314950 211576778063874 186269985115412142)) (.seq (.w4 94795080123490358 313077460138007510 22870471095124007 93245782423047182) (.w4 71182768087910 97144681915293030 44126178600622578 210758535622231234)))) (.seq (.seq (.seq (.w4 73175632913254 211743474916597094 43558723164510010 128426873177178118) (.w4 189364053760970519 99856561789934562 235809585301097434 70469931700022)) (.seq (.w4 56792461095968102 104788592857647958 99853993206026006 137714035686840878) (.w4 274652075589570382 92120771638004358 137010876464301906 45952196626942518))) (.seq (.seq (.w4 99258162307211346 91417663880495418 96057748969949974 235814515987906598) (.w4 46094055152231270 94794783954371866 226666106712431574 222439179397341890)) (.seq (.w4 117454537432302838 95921104563541630 57070462468039526 51440954343623094) (.seq (.w4 41873588273874198 106615109454069762 51481932711267510 80011570740005245) (.w4 232291788042603178 53833659215970998 116745240618015770 226104831829282394)))))) (.seq (.seq (.seq (.seq (.w4 251146539754134170 106611836534980670 318847976358354998 46093041492496182) (.w4 94789505439565082 250591479732837334 8655456585325930 226665805977289462)) (.seq (.w4 127584079340872386 182434876712750646 195696175642124738 220610653828359110) (.w4 235809572336244814 8659279219860326 211747632211624858 212435550798262))) (.seq (.seq (.w4 313074462123562670 20899978753773795 22875397507584310 106754953602730462) (.w4 318843625504443650 46233680185985214 264797586512875342 137009961636268714)) (.seq (.w4 45952196626942518 94224720211583682 22870587166496738 318847976206045410) (.w4 212435554861846 96057255079646894 91976129852414986 313071945196177714)))) (.seq (.seq (.seq (.w4 103373328177463947 93522984044008390 76352391810325038 104606294034811526) (.w4 104784035882538906 298014511463861114 94224235962370910 206536587246374878)) (.seq (.w4 102108249722659534 318847976206041738 59744448976193210 131523398421775662) (.w4 211743474916593490 43559234071888310 128285087716802566 252556354288421510))) (.seq (.seq (.w4 190209522400954198 95069575733774642 17386063069029058 169099552043762330) (.w4 117729780242516554 92401409070928950 101832096270458486 137017675271443522)) (.seq (.w4 45530181700749502 46233680185984266 264797586527031118 264945518241453954) (.seq (.w4 93948507622408750 128425850904190590 45952196626945310 313073474395119698) (.w4 141656772618256943 10912401668375222 318847976206041406 32159364349500778))))))) (.seq (.seq (.seq (.seq (.seq (.w4 93948507622409430 128425850904190590 190208732234582698 178249318331390934) (.w4 48626350649575974 45952196596010806 19677618238070866 31881604603120505)) (.seq (.w4 215121689887572350 19636081546432442 91414438346953534 96056237136872074) (.w4 66083958178256146 128144337227683102 50740045999708718 46094055070827878))) (.seq (.seq (.w4 137714439387940122 264945969146695322 43559234071891526 274652075606343686) (.w4 226665376568774206 313079397005725250 71572393839330195 114499694441727482)) (.seq (.w4 93952003754760318 106616728410194166 313073470086254390 169103971480804059) (.w4 114496129618872306 96056026804980998 160238295676685578 241860936467947126)))) (.seq (.seq (.seq (.w4 69463680841091218 291116897012746430 8659279233227730 211747632211625126) (.w4 274652075649600134 313077739191733206 218921327233767299 235809572348563682)) (.seq (.w4 264797586518254438 128288454781109014 128571342803897922 223702360242032867) (.w4 108447329457343602 159952697468193338 117448365369268682 274372623633418866))) (.seq (.seq (.w4 152070418914674286 93245047923212982 45952196623147878 45530426515326378) (.w4 46515163738735882 137997322928463954 274652075649600134 8659279233227730)) (.seq (.w4 226665805977289462 32161705201705014 211784289977044790 193162827899933541) (.seq (.w4 235809576721386758 23996774729060150 272821726806909798 329258848199580842) (.w4 113224041755905294 117448365399803310 160238295810248382 101685174111247990)))))) (.seq (.seq (.seq (.seq (.w4 10907415359065334 104504046967259454 93528915117149142 69455498966672230) (.w4 45952196623140198 45389229465470378 291116914193139562 250726728412102658)) (.seq (.w4 235814043455526714 209251015178132842 99581525004716777 235808618917202634) (.w4 99609850171564902 108301064529841329 232998671128268030 144610700682267406))) (.seq (.seq (.w4 190209170282973010 95921654487785710 137017675381935682 45952196626941878) (.w4 3314982548873298 209213193731637250 280812279654589126 98307964031666146)) (.seq (.w4 99713212941670258 75930858076703210 172336020321541150 15976580644148570) (.w4 135607001896520250 44551882681555022 252978592426435010 137010790549360186)))) (.seq (.seq (.seq (.w4 82826316230625206 83107335900038430 46656300645680398 131523368399340842) (.w4 137997314380730014 27796644059880402 93948507622409430 94368405188185662)) (.seq (.w4 70469972859962 189756000862018918 254248953580422998 46093041459602278) (.w4 250726642537268506 70469922659966 117135456870669670 137015141231042734))) (.seq (.seq (.w4 258469970189913051 13448159038082054 18507437237013042 158263667219044442) (.w4 251575924819300270 128144337411711150 137017675249162798 45952196626941878)) (.seq (.w4 59744448976193210 91980832823379246 3311254675725266 15418835955942134) (.seq (.w4 274652075606343686 128430609696755262 232993868039168706 313215461782395438) (.w4 44126208492739039 232999894951987882 46094153936476718 59785899934287130))))))))
def a24 : List (Nat × Nat) := [(909,91277957957360535644364811),(1718,40376826402986469707354537247626361264573008551947),(1486,5756005709323776155678),(707,330766962027109109438749860151318933363117454023442448),(1351,631422262907981531442783191070),(1555,42207877424584910240149045998059257886),(758,628934294272308019933836058654),(1655,8892042291439133384734),(424,1477489595012351046090255015341829046701071207182887026718)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 318841525101469309 66082041528165058 49611513065178458 313079427029075230) (.w4 218918986449720595 226664109641897246 251008799246092854 93100887470309706)) (.seq (.w4 144609489508960710 77200965637048146 252421737083773818 318847976206437030) (.w4 15412496661284790 274652075606343686 128430609696755262 45952196596015202))) (.seq (.seq (.w4 294360924550799442 226660531934140894 313076347579864890 183177067468202223) (.w4 215121612578161370 128426868884311994 250585904905394734 43559100916371014)) (.seq (.w4 206577178804685350 75930020541963281 55102908061387538 274658092708070686) (.w4 99757249284999710 97747384844227545 99722558720379626 192320588955060938)))) (.seq (.seq (.seq (.w4 304066262214314638 171913782166749878 235806011790131530 82826440752440166) (.w4 71182887224918 212435529178470 128290602352055982 91131443101239942)) (.seq (.w4 45952196596015202 232999379627876434 43602991258473746 75930020541963281) (.w4 55102908061388030 274658092708070686 313079526028937758 170366777827297391))) (.seq (.seq (.w4 329260093610200174 192319790130595950 313500973820480142 82826440752437806) (.w4 26678638225982750 251148829208018946 251568752342013506 294358248777912118)) (.seq (.w4 318841525131479650 93948507622408630 264945969137655422 128430609696755270) (.seq (.w4 164033112884748994 101542589711582438 43561510612959554 232999895073497326) (.w4 235809572394177810 46094153936479078 250726642537268506 313076927526411902)))))) (.seq (.seq (.seq (.seq (.w4 117588299916282423 194711060401949878 154604269355602418 168396744923482630) (.w4 146157631965563450 128149242098554306 46093208963326822 137715848137213210)) (.seq (.w4 3311254675725266 264797586518246162 204280470816096694 94790613525793390) (.w4 294356019690150870 27840392604621358 117593917559348353 155304537829870774))) (.seq (.seq (.w4 197247174165990514 48208570639780874 11613945995793774 27798443542118734) (.w4 106617115231325430 26676138597091894 137719713592442882 137017675381938474)) (.seq (.w4 45952196601120162 316982926558437458 74382646813854346 200339885567581714) (.w4 45670713070258926 45952196619209010 114772841283913922 94544589172969018)))) (.seq (.seq (.seq (.w4 48910806454575385 114915670420032126 80861527788561394 65100818679797042) (.w4 61855867818542594 294072384268208566 65657197364846734 235809572409117886)) (.seq (.w4 93529048467708202 45670713051123510 113478305103028306 23159677268991742) (.w4 65093019249085090 46094128084354998 46515163756561690 93529048505065554))) (.seq (.seq (.w4 235809572398763210 230994601800961846 147989736161348178 301392842523352810) (.w4 28790452197071826 128566700177555522 74522430715266350 65657197309003038)) (.seq (.w4 128144040907840710 46375281167113822 45530800295183650 253969746598495498) (.seq (.w4 45812279487307954 235809843161138450 41975028134251130 179661327423571118) (.w4 313214203356980118 31602281515357171 299281045984056762 113506641998323066))))))) (.seq (.seq (.seq (.seq (.seq (.w4 95772567373288434 65655432077321062 103513378403454142 128144826825116170) (.w4 179696142540020270 111398470349687929 198654948395780086 226943673459083210)) (.seq (.w4 22589095086071790 65093933899778638 61855867791804814 94373885574580598) (.w4 90425238618048634 179654915095987566 83817083599913026 46375281167113822))) (.seq (.seq (.w4 45530800295183650 253969746598495498 115195027978389530 93529048329822122) (.w4 128144985964484906 313220834617137710 191758914797740595 80159399260000502)) (.seq (.w4 63261572049996998 78884764572911418 65657270323971374 259175001953209534) (.w4 128144041066171594 46375281167113822 45530800295183650 253969746598495498)))) (.seq (.seq (.seq (.w4 45812279487307954 235809843161138450 70631813128898 242427971026229374) (.w4 279156272066135158 128566618367139434 48626921853748998 78884764572911990)) (.seq (.w4 115201543444432174 74670212161407310 72837111317857574 293236287279006990) (.w4 72975241992281138 98454757286937878 313074724216704570 63967136500326143))) (.seq (.seq (.w4 271698237579270350 80157191797018482 252702679516781198 54116190705747718) (.w4 46094128092219698 65657197540082970 235809572409117886 137010799193955378)) (.seq (.w4 291116888422549530 62139892905386690 177685101556866794 57918091564884090) (.seq (.w4 90425329034403586 285204591125792258 65092636743370030 45952196620912830) (.w4 294494588143077402 109567637291600834 273530225883024954 74665418810269862)))))) (.seq (.seq (.seq (.seq (.w4 313079427029337382 278451017070059435 50317678741626970 114632177031520378) (.w4 91409335852141294 109567293694222250 114780396362206146 318847976206043746)) (.seq (.w4 50737284082241334 72973790061987642 226666609178641686 319407111131865794) (.w4 137015141220948998 274652075649600134 250584053854182402 70633004408170))) (.seq (.seq (.w4 252457424189070694 149536456944854009 291681419151217038 45670713069997626) (.w4 291116897012745602 32442858190080646 222579677221161594 128571781121901434)) (.seq (.w4 102676078736244982 226664921341561778 318842139322556030 191905277638976198) (.w4 94229278325673566 93102944614687410 23158045066594794 128286131290704546)))) (.seq (.seq (.seq (.w4 75508400608971354 30188455480199290 31316970973627290 110972869027236710) (.w4 313221010710796846 69879004153676635 192318699336437914 291681204194450442)) (.seq (.w4 53839792423109874 222579677407419418 46797433525699450 45952196626941878) (.w4 250726728287985746 70633140456046 102668064425319782 226661906366536706))) (.seq (.seq (.w4 128566854807788498 194542097668448962 91693795923794322 252561164712348126) (.w4 82825942527182094 33851383934158110 110832118798680066 318844961239272530)) (.seq (.w4 129417407367324354 252695193367412814 291119413940128466 37929567011930206) (.seq (.w4 148831240482391206 195699370975232658 70632980283454 264945969315126630) (.w4 329258693580754502 94790080970427474 44164768687659990 0))))))))
def a25 : List (Nat × Nat) := [(1348,8892235962721154244746),(708,41542452026321343490522266420386570256),(539,5071100100869304625304594375508045),(1610,621558326396051486),(671,289609522873641839468573231007125128102193085217505309),(735,7379400266899509583902),(1793,596734252134324083872774750238),(313,1544935863357513529335304956455275118943039269520332406816)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 137015141366564069 4014081844683458 56509432423187886 220468116651975346) (.w4 44123962177422958 148832670868511770 31455535351794726 160092279689127054)) (.seq (.w4 252416054838501618 252275162755563582 69458131950967342 45952196602955966) (.seq (.w4 137856572680642642 274652075649600134 8659279233227730 313214439529840642) (.w4 194573156667859650 112105739822370594 312511177126255670 53834264989339946)))) (.seq (.seq (.w4 117589665518263322 94365441797724342 46515163980040794 45952196633364406) (.seq (.w4 291116879832353082 137293437955018554 94795080164511566 8659279233227730) (.w4 106616728410194842 137015141234575050 32484729826253098 24703322714741237))) (.seq (.w4 23156503189723094 117448365456950142 278738285972228678 71989705716342518) (.seq (.w4 46382732780833446 87469777157162274 24848247675748598 128285087716802566) (.w4 2185350460672646 76635486108851154 116746456114994814 106611806474929050))))) (.seq (.seq (.seq (.w4 46093075983174726 235809843161138458 299810745365896198 272819743678072426) (.seq (.w4 71291417033772146 148833387976399898 31455535327811002 46093269110301542) (.w4 46515163745289498 264797586496102482 104497651909330634 264945969237790518))) (.seq (.w4 313078924546477638 101687678021573995 96056039505461926 159530205912434282) (.seq (.w4 264945805879878366 116744085344161038 110552550638158746 137017675381939206) (.w4 78744744344750098 226666609178903838 26678135800401738 313214439529840642)))) (.seq (.seq (.w4 258191248246218087 132789159652427182 110981557865354018 66081690523737718) (.seq (.w4 110417001663761190 11048234295954130 93527759839103846 50740045999708718) (.w4 82826414976599990 52567008869156126 46656515394045198 46233680185984298))) (.seq (.w4 94790905456042066 91417380402961366 65517764629996226 11191664827376322) (.seq (.w4 110552550638158138 235808820934418046 46093075899687782 103554524373386522) (.w4 55804306123856561 140109003766828722 136869477471035506 200340693250022930)))))) (.seq (.seq (.seq (.seq (.w4 55100657370603766 85218823430539066 45389229484345782 103513842215487682) (.seq (.w4 94366489817587878 323769823991368358 45952196626942202 294500944863104042) (.w4 45670713051122274 235809572413972562 80898430173515574 93522528688743001))) (.seq (.w4 45952196601120518 291116879832352790 109566138385501054 235809572413970730) (.seq (.w4 325141251296923446 95772812459579030 44588329726446202 63833429648810265) (.w4 316171601843786094 80152145209532666 274088528503704774 98454933364870298)))) (.seq (.seq (.w4 49612591078377222 74522387775424818 78884764572911990 294074140910224686) (.seq (.w4 45530800295190706 105907814264276234 114778338900641610 235808129305348730) (.w4 313080101415489334 113507642700761723 48913417815786902 94367245503628894))) (.seq (.w4 50737795215199434 72833052573632030 103521306867467534 105907814267429030) (.seq (.w4 114778338900641610 313215461705059898 300548335132189378 213154418778509606) (.w4 41870204006369866 77144079926326 22738577064657362 128426873076122742))))) (.seq (.seq (.seq (.w4 45531135203805786 46515163746600202 293227967928272970 23856398035781658) (.seq (.w4 128145664517803210 128571342803772262 313072989097725511 318848178069866727) (.w4 284505446804721462 113512182531425626 80153511009260138 114636510495841478))) (.seq (.w4 69455499136017094 46094196837910926 114774580780270874 45389229484348382) (.seq (.w4 128144826878206094 294079329398495790 253962208677136458 72976568950005938) (.w4 313079427028813078 190912870651955575 114772824103520694 293229411268370598)))) (.seq (.seq (.w4 291116888422549530 235809572409117634 270821309386791210 65093019137937926) (.seq (.w4 46656884761756958 220158171679884586 22306911259530858 313073345449236578) (.w4 40182741315944942 111399827416482470 50317116257796982 48913417815790902))) (.seq (.w4 11613847163836966 55100275085741630 65657270323447070 83817083583007786) (.seq (.w4 74670212161408570 72837111317857574 293236287279006990 72975241992281138) (.w4 1394833163542 0 0 0)))))))
def a26 : List (Nat × Nat) := [(313,343044673413718851632591648559646850269216),(735,702637415688937502),(569,18743031523751222845597),(605,7379319187810216575006),(1675,9408740273391164563486),(2224,958236319061373925928354283566),(324,2372483453689493378168319129287840020784713443795152412702)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 42 then (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x280250009ff93fe27fa4ff09fd93fa27f24fe09fb93f627ea4fd09f993f227e24fc09f793ee27da4fb09f59044207e40f87bf0f791ed23d747ac0dc61b5a33bc58d8aff14fa29dc5320a5c141e27b441a07c50e341c4c38107010dde16cc2c8056a0a7814ec29d05390a7014dc28f826304a409380a28142 else 0x28845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28125020a039406280a5010a019402) else (if page < 3 then 0x29045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a221443 else (if page < 4 then 0x29845304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a421483 else 0x2a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c3))) else (if page < 7 then (if page < 6 then 0x2a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5434a86150b2a145424a8415072a0c5414a821503 else 0x2b0e5618ac295842b065604ac0157f2afc55f4abe157b2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b0ab5956a2ad2559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa29544) else (if page < 8 then 0x2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bc2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3a5670acd959a2b325660acb95952b28564cac915912b20563cac7158d2b18562cac51588 else (if page < 9 then 0x2c20583cb07160d2c18582cb0516092c10581cb0316052c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bac5754aea15d32ba25740ae795ce else 0x2ca45944b28164f2c9c5934b26164b2c925920b2396462c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb091611)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a1cb4296842d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a9654 else 0x2daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b9696) else (if page < 13 then 0x2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5becb7d16f92df05bdcb7b16f42de65bc8b7896f02dde5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b60b6b96d6 else (if page < 14 then 0x2eb65d68bac97582eae5d58baa97542ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297432e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a else 0x2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c))) else (if page < 18 then (if page < 16 then 0x2fc05f7cbef17dd2fb85f6cbed17d92fae5f58bea97d42fa65f48be897d02f9c5f34be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b12f605eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c else (if page < 17 then 0x30446084c10181f303c6074c0e181b30346064c0c1817302c6054c0a181330246044c08180f301c6034c06180b30146024c041807300c6014c02180330046004bff97fe2ffa5ff0bfd97fa2ff25fe0bfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e1 else 0x30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f185c30b66168c2c985830ae6154c2a185330a2613cc27184d3098612cc2518493090611cc23184530886108c1f983e307a60ecc1d1838306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c129824)) else (if page < 19 then 0x315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c31366268c4c9898312e6258c4a989431246244c48188f311c6234c46188b31146224c441887310c6214c42188331046204c40187f30fc61f4c3e187b30f461e4c3c187730ec61d4c3a187330e461c0c37986e else (if page < 20 then 0x31e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d531a8634cc6918d131a0633cc6718cd3198632cc6518c93190631cc6318c53188630cc6118c1318062fcc5f18bd317862ecc5d18b9317062dcc5a98b4316662c8c5898b0 else 0x326464c4c98192f325c64b4c96192b325464a4c941927324c6494c92192332446484c90191f323c6474c8e191b32346464c8c1917322c6454c8a191332246444c88190f321c6434c86190b32146424c841907320c6410c81990232026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f531e863ccc7918f1))))) else (if page < 31 then (if page < 26 then (if page < 23 then (if page < 22 then 0x32e865cccb9197132e065b8cb6996c32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995c32b46564cac195732ac6554caa195332a46544ca8194f329c6534ca6194b32946524ca41947328c6514ca2194332846504ca0193f327c64f4c9e193b327464e4c9c1937326c64d4c9a1933 else 0x336c66d4cda19b3336466c4cd819af335c66b4cd619ab335466a4cd419a7334c6694cd219a333446684cd0199f333a6670ccd999a3330665cccb19953328664ccc919913320663ccc7198d3318662ccc519893310661ccc319853308660ccc11981330065fccbf197d32f865eccbd197932f065dccbb1975) else (if page < 24 then 0x33ec67d4cfa19f333e467c4cf819ef33dc67b4cf619eb33d467a4cf419e733cc6794cf219e333c46784cf019df33bc6774cee19db33b46764cec19d733ac6754cea19d333a46744ce819cf339c6734ce619cb33946724ce419c7338c6714ce219c333846704ce019bf337c66f4cde19bb337466e4cdc19b7 else (if page < 25 then 0x347268e0d1b9a36346a68d0d199a32346268bcd171a2d345868acd151a28344e6894d121a2334446884d101a1f343c6874d0e1a1b34346864d0c1a17342c6854d0a1a1334246844d081a0f341c6834d061a0b34146824d041a07340c6814d021a0334046804d0019ff33fc67f4cfe19fb33f467e4cfc19f7 else 0x34f469e4d3c1a7734ec69d4d3a1a7334e469c4d381a6f34dc69b4d361a6b34d469a4d341a6734ca6990d319a6234c26980d2f9a5e34ba6970d2d9a5a34b26960d2b9a5634aa6950d299a5234a26940d279a4e349a6930d259a4a34926920d239a46348a6910d219a4234826900d1f9a3e347a68f0d1d9a3a))) else (if page < 28 then (if page < 27 then 0x35746ae4d5c1ab7356c6ad4d5a1ab335646ac4d581aaf355c6ab4d561aab35546aa4d541aa7354c6a94d521aa335446a84d501a9f353c6a74d4e1a9b35346a64d4c1a97352c6a54d4a1a9335246a44d481a8f351c6a34d461a8b35146a24d441a87350c6a14d421a8335046a04d401a7f34fc69f4d3e1a7b else 0x35f46be4d7c1af735ec6bd4d7a1af335e46bc4d781aef35dc6bb4d761aeb35d46ba4d741ae735cc6b94d721ae335c46b84d701adf35bc6b74d6e1adb35b46b64d6c1ad735ac6b54d6a1ad335a46b44d681acf359c6b34d661acb35946b24d641ac7358c6b14d621ac335846b04d601abf357c6af4d5e1abb) else (if page < 29 then 0x367e6cf8d9e9b3c36766ce8d9c9b38366e6cd8d9a9b3436666cc8d989b30365e6cb8d969b2c36566ca8d949b28364e6c98d921b2336446c84d901b1f363a6c70d8d9b1a36326c60d8b9b16362a6c50d899b1236226c40d879b0d36186c2cd849b08360e6c18d829b0436066c08d809aff35fc6bf4d7e1afb else (if page < 30 then 0x370e6e18dc29b8337046e04dc01b7f36fc6df4dbd9b7a36f26de0dbb9b7536e86dccdb91b7136de6db4db61b6b36d46da4db41b6736cc6d94db19b6236c26d80daf9b5e36ba6d70dad9b5a36b26d60dab9b5636aa6d50da99b5236a26d40da79b4e369a6d28da49b48368e6d18da29b4436866d08da09b40 else 0x37926f20de39bc6378a6f10de19bc237826f00ddf9bbe377a6ef0ddd9bba37726edcddb1bb537686eccdd91bb137606ebcdd71bad37586eacdd51ba937506e9cdd31ba537486e8cdd11ba137406e7cdcf1b9d37386e6cdcd1b9937306e5cdcb1b9537286e4cdc91b9137206e38dc69b8c37166e28dc49b88)))) else (if page < 36 then (if page < 33 then (if page < 32 then 0x381e7038e069c0c38147024e041c07380c7014e021c0338047004dff9bfe37fa6ff0dfd9bfa37f26fdcdfb1bf537e86fccdf91bf137e06fbcdf71bed37d66fa8df49be837ce6f98df29be437c46f84df01bdf37bc6f74dee1bdb37b46f64dec1bd737ac6f54dea1bd337a46f44de81bce379a6f30de59bca else 0x38b0715ce2b1c5438a67148e289c50389e7138e269c4c38967124e241c47388c7114e221c4338847104e201c3f387c70f4e1e1c3b387470e4e1c1c37386c70d4e1a1c33386470c0e179c2e385670a4e141c27384c7094e121c2338447084e101c1f383c7074e0d1c18382e7058e0a9c1438267048e089c10) else (if page < 34 then 0x39327260e4b9c96392a7250e499c9239227240e479c8e391a722ce451c893910721ce431c853908720ce411c81390071fce3f1c7d38f871ece3d1c7938f071dce3b1c7538e871cce391c7138e071bce371c6d38d871ace351c6938d0719ce331c6538c8718ce311c6138c0717ce2f1c5d38b8716ce2d1c59 else (if page < 35 then 0x39b8736ce6d1cd939b0735ce6b1cd539a8734ce691cd0399e7338e669ccc39967328e649cc8398e7318e629cc439867308e609cc0397e72f8e5e9cbc397672e4e5c1cb7396c72d4e5a1cb3396472c4e581caf395c72b4e561cab395472a4e539ca6394a7290e519ca239427280e4f9c9e393a7270e4d9c9a else 0x3a4a7490e919d223a427480e8f9d1e3a3a7470e8d9d1a3a2c7454e8a1d133a247444e881d0f3a1c7434e861d0b3a127420e839d063a0a7410e819d023a027400e7f9cfe39fa73f0e7d9cfa39f273e0e7b9cf639ea73d0e799cf139e073bce771ced39d873a8e749ce739cc7394e721ce339c47384e701cdd))) else (if page < 39 then (if page < 37 then 0x3ad0759ceb31d653ac67588eb09d603abe7578eae9d5c3ab67568eac9d583aae7558eaa9d543aa67548ea89d503a9e7538ea69d4c3a967524ea41d473a8c7514ea21d433a847504ea01d3f3a7c74f4e9e1d3b3a7474e4e9c1d373a6a74d0e999d323a6274c0e979d2e3a5a74b0e959d2a3a5274a0e939d26 else (if page < 38 then 0x3b5676a8ed49da83b4e7698ed29da43b467688ed09d9f3b3c7674ece1d9b3b347664ecc1d973b2c7654eca1d933b247644ec81d8f3b1c7634ec61d8b3b147624ec41d873b0c7614ec21d833b047604ec01d7f3afc75f0ebd1d793af075dcebb1d753ae875cceb91d713ae075bceb71d6d3ad875aceb51d69 else 0x3be877ccef91df13be077b8ef69dec3bd677a8ef49de83bcc7790ef11de13bc0777ceee9ddc3bb67768eec9dd83baa7750ee91dd13ba0773cee71dcd3b987728ee49dc83b8e7718ee29dc43b867708ee09dc03b7e76f8ede9dbc3b7676e8edc9db83b6e76d8eda9db43b6676c8ed89db03b5e76b8ed69dac)) else (if page < 40 then 0x3c7a78f0f1d9e3a3c7278e0f1b9e363c6a78d0f199e323c6278c0f179e2e3c5a78b0f159e2a3c5278a0f139e263c4a7890f119e223c427880f0f9e1d3c38786cf0d1e193c30785cf0a9e143c267848f089e103c1e7838f061e0b3c147818f029e033c047804f001dff3bfc77f0efd9dfa3bf277dcefb1df5 else (if page < 41 then 0x3cfa79f0f3d9e7a3cf279e0f3b9e763cea79d0f399e723ce279c0f379e6e3cda79b0f359e6a3cd279a0f339e663cca7990f319e623cc27980f2f9e5e3cba7970f2d9e5a3cb27960f2b9e563caa7950f299e523ca27940f279e4e3c9a7930f259e4a3c927920f239e463c8a7910f219e423c827900f1f9e3e else 0x3d7c7af4f5e1ebb3d747ae4f5c1eb73d6c7ad4f5a1eb33d647ac4f581eaf3d5c7ab4f561eab3d547aa4f541ea73d4c7a94f521ea33d447a84f501e9f3d3c7a74f4d9e9a3d327a60f4b9e963d2a7a50f499e923d227a40f479e8e3d1a7a30f459e8a3d127a20f439e863d0a7a10f419e823d027a00f3f9e7e)))))) else (if page < 63 then (if page < 52 then (if page < 47 then (if page < 44 then (if page < 43 then 0x3e0c7c14f821f033e047c04f801eff3dfc7bf4f7e1efb3df27bdcf7b1ef53de87bccf791ef13dde7bb8f761eeb3dd47ba4f741ee73dcc7b94f721ee33dc47b84f701edf3dbc7b70f6d9eda3db07b5cf6b1ed53da87b4cf691ed13d9e7b38f669ecc3d967b28f641ec73d8c7b14f621ec33d847b04f601ebf else 0x3e947d20fa39f443e847d04fa01f3f3e7c7cf4f9e1f3b3e747ce4f9c1f373e6c7cd4f9a1f333e647cc4f981f2f3e5c7cb4f961f2b3e547ca4f941f273e4c7c94f921f233e447c84f901f1f3e3c7c74f8e1f1b3e347c64f8c1f173e2c7c54f8a1f133e247c44f881f0f3e1c7c34f861f0b3e147c24f841f07) else (if page < 45 then 0x3f207e3cfc71f8d3f187e2cfc51f893f107e1cfc31f853f087e0cfc11f813f007df8fbe9f7c3ef67de8fbc9f783eee7dd8fba9f733ee27dc0fb79f6e3eda7db0fb59f6a3ed27d98fb21f633ec47d84fb01f5f3ebc7d74fae1f5b3eb47d64fac1f573eac7d54faa1f533ea47d44fa81f4f3e9c7d34fa61f4b else (if page < 46 then 0x3fc07f78fee1fda3fb27f60feb9fd63faa7f50fe99fd23fa27f3cfe69fcc3f947f24fe41fc73f8c7f14fe19fc03f7e7ef8fde9fbc3f747edcfdb1fb53f687eccfd91fb13f607ebcfd71fad3f587eacfd49fa83f4e7e98fd29fa43f467e88fd09f9e3f3a7e70fcd1f993f307e5cfcb1f953f287e4cfc91f91 else 0x404c8095012202340448085010201f403c807500e201b4034806500c2017402c805500a201340248045008200f401c8035006200b401480250042007400c8015002200140007ffcfff1ffd3ff87fecffd1ff93fee7fd8ffa9ff43fe67fc8ff89ff03fde7fb8ff69fec3fd67fa8ff49fe83fca7f90ff11fe1))) else (if page < 49 then (if page < 48 then 0x40ce8199032a06440c68189030a06040be817902ea05c40b6816902ca05840ae815502a205340a48145028204f409c8135026204b409481250242047408c8115022204340848105020203f407c80f501e203b407480e501c2037406c80d501a2033406480c5018202f405c80b5016202b405480a50142027 else 0x414e8299052a0a441468289050a0a0413e827904ea09c4136826904ca098412e825904aa09441268249048a090411e8239046a08c41168229044a088410e8219042a08441068209040a08040fe81f903ea07c40f681e903ca07840ee81d903aa07440e681c9038a07040de81b9036a06c40d681a9034a068) else (if page < 50 then 0x41d0839d072a0e441c68389070a0e041be837906ea0dc41b6836906ca0d841ae835906aa0d441a68349068a0d0419e8339066a0cc41968329064a0c8418e8319062a0c441868309060a0c0417e82f905ea0bc417682e905ca0b8416e82d905aa0b4416682c9058a0b0415e82b9056a0ac415682a9054a0a8 else (if page < 51 then 0x426284c1097a12e425a84b1095a12a4250849d09321254248848d090a120423e847908ea11c4236846908ca118422e845908aa11442268449088a110421e8439086a10c42168429084a108420e84190822102420283f907ea0fb41f283e107ba0f541e883cd07920f141e083bd07720ed41d883ad07520e9 else 0x42e285c10b7a16e42da85b10b5a16a42d285a10b3a16642ca85910b1a16242c285810afa15e42ba85710ada15a42b285610aba15642aa85510a9a15242a285410a7a14e429a85310a5a14a429285210a3a146428a85110a1a1424282850109fa13e427a84f109da13a427284e109ba136426a84d1099a132)))) else (if page < 57 then (if page < 54 then (if page < 53 then 0x437c86f50de21bb437486e50dba1b6436a86d10d9a1b2436286c10d7a1ae435486a50d421a7434a86910d1a1a2434286810cfa19e433a86710cda19a4332865d0c921914320863d0c7218d431686250c42187430a86110c1a182430286010bfa17e42fa85f10bda17a42f285e10bba17642ea85d10b9a172 else 0x44248845108220f441c8835106220b441488251042207440c881510222034404880510021ff43fc87f50fe21fb43f487e50fc21f743de87b90f621eb43d287a10f3a1e643c8878d0f121e143c087790eea1dc43b687690eca1d843ae87550e921d143a0873d0e721cb439487210e2a1c3438487050e021bf) else (if page < 55 then 0x44a48945128224f449c8935126224b449489251242247448c8915122224344848905120223f447c88f511e223b447488e511c2237446c88d511a2233446488c5118222f445c88b5116222b445488a51142227444c8895112222344448885110221f443c887510e221b4434886510c2217442c885510a2213 else (if page < 56 then 0x452a8a51149a29245228a41147a28e451a8a31145a28a45128a21143a28545068a09140a28044fe89f913ea27c44f689e913ca27844ee89d913aa27444e689c9138a27044de89b9136a26c44d689a9134226744cc8995132226344c48985130225f44bc897512e225b44b4896512c225744ac895512a2253 else 0x45ac8b5516a22d345a48b4516822cf459c8b3516622cb45948b2516422c7458c8b1516222c345848b0516022bf457c8af515e22bb45748ae515c22b7456c8ad515a22b345648ac515822af455c8ab515622ab45548aa515422a7454c8a9515222a345448a8114fa29e453a8a7114da29a45328a6114ba296))) else (if page < 60 then (if page < 58 then 0x46308c5d18b231446268c49188a310461e8c39186a30c46168c29184a308460e8c19182a30446048c0518022ff45fc8bf517e22fb45f48be517c22f745ec8bd517a22f345e48bc517822ef45dc8bb517622eb45d48ba517422e745cc8b9517222e345c48b8517022df45bc8b7516e22db45b48b6516c22d7 else (if page < 59 then 0x46b28d611aba35646aa8d511a9a35246a28d411a7a34e469a8d311a5a34946908d1d1a3234546888d0d1a1234146808cfd19f233d46788ced19d233946708cdd19b233546688ccd199233146608cbd197232d46588cad195232946508c9d193232546488c8d191232146408c7d18f231d46388c6d18d2319 else 0x47388e6d1cd239947308e5d1cb239547288e4d1c8a390471e8e391c6a38c47168e291c42387470c8e151c1a38247028e011bfa37e46fa8df11bda37a46f28de11bba37646ea8dd11b9a37246e28dc11b7a36e46da8db11b5a36a46d28da11b3a36646ca8d911b1a36246c28d811afa35e46ba8d711ada35a)) else (if page < 61 then 0x47c68f891f0a3e047be8f791eea3dc47b68f691eca3d847ae8f591eaa3d447a68f491e8a3d0479e8f391e6a3cc47968f291e4a3c8478e8f191e2a3c447868f091e0a3c0477a8ef11dda3ba47728ee11dba3b6476a8ed11d9a3b247628ec11d7a3ae475a8eb11d5a3a8474e8e951d223a347448e851cf239d else (if page < 62 then 0x484c9095212242348449085210241f483c907520e241b4834906520c2417482c905520a241348249045208240f481c9035206240b481490252042406480a9011201a402480290011ffa3fe47f88fed1fd23f847ee8fd91faa3f447e68fc91f8a3f047de8fb91f6a3ec47d68fa91f4a3e847ce8f991f2a3e4 else 0x48d491a5234246748cc9195231a46248c2918122fa45e48ba917122da45a48b2916122ba45648aa9151229a45248a29141227a44e489a91252242447488c9115222244348849105220243f487c90f521e243b487490e521c2437486c90d521a2433486490c5218242f485c90b5216242b485490a52142427))))) else (if page < 73 then (if page < 68 then (if page < 65 then (if page < 64 then 0x495a92b1255a4aa495292a1253a4a6494a9291251a4a24942928124fa49e493a927124da49a4932926124ba496492a9251249a49249229241247a48e491a9231245a48a49129221243a486490a9211241a4824902920123fa47e48fa91f123da47a48f291e123ba47648ea91d1239a47248de91b9236a46b else 0x49da93b1275a4ea49d293a1273a4e649ca9391271a4e249c2938126fa4de49ba937126da4da49b2936126ba4d649aa9351269a4d249a29341267a4ce499a9331265a4ca49929321263a4c6498a9311261a4c24982930125fa4be497a92f125da4ba497292e125ba4b6496a92d1259a4b2496292c1257a4ae) else (if page < 66 then 0x4a6494c5297a52e4a5a94b1295a5294a50949d29325254a48948d29125214a40947d28f251d4a38946d28c25174a2c945528a25134a249445288250f4a1c9435286250b4a149421283a5064a0a9411281a5024a02940127fa4fe49fa93f127da4fa49f293e127ba4f649ea93d1279a4f249e293c1277a4ee else (if page < 67 then 0x4aec95d52ba25734ae495c52b8256f4ad895ad2b4a5684acc95952b225634ac495852b0255f4abc95752ae255b4ab495652ac25574aac95552aa25534aa495452a8254f4a9c95352a6254b4a9495252a425474a8c95152a225434a8495052a0253f4a7c94f529e253b4a7494e529c25374a6c94d529a2533 else 0x4b6c96d52da25b34b6496c52d825af4b5c96b52d625ab4b5496a52d425a74b4c96952d225a34b4496852d0259f4b3c96752ce259b4b3496652cc25974b2c96552ca25934b2496452c8258f4b1c96352c6258b4b1496252c425874b0c96152c225834b0496052c0257f4afc95f52be257b4af495e52bc2577))) else (if page < 70 then (if page < 69 then 0x4bec97d52fa25f34be497c52f825ef4bdc97b52f625eb4bd497a52f425e74bcc97952f225e34bc497852f025df4bbc97752ee25db4bb497652ec25d74bac97552ea25d34ba497452e825cf4b9c97352e625cb4b9497252e425c74b8c97152e225c34b8497052e025bf4b7c96f52de25bb4b7496e52dc25b7 else 0x4c6e98d931aa6344c6698c9318a6304c5e98b9316a62c4c5698a9314a6284c4e9899312a6244c469889310a6204c3e987930ea61c4c36986930ca6184c2e985930aa6144c269849308a6104c1e9839306a60c4c169829304a6084c0e9819302a6044c06980930025ff4bfc97f52fe25fb4bf497e52fc25f7) else (if page < 71 then 0x4cf099dd33b26754ce899cd33926714ce099bd337266d4cd899ad33526694cd0999d33326654cc8998d33126614cc0997d32f265d4cb8996d32d26594cb0995d32b26554ca8994d32926514ca0993d327264d4c98992d32526494c90991d32326454c869909320a6404c7e98f931ea63c4c7698e931ca638 else (if page < 72 then 0x4d789aed35d26b94d709add35b26b44d669ac535826af4d5c9ab535626ab4d549aa535426a74d4c9a9535226a34d449a85350269f4d3c9a7534e269b4d349a6534c26974d2c9a5534a26934d249a45348268e4d1a9a31345a68a4d129a21343a6864d0a9a11341a6824d029a0133fa67e4cf899ed33d2679 else 0x4e009bfd37f26fc4df69be937ca6f84dee9bd937aa6f44de49bc537826ef4ddc9bb537626eb4dd49ba537426e74dcc9b9537226e34dc49b8537026df4dbc9b7536e26db4db49b6136ba6d64daa9b51369a6d14da09b3d36726cd4d989b2d36526c94d909b1d36326c54d889b0d36126c14d809afd35f26bd)))) else (if page < 78 then (if page < 75 then (if page < 74 then 0x4e829d0139fa73e4e7a9cf139da73a4e729ce139ba7364e6a9cd1399a7324e629cc1397a72e4e5a9cb1395a72a4e529ca1393a7264e4a9c91391a7224e429c8138fa71e4e3a9c7138da71a4e329c6138ba7164e2a9c51389a7124e229c41387a70e4e1a9c31385a70a4e129c21383a7054e089c0d3812701 else 0x4f029e013bfa77e4efa9df13bda77a4ef29de13bba7764eea9dd13b9a7724ee29dc13b7a76e4eda9db13b5a76a4ed29da13b3a7664eca9d913b1a7624ec29d813afa75e4eba9d713ada75a4eb29d613aba7564eaa9d513a9a7524ea29d413a7a74e4e9a9d313a5a74a4e929d213a3a7464e8a9d113a1a742) else (if page < 76 then 0x4fa09f393e6a7c84f8e9f193e2a7c44f869f093e0a7c04f7c9ef13dda7ba4f729edd3da27b34f629ebd3d727ac4f569ea13d3a7a64f4a9e913d1a7a24f429e813cfa79e4f3a9e713cda79a4f329e613cba7964f2a9e513c9a7924f229e413c7a78e4f1a9e313c5a78a4f129e213c3a7864f0a9e113c1a782 else (if page < 77 then 0x503ca07540e281b5034a06540c2817502ca05540a28135022a041407a80e501aa02d404a807500aa009400a8004ffc9ff13fda7fa4ff29fe13fba7f64fea9fd13f9a7f14fe09fb93f6a7eb4fd49fa53f427e74fcc9f953f227e24fc29f813efa7de4fba9f713eda7da4fb29f613eb27d54fa89f4d3e927d1 else 0x50dca1b5436286b50d4a1a5434286750cca195432286350c4a185430285f50bca17542e285b50b4a16542c285750a4a141426284b5092a10d420a83f507ca0f541e283b5074a0e541c2837506ca0d541a28335064a0c5418282f505ca0b5416282b5054a0a54142827504ca09541228235044a085410281f))) else (if page < 81 then (if page < 79 then 0x5160a2bd45728ad5158a2ad45528a95150a29d45328a55148a28d45128a15140a27d44f289d5138a26d44d28995130a25d44b28955128a24d44928915120a23d447288d5118a22d44528895110a21d44228835104a205440287f50fca1f543e287b50f4a1e543c287750eca1d543a287350e4a1c5438286f else (if page < 80 then 0x51eca3d5479a8f251e2a3c1477a8ee51daa3b1475a8ea51d2a3a1473a8e551c8a389470a8e051bea37946ea8dc51b4a36546c28d751aca35546a28d351a4a34546828ce519aa331465a8ca5192a321463a8c6518aa311461a8c25182a30145fa8be517aa2f145da8ba5170a2dd45b28b55168a2cd45928b1 else 0x5276a4e949ca938526ea4d949aa9345266a4c9498a930525ea4b9496a92c5256a4a9494a928524ea499492a9245246a489490a920523ea47948ea91b5234a46548c2917522ca45548a29135224a445488290f521ca435485a90a5212a42148329055208a40d481290051fca3f547e28fb51f4a3e547c28f7)) else (if page < 82 then 0x534ca6954d229a25340a67d4cf299d5338a66d4cd2998532ca6514c9a992531ca6354c5a98a5312a61d4c3298352fca5f54be297a52f2a5dd4bb297552e6a5c94b8a97052dea5b94b6a96b52d2a5a14b3a96652caa5854aea95c52aca5554aa295352a4a5454a7a94e5298a5254a429435284a50149fa93c else (if page < 83 then 0x6640c2b58b5afff63c2aeb1563aca354eac8698202e2a6440c91d602b1505696b8598402f9a629eac79578b2cc5c52a9dd6042ea85c06cc79786aba360f6b0f55f0ae695588a9f5860337e5fecca0576e29d553a8a7494e8a9cc5394a71d4e329c3537aa6f14dc29b7536aa6d14d829af535ca6a54d429a7 else 0x2b8165dac32164d2c765a38add966e308758b0b4057c0b0b45a66b7297b42c826146c2d557f2e0a628ac1697362cad5e0cbce170d2e636650cb09733abf3)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10813 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-10813)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 33, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5345) : wantedMask i=outRhs i := by
  by_cases he0_42 : i<2688
  · by_cases he0_21 : i<1344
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
        · by_cases he15_18 : i<1152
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
          · by_cases he18_19 : i<1216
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
    · by_cases he21_31 : i<1984
      · by_cases he21_26 : i<1664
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
            · by_cases he24_25 : i<1600
              · have h := outPg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
              · have h := outPg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
        · by_cases he26_28 : i<1792
          · by_cases he26_27 : i<1728
            · have h := outPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · have h := outPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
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
      · by_cases he31_36 : i<2304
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
            · by_cases he34_35 : i<2240
              · have h := outPg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
              · have h := outPg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
        · by_cases he36_39 : i<2496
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
  · by_cases he42_63 : i<4032
    · by_cases he42_52 : i<3328
      · by_cases he42_47 : i<3008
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
            · by_cases he45_46 : i<2944
              · have h := outPg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
              · have h := outPg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
        · by_cases he47_49 : i<3136
          · by_cases he47_48 : i<3072
            · have h := outPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := outPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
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
      · by_cases he52_57 : i<3648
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
            · by_cases he55_56 : i<3584
              · have h := outPg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
              · have h := outPg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
        · by_cases he57_60 : i<3840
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
    · by_cases he63_73 : i<4672
      · by_cases he63_68 : i<4352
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
      · by_cases he73_78 : i<4992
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1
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
