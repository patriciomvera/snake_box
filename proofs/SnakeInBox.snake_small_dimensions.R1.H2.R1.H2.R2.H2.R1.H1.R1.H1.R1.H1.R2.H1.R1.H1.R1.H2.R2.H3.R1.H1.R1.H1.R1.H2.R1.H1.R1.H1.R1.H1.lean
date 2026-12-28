import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def prevDec (w : Nat) : Nat := (List.range 36).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3140be02e40b502c80ae02b40a702900a2028409a0254094024c0920244090023408b02280890220086020408001ec06f01b406c019c064018805f017405c01600570154054013c04d012c04a0124048011c0460114044010c04200f803c00ec02f00b8024006c01a00640180058014 else 0x55c1510514144050c142050414004fc13e04f413b04e813904e013704d413404c413004bc12e04b412c04ac129049c1260494124048c120046c10d043010b04281090420104040c10204040f403cc0f003ac0e8039c0e603740dc03640d8035c0d603540d403480d103400cf03380cb) else (if page < 3 then 0x7dc1f407cc1f207c41ef07b81ed07b01eb07a81e707901e307881da072c1ca07241c8071c1c607101c207001bf06f81bd06b01ab06a81a8069c1a606941a30660197065819506501930648191064018f063818d063018b0614184060818105f016f05b416c05ac164058c161057c15e else (if page < 4 then 0xad42b40acc2b20ac42b00abc2ae0ab42ac0aa82a90a982a50a902a30a8429e0a742980a582940a3428509e027009bc26e09a826909a02670990263098825e0968259095c255094823908e023508bc22d08982200864218082c20a080c202080420007fc1fe07f41fc07ec1fa07e41f8 else 0xdc036e0db436c0dac3690d9c3650d7c3510d3c34e0d343400cf833d0cd83320cc03280c9c3260c943240c5c3160c543140c4c3050c103030c083010c002fe0bf42fc0bec2fa0be42ee0bac2ea0ba42e70b942de0b582d50b4c2d10b402cd0b302cb0b282c90b202c70b182c50b102b6))) else (if page < 7 then (if page < 6 then 0x107841c106c416103440c102c40a10244080ff03fb0fe83f90fe03f70fd83f50fcc3f20fc03e90f8c3dd0f683d60f503ce0f2c3c90f203c70f0c3c10f003bc0ee43b80edc3b60ed43b20ec43b00eac3aa0ea439d0e683940e2c38a0e243880e1c3860de43780ddc3760dd43730dc8371 else 0x12d44b412cc4b212c04ae12b04a2126c4971258494124c48e123448c1224488120c47e11f447c11ec47a11e447811d847411c8461117045b11684591160454114844c1128448111c4461114443110844010f843c10ec43a10e443810dc43610d443410cc43210c442f10b442c10ac420) else (if page < 8 then 0x14f853c14ec53a14e05231488521147c51e147451c146c519145c5161454513144850f143850d143050b14285091420507141450414084ff13f84fd13f04fb13b84ed13b04eb13a84e913a04e613904e313884df134c4cb13284c913044c012fc4be12f44bc12ec4ba12e44b812dc4b6 else (if page < 9 then 0x17b85ed17ac5ea17645d717585d317445d017205c5170c5c216d85b516d05b316c85b116b85ac16ac5aa169c5a316805931648590163c58d16245851610583160458015fc57e15dc57615d456d15b056b15a856915a05661588561157c55e1574552154054f153854d153054a1518540 else 0x1a0467c19dc67319c066e199c66519906631988661197c65e197465b19686591960657195865519506531948651193464c192c64a192064318f463c18dc63618c863118c062f18b862c18a8629189c6261894620187c61e18706161850611183060b17f85fb17e05f717d45f417c85f1)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x1c207071c147041bfc6f81bd46f31bc86f11bc06ef1bb86ed1ba46e81b9c6e61b846d71b546d21b406cc1b2c6ca1b1c6c61af86bd1aec6ba1ae46b81adc6b61ad46b41acc6b21ac46ac1aac6a81a9c6a41a8869f1a7469a1a646961a546941a486911a4068e1a246871a146841a0c682 else 0x1e5078e1e3478c1e2c7891e207871e187851e107831e087811e0077f1df877c1de47781ddc7761dd07691d907631d847601d7c75c1d647571d587341cc872b1ca87291c9c7261c947241c8c7221c8071f1c7871d1c7071a1c647181c5c7161c547141c4c7121c4470f1c3070b1c28709) else (if page < 13 then 0x20ac82a20a4828209c8262094822208081c205c814204c80f20148011ff47fc1fec7fa1fe47f81fdc7f61fd47f41fc87f11fb87ed1fb07eb1fa87e51f747db1f687d91f5c7d61f547d21f447d01f3c7ce1f347cc1f2c7ca1f247c81f1c7c61f147c41f0c7be1ef07ba1ee47ad1e98795 else (if page < 14 then 0x23a48e723988e523908e323888e023788db23688d923608d223408cb22f88bd22f08bb22e88b622a88a9226489722588942244890223c88d223088b222888922208872214884220c882220487421cc87121c086f218085f214c85121408492120847211884520e483820dc83620d4834 else 0x267099b2668998265c996264c97e25f497b25dc97325c897025bc96e25b496c25ac965259095d257095b256895725589552550951254094f253894d250493d24e092f24b492c24ac92a247891d246c91a2464918245c916244c90824008ff23f88fb23e88f923e08f423c48ed23b08eb))) else (if page < 18 then (if page < 16 then 0x28c4a3028bca2e28b0a2b28a4a28289ca202854a14284ca122844a10283ca0e2834a0c282ca082818a0027f49f127b89ed27b09eb27a49e627949e327889df27749db27649d8275c9d627549d427489d0273c9ca27009b926dc9b626d49b026b89ac26ac9aa26a09a5268099f267899d else (if page < 17 then 0x2a14a842a0ca812a00a7f29f8a7d29f0a7929e0a7729d8a7429cca7229c4a7029bca6e29b0a6b29a8a6929a0a672998a64298ca622984a602978a5c296ca5a2964a58294ca522940a4f2938a4d2930a4b2918a45290ca422904a3f28f4a3c28eca3a28e4a3828dca3628d4a3428cca32 else 0x45ed16c457914f450d1334499119443510643f90f343b90e443650cf43190c142e90b442c10ab429d0a54285053414504c411d0163fccfcd3e84f6d3cc8ef63588cf3319cc65318cc5f3174c59311cc353088c0d2fdcbc32e4cb712d3cb1f2a9ca8f2a38a8d2a30a8b2a28a892a1ca86)) else (if page < 19 then 0x4fbd3ed4fa93e94fa13e74f993e54f913ba4ed93b14ead3a44e713934e2937d4dc936a4d8d35c4d493444cdd3304c9d31e4c513064be12e74b592c64ae52b44a9d2a34a5d28749d92664961253491924248e5221484920847fd1fe47d91ee47b11e047751d8473d1c346d51a5465d189 else (if page < 20 then 0x5109441510143f50e943950dd43550d143350c943050bd42d50ad42a50a5428509942550914235089421508141f507941d506d41950614165055414504d4125045410503d40e503540c502d40a5025408501d406500d40150013ff4ff93fd4ff13fb4fe93f94fe13f44fcd3f24fc53f0 else 0x531d4c653154c4530d4c253054bf52dd4b252c54b052bd4ae52b54ac529d4a652954a4527d49e527549c5255491524148f523948d523148b52294865211482520548051fd47e51ed47951e147751d547451914635189461518145e5169458515d4565155454514d451513144b5129447))))) else (if page < 32 then (if page < 26 then (if page < 23 then (if page < 22 then 0x5665597564d590563958d56255875611582560558055f957a55dd56f55915635589560557d55d5569555554154f553554b550953b549d522548551d547151b5459512542d50353e54f853dd4f553c94f153c14ef53b54ec53ad4ea53a54e453814df53794da53654d653394cb53254c8 else 0x58c962f58a1624586d6185859614584d610583d60b5829609581d606581160057fd5fe57e55f657cd5f157bd5ed57ad5e757995e4578d5e257855e057715d557515d357495d157415cf57315c757115c357095c156fd5bd56f15bb56e95b856dd5b556c95ae56b55a856955a4568d59b) else (if page < 24 then 0x5bfd6fd5bcd6f15bb56eb5ba96e95b9d6e55b8d6e25b856dc5b516d25b356cc5b196c55b0d6c05afd6b55ab96ac5aa96a95a996a45a716995a556935a3d68c5a2d68a5a256885a0167e59f567c59e566c59a5667599965f597965c595d653592d64a5921647591963f58f563a58dd635 else (if page < 25 then 0x5eb97a75e997a35e8579d5e7179b5e697955e4178f5e357895e217875e117825dfd77e5df57735db576c5dad76a5da17645d8d75c5d6d7595d517515d2d74a5d257465d0973d5cf17375cd97335cc972a5ca57275c997245c8d71f5c697195c597155c517135c3d70d5c2d7085c09701 else 0x60e583660d583360c983160c182e60b582b60a5824608981f607181b6069819605d8156051810603980d60298096021804600d7ff5ff97fd5fed7f85fdd7f65fd57f35fc17eb5fa97e95f997e55f917e35f797d95f557d35f497d15f417ce5f357c45f0d7bf5ef97bc5eed7ba5edd7b4))) else (if page < 29 then (if page < 27 then 0x6621986661198365e597665cd96b657d948650593b64999256489916642190763e98e163798d563398c462f98ba62d98b562ad8a5628989d627189b62558916241885621187f61f987c61e587461c587061a5868619985f617185a6161855614d84d61298456111842610584060f183b else (if page < 28 then 0x6959a4f6939a4d692da4968fda3c68e1a3368c9a2e68b5a2b68a9a286895a206875a1b6869a176851a10682da0868059ff67e99f867d59ef67b99ed67b19ea679d9e3677d9d967599d5674d9d167419c867019bc66ed9b866d59b366bd9a966959a366899a0667d99e6671997663d98c else 0x6f45bcf6f39bc96eedbb66eb9ba36e5db966e35b8c6e2db846dfdb7d6dd9b726dc1b6f6d95b586d4db456d05b306cb1b256c7db1e6c51b136c49b046c09b016bf5ae36b5dad46b49ad06b35ac66b11ab26a9daa56a8da936a35a896a15a8069e5a7869dda7469c5a7069ada65696da58)) else (if page < 30 then 0x745dd167451d117405d0073f1cf973a9ce8739dcdf736dcd87341cce7331cca7325cc8731dcbb72e5cb672c1cad7291c9b7269c987245c8b71edc7271bdc697195c627181c5a7161c527139c3a70e5c307069c157035bfb6fe5bec6fa9be96fa1be66f95be16f81bdc6f55bd46f4dbd2 else (if page < 31 then 0x799de667979e5c796de5a795de54794de4f7931e477915e4278fde3e78e9e3878d5e3178c1e2d78b1e297855e147845e0b77e5df7779dde1777ddd87751dd17739dc97711dc37709dc076f5db676b9dab7685da07679d967651d927645d897605d7c75edd7775c9d4d74c9d2d74a1d1f else 0x7e89fa17e09f7f7df9f797dcdf707db5f677d99f5f7d71f5b7d51f527d3df4d7d31f497d21f3d7cedf2d7c85f1b7c59f127c41eed7b91ee37b69ed87b59ed27b3dec67b05ec07af9ebb7ae9eb87ad5eb07a9dea57a91ea37a59e957a51e927a39e897a05e7a79e1e7279b5e6a79a5e68)))) else (if page < 37 then (if page < 34 then (if page < 33 then 0x821608281fa07b81e207481c206f81ba06c8192059815e055814e04b81260468116042810604080fe03880da03580d203080be02d80a2025808201f807601c806e019805e016804601080220058009ff57fd1fef7f85fd97f5dfd67f41fca7f21fbf7ef9fbc7ed9fae7ea9fa97e95fa4 else 0x855214b8512143850a14084fe13984da12c84a61268492123848a1218472118845e11284260fe83ea0f783d60f183b20eb839a0e583920e3838a0e083720db83660d8835a0d0830a0c182f60bc82ea0b782ce0b282ba0ad82ae0a5828a0a0827a09c826a0998262095824e090822a086) else (if page < 35 then 0x88ca23088b62298896223888a213883a20a881a205881220387ee1f287c21ef87ba1ea879e1e287821de876e1d8875e1d587261bc86e61b686d61b486c61b086be1ae86b61aa86a61a8869e1a6868e19f867a19b8662189861218285e617485c616e85ae168859e166857a15c856a157 else (if page < 36 then 0x8d8635f8d7235b8d6a3548d3a34b8d2a3488d123428d063408cfa3338cb232b8ca63288c9e3208c7a31d8c6a3178c4230e8c1a3018bee2fa8bc62ef8b662d88b562d48b4e2c08afe2bb8ada2af8a9229d8a7229b8a522938a3227d89b226a89922598952250893a24788ee23a88e2233 else 0x92fa4bd92e24b692be4ae92b24aa92a24a7927e498925a4959232489921648391e2472919a4599136447910e44290fe43d90ea43890ca43190ba427906e40e90324008f9a3e58f8e3dc8f6a3d38f263c18ef23b18eb23a98e9238b8e2a3898e163838df23728dc636b8da63678d9a363))) else (if page < 40 then (if page < 38 then 0x9512543950a53f94f653c94ee53a94da52e94b652c94ae52a94a6528949651f947a51c946e51a9466518945e5169456514944e511943e50d943250b942a5099422507941a50594124fe93e64f793ca4e3938a4df93724da93664d793564d3934a4d1933e4ce932e4c9931e4c293024bf else (if page < 39 then 0x96d65b496c65b096be5ad96b25ab96aa5a996a25a696965a4968659f9666597965a5959652593964a591964258f963a58d9632587961658195fa57a95e257795da57595d257395c657095be56e958655e956e559955e5569552553954a551954254e953654c952a5499522547951a545 else 0x99c266b99aa667998e662997e65c996664d992e64a991663f98da63598ca62f98b662a989a623988a621987661b9862617985a615984660f983a60d9832609981260297fe5fc97ee5f997de5f697d65e7979a5e597925e3977e5de97765dc974e5d297425cf97365ca97225c796fa5b7)) else (if page < 41 then 0x9e9e7a49e8e79b9e667969e4678f9e0a77c9dea7789dd67709dba7689d9e7629d7675b9d5e74b9d227479cf673c9cc272a9c867209c6e7199c627179bf66f69bd66f49bc26ec9b4a6be9aee6b99ade6b29ac66b09abe6ae9ab26a79a926969a526939a2a6819a0267e99f667a99d6672 else (if page < 42 then 0xa16a855a152853a14284fa13a84aa11e843a10a841a10283da0ea839a0de836a0d2830a09e825a08e81ea06a817a056814a046810a03680ca02a809a01e806a0127f49fce7f29fc67f09fba7e59f7a7dc9f5a7d49f427cf9f2a7c79f127be9eea7b99ee27b79eda7b49ec27ab9eaa7a9 else 0xa4da92aa46e8e0a3468cfa3368cba3268c8a31e8c6a3168c4a3068c0a2fa8bda2ee8baa2e68b8a2de8b6a2d68b4a2ae8a9a2a28a6a2928a3a28a89fa27689ca266898a256894a22a87ba1e6877a1da874a1c6870a1b6867a19a85fa17a85b))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2742 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 54, refAt (2688+i.val)<10551 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2742) : refAt i<10551 := by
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
  · by_cases he21_32 : i<2048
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
      · by_cases he26_29 : i<1856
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
        · by_cases he29_30 : i<1920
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
    · by_cases he32_37 : i<2368
      · by_cases he32_34 : i<2176
        · by_cases he32_33 : i<2112
          · have h := inPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · have h := inPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
        · by_cases he34_35 : i<2240
          · have h := inPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases he35_36 : i<2304
            · have h := inPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := inPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
      · by_cases he37_40 : i<2560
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
        · by_cases he40_41 : i<2624
          · have h := inPg40 ⟨i-2560,by omega⟩
            rw [show 2560+(i-2560)=i by omega] at h
            exact h
          · by_cases he41_42 : i<2688
            · have h := inPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
            · have h := inPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5497, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2742) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5497, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 151229421409610453 275072557368289962 180220034079723918 119845322528041687) (.w4 111261258878355454 120826761212268954 74247419761858926 385273665491634458)) (.seq (.w4 385555067730203022 232856155584795650 178671921730884698 385449376986633278) (.w4 264381438650681693 264416000206769234 264380171526023881 195988718741686754))) (.seq (.seq (.w4 182049539843889626 74247419791742014 158130325786398162 289543965228995586) (.w4 384567371065788598 178387663522174574 118857325240718294 385273665524664382)) (.seq (.w4 229052588190929294 335565093822993578 174727123304253026 59462969913711766) (.w4 65794777996002678 36522424112195654 285069746373465826 120125581950128382)))) (.seq (.seq (.seq (.w4 71426523867196006 289569776808298482 158260184003055914 231166124337474154) (.w4 150249004964452866 151508422539154390 183316142882493534 120831528377323734)) (.seq (.w4 124484574403433262 180219179593568622 384606051610593398 64111258414155597) (.w4 286091137022498010 196260388174110749 286060457793235286 46233873435920038))) (.seq (.seq (.w4 493253402756258 40322529511931910 158268924300690550 169947507389567186) (.w4 384576944761803566 231168473955766650 275076259303064590 196299292145684878)) (.seq (.w4 229055714853464685 208056856306586794 185286549277317598 246224365763338271) (.seq (.w4 196264391191234838 157277023368585246 178812431582566914 182330971875381358) (.w4 74242712447554650 158130325786398162 180226120048511094 210162245065578862)))))) (.seq (.seq (.seq (.seq (.w4 153056818353082562 119422736277507090 72130086754782254 73962388603340782) (.w4 275505356925896746 196264408341874970 385555153341328050 182049539818591190)) (.seq (.w4 185427295403316286 151229421409602866 384288924055838346 385273665524664382) (.w4 385591213983601038 113511757266882945 250869381351805126 109711767980674370))) (.seq (.seq (.w4 69597103989394758 73963840176850946 94935843651258410 151509410286086834) (.w4 120826761025623186 35397980497713518 183316559570997622 183456880367703094)) (.seq (.w4 74242824365084818 158126963039605102 211997544720700418 357121920052827670) (.w4 633333794810542 24559437086785538 151088679872430762 119423414791249446)))) (.seq (.seq (.seq (.w4 72131611479968814 73396844366596078 185285527120187502 120826760994165910) (.w4 170790145612913006 35397980497711918 158552482482291438 195985020777340554)) (.seq (.w4 182330868794856538 124494074652202078 385273665477874062 154572603607028906) (.w4 76070916888003018 183316142882493534 180219179490941294 331191039218357418))) (.seq (.seq (.w4 195285018418415578 174727286319029986 45254105793107150 151508422387630490) (.w4 118857436913144926 17815058553179498 180219179490935534 54396647754503338)) (.seq (.w4 83812479372923707 71568584172702126 199923724804361814 195425773056889130) (.seq (.w4 775462843913018 24559445484830738 227221480510522026 158548436768592034) (.w4 170510457314287242 81980130638238454 183316559570997622 183456880367703094))))))) (.seq (.seq (.seq (.seq (.seq (.w4 158122367424860306 186137085969107006 383303266717242370 142081420260873778) (.w4 84796928813893634 111259918847640302 157281799159753382 178672222285405530)) (.seq (.w4 183316142882493534 118858467708048522 275076036146171242 385273665524664382) (.w4 149257786662916494 59012261179370190 229621375049733562 53693166577976582))) (.seq (.seq (.w4 78651626030350 15834915545485674 285069746417763342 381894840594010366) (.w4 71567192603297838 213853695268030642 147990925927977258 182330971875381458)) (.seq (.w4 384287339195339866 17815058478860350 70732323984578986 232854978760741266) (.w4 157282971690016394 156996467405167106 229055087806589638 294891959716222122)))) (.seq (.seq (.seq (.w4 126314393551703814 94376221955397042 234264655537312122 74250791186931034) (.w4 158126963039605102 147990925927977934 182330971875382274 186132318519891034)) (.seq (.w4 158260179956437391 229054890266661890 119389588707284138 384853201085337506) (.w4 71428392156990790 73400765671344114 147990925927977934 120968550718968018))) (.seq (.seq (.w4 94368512543363238 85646257814735674 150099583017224962 317717493663836879) (.w4 135604682570532846 229055719220646862 311074730739569834 317718524441464738)) (.seq (.w4 97323402840574650 118857432807442418 74384338996105478 101123946362769062) (.seq (.w4 186132318765132486 119420056183808839 119560609147456186 219904836030106314) (.w4 150801260661121862 118858373187310550 229053953965494474 94368512543363238)))))) (.seq (.seq (.seq (.seq (.w4 180226016968903482 267618606192497834 182046988585081222 152211404661953598) (.w4 119560316924398914 384011932932704970 101131548725810626 180360543876222662)) (.seq (.w4 182330971875381458 158123221874971738 74385442903362926 11757736398392998) (.w4 13728229501370458 3448268218106262 76066327046286 335740228638550582))) (.seq (.seq (.w4 147991432602386550 182049539818593502 229054890296284222 232854999896100986) (.w4 380244443413812394 152211405543246865 125189343930292578 73959729893805382)) (.seq (.w4 380204831147886634 227227781155588738 149958063855708870 183455939771438038) (.seq (.w4 185286497784501302 158123221874971798 186132318684253550 37371930076947663) (.w4 156998958421311562 150944351556407526 131666167573056834 185286549295403290))))) (.seq (.seq (.seq (.w4 17667083972447538 295341310980854158 234263530135296366 182330868794856538) (.w4 227226746072142942 103236447587602806 365323649818496326 194715158024361729)) (.seq (.w4 2610702358740994 148413361731474390 11787844859920886 178666441246975193) (.w4 354140836001551322 219205340461606990 151223163567152650 332327474495685614))) (.seq (.seq (.w4 332217213041709978 71148334945882 187538430881507406 186130785253663714) (.w4 331966713200050678 144193053752495457 195277317580983822 229483416467476678)) (.seq (.w4 176701682799806362 24005948754433230 151514036053153178 118857436913144926) (.seq (.w4 295341310980850166 198938540817193326 158541860963813342 180220034241991030) (.w4 132789683804349731 37370590081255858 218075334 0))))))))
def a0 : List (Nat × Nat) := [(2032,704099137901067508047509186405323396171188616731277914948256547146023741373513734),(2715,73451135795566392856780939),(2055,626471110239448262789228241053),(1123,133604421230688),(2098,8966198596442681516049),(2739,740493979172090463536581562322530507907214),(2257,5999231252414461426657684962282321889933377678),(2737,601711704437279890281742819393),(2701,4929133141697565873875920273899537),(2355,73449807485859753468895249),(2595,89728021766812368254815932331650981905),(83,23020200859912813460013466573938775182662149840913),(2358,188581485444405767864714276863242936919560425780158468),(2376,41875611000362013500219903662843355153),(1663,819007533416350226845540697872726610242136985187029303723925979914264)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 194575992527723005 147995276863017718 158119107326446898 27802644284509550) (.w4 234263530185889302 183316078597181814 182330868798657590 60031549586773086)) (.seq (.w4 169946240577776042 48065496695646430 157002875391906670 158542943181275470) (.w4 151508422483978382 153338319069581526 198939430124588398 186135445291866426))) (.seq (.seq (.w4 60031549461992450 48071986593465646 35395837260272494 169946197421134106) (.w4 232995221207356626 2608434686790746 227086227475732042 180224483667021470)) (.seq (.w4 151650298199609554 120968550755533302 195977801004163274 186130884060846594) (.w4 199923200868422614 124770892803184150 243269355120826042 372180290140578838)))) (.seq (.seq (.seq (.w4 227086227506267174 183456768679808670 158124222663955518 229053953965494474) (.w4 227120621712380278 81602282858457 334467432134804822 70862405582134870)) (.seq (.w4 321660741790404890 178812431547966382 229054890266660974 27804667081855374) (.w4 331511953632204338 206079178565555370 239750922167064786 382881128207811562))) (.seq (.seq (.w4 109289804455154662 143908464924100590 185285454014123950 27800479362389142) (.w4 331511953665103298 186130884060845058 227226273609356246 26108404268437423)) (.seq (.w4 200768394474225738 335734121221135214 141236033161330806 183455832440903190) (.seq (.w4 151650238067577910 234262374779656558 186135445291860758 113930863499514882) (.w4 245660599633382570 72131632949955630 275499798949988338 178812422895634714)))))) (.seq (.seq (.seq (.seq (.w4 118858467708047470 94932261433448814 186130884060845506 275534416487322582) (.w4 40190360483342673 70158782762132526 183455832395683554 158119107323827262)) (.seq (.w4 157140649512310995 53839135460887362 143343303013499454 227506567488143366) (.w4 151514177776462518 158119107358168206 133071875848474886 35257638001778890))) (.seq (.seq (.w4 234263530215641374 182049535550361974 183456880367703210 291116088663315166) (.w4 101401976737960306 143348074919559174 154320818563908694 185286553590373598)) (.seq (.w4 133071875965391246 114072439537080686 180219153683125698 178671921730884698) (.w4 39095049504363582 12462300790194537 108581989619273882 101404695495512434)))) (.seq (.seq (.seq (.w4 144192602780534782 185427295474749434 229054323329667334 170649884871297674) (.w4 322049501778350838 76310883140210 158550472271405962 39061596044070930)) (.seq (.w4 17667178458716762 2608224143085966 133075702784656362 114074724646325614) (.w4 331511953665103298 186130884060845058 141235668224250838 211495114152539))) (.seq (.seq (.w4 207235953756940738 148413361712732230 50038998628532298 178667433541572322) (.w4 17668119089582290 35254820315795854 141234130712727918 229059275399830018)) (.seq (.w4 180220034241991030 230459662503156315 157138613555630894 212587070823934594) (.seq (.w4 100277713255860986 113930310492948478 35261984477350174 94935843440361546) (.w4 195981262674267846 331511953665098518 17671567920270702 180222288928904150))))))) (.seq (.seq (.seq (.seq (.seq (.w4 183316142882493534 229053889570870418 109679805817361578 212168616384859730) (.w4 186132318547020966 68609909108214046 152212204516222758 119559844503424014)) (.seq (.w4 73962220974180354 21187479889578026 224553597254176930 262264315997257862) (.w4 147990925943572766 151650302494838994 154602392471932210 195981528990295246))) (.seq (.seq (.w4 186130884060846594 148976230083793878 169941593225626086 5036637439988462) (.w4 296187982055811089 172760534745416366 141937886743273699 157560413724417954)) (.seq (.w4 192921566516419118 106476605340978097 71990796684560938 143627007195154414) (.w4 192885540407807978 158545614741638814 71147398481647022 154320831447893982)))) (.seq (.seq (.seq (.w4 20197060391011442 227221811244367878 185145665803588558 121109223844811922) (.w4 183317727738403182 182330868798657590 35259566244697182 114074677260096875)) (.seq (.w4 180219063335982510 195981778103112846 182330868794856538 229054323348673630) (.w4 55530853226353834 147992893052365494 17104181263668394 210231835332379626))) (.seq (.seq (.w4 99855427887898853 227508564600759322 152493692260126406 74105277791146186) (.w4 35259566244696202 192883624886210702 180224470778445966 182049535600694722)) (.seq (.w4 183456880367703210 71430956437903683 325213731892038422 172619106073913629) (.seq (.w4 149957501390192775 143908404829661887 384992237981735914 252413671207014806) (.w4 101265418207036510 195278077728203802 210196049541006362 94934378857695210)))))) (.seq (.seq (.seq (.seq (.w4 5000731534102698 151227085007425746 154602392471932274 234263530277250254) (.w4 178671921730884698 17104151228912702 103758866867884430 71427030658783014)) (.seq (.w4 157559000695376926 180219810734349318 151228090029511690 183317727738400934) (.w4 182330868798657590 35259566244697182 196683086216464903 79168013529058222))) (.seq (.seq (.w4 71567192597662658 110837156743810078 185145670098162046 74105277791147158) (.w4 182049535565041962 157701954361824214 227187937808552962 77904163461076922)) (.seq (.w4 182330971875385210 229053958258496602 208543273220114438 90852012494494009) (.seq (.w4 72131207728012494 31881828047718594 157699111070009574 39345046635614394) (.w4 151228090029644546 180224470778447930 182049535600694722 183456880367703210))))) (.seq (.seq (.seq (.w4 71284613757210762 212589938733191566 172480481741312162 195981778143874354) (.w4 186130884060846594 75967403856854 40321296878732406 157419422950528923)) (.seq (.w4 147991956886989434 229054890266661890 183317727738401166 182330868798657590) (.w4 158687241303299166 211494964494338 101267302817563770 279862454085196014))) (.seq (.seq (.w4 376132566396245426 147990732692199270 183316142882493534 229053958264917298) (.w4 180220034080643586 382460083153896050 157422893253071082 382600190163755742)) (.seq (.w4 120271812584613818 380912499850414066 59885397212866590 52706578106090642) (.seq (.w4 633655873045794 40743505026547726 147986695256343682 151650208003854546) (.w4 158123221977599282 187537249674528826 380946026444297430 0))))))))
def a1 : List (Nat × Nat) := [(2358,1550071951092498305430458657317623081212190727),(1957,4929214856017762327277228029730874),(277,189213114439102374981606624720064425893892),(2355,8966040935821107273745),(1595,73449696868463849279422603),(2104,86069480269372170540830261080714616837),(2310,11952974975843205291549088508586374254470685180696169204154384),(33,53337565431343610888979515811375063045),(2735,309519165554633729821892648965),(35,4929133132025458002864084739137541),(641,435603471423301063223058299457157579776029),(2267,27118569250171884099869463226090822674460755877612375003889680),(2706,16121087021746766760722191557108909927131207431871367412424708)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 380946696484760137 35255262981334549 219173606022383594 210754403867624118) (.w4 224553597228886442 59612477823980978 260725055548358662 90287937106019894)) (.seq (.w4 158261481411255042 229053889539412178 331511871911563466 183317727738401794) (.w4 182330868798657590 35259566244697182 380941349224912082 120688544577556485))) (.seq (.seq (.w4 183457275603390142 194259067835192382 634721053115650 219622089714499598) (.w4 152349407049879754 201466855251969994 151506412537059642 229053958228349142)) (.seq (.w4 180224470778447930 182049535600694722 183456880367703210 380910691774567606) (.w4 187537528672299062 358777798489739678 260757061784372258 114075815339562721)))) (.seq (.seq (.seq (.w4 101827634019504326 195421959154895498 152493696473958918 74105277791146186) (.w4 195982452549161258 186130884060846594 148976230083793878 158687211247043046)) (.seq (.w4 206075021224116366 151085175046997962 224549770203702298 151227084945558154) (.w4 154602392471932274 234263530277250254 178671921730884698 17104151228912702))) (.seq (.seq (.w4 71595312091534 129981126172442766 79027877264302094 135181928897644578) (.w4 121110108647132942 110837155721613574 157701164024013674 102813530603586438)) (.seq (.w4 158545614758288742 70863496530171310 326301002914400202 185145811832476622) (.seq (.w4 158123221977601174 331511871911563466 182049535565042690 183456880367703210) (.w4 70164339464968506 227230409675052638 4996183021521414 151229421407775306)))))) (.seq (.seq (.seq (.seq (.w4 195982452549161258 186130884060846594 17105203494851542 229871128291905934) (.w4 71427756529489618 224550723859719194 157419676411955850 150238074151174938)) (.seq (.w4 118857355154893386 121109223819383022 331511871911565678 183317727738401794) (.w4 182330868798657590 133075701919487070 26389131764247138 121110173030749142))) (.seq (.seq (.w4 234264539735462186 186130828410294638 229054323446421895 205554597539321002) (.w4 384392021477756442 320398699836147614 240876783460490094 90285282882295406)) (.seq (.w4 178391056535324046 152492695870706650 195979454422257866 158119068745012182) (.seq (.w4 183316134305006626 5003115231122526 121111758057574766 229055762312663338) (.w4 239896915813700778 222056594342574 326301093002543106 149819894700901358))))) (.seq (.seq (.seq (.w4 178388419548224190 118857436881163226 178672222285400122 37229891081017734) (.w4 183456910435620274 156992820943328318 154603826995866186 186132318577042638)) (.seq (.w4 229478193822866111 40181800613511190 144752524928918791 229373911874212250) (.w4 45115949529114641 186557408804412066 358810963191596494 70375187087378))) (.seq (.seq (.w4 40181783471391878 229333899824014394 71568683107029226 16397053710637758) (.w4 151509363136861618 183316142882493534 158123221874970838 227225354530656422)) (.seq (.w4 234269173842641038 180224470778449266 272934953033210222 222464421341138) (.seq (.w4 186126554600636418 152349779846730014 332081818485729230 187543649290098174) (.w4 262128414811165886 25545265077627218 151649159900889402 67208529974366494))))))) (.seq (.seq (.seq (.seq (.seq (.w4 383726038368327522 186553264033700054 147990311584340430 154041757434582186) (.w4 157140602113263479 78463793574518962 194574149832083442 51723043499738998)) (.seq (.w4 20055824420766990 156857975938547810 35402829194789362 151508422539154382) (.w4 81981848408101078 87472899673495942 201466855041730506 178671797178013122))) (.seq (.seq (.w4 227224302220416062 234269173842641038 180224470778449266 211569675783706990) (.w4 131663727948536286 132793171291707871 195423780109100090 158542943181280766)) (.seq (.w4 151504058897471966 331511871955341710 183317727738403182 183456880367703094) (.w4 186130828410294638 78324102044038 326309579857798118 149961250764948514)))) (.seq (.seq (.seq (.w4 318313514684319722 206111196529500325 318282634093072082 151509358857486802) (.w4 183316142882493534 331511871955341526 380910803487889774 5001010593732998)) (.seq (.w4 35400303884965034 157697302889141759 9082355014245462 298192168672887910) (.w4 229478434170017305 40190987772821506 81984214935347482 35400303864514538))) (.seq (.seq (.w4 109566786905905466 156995337939519486 5000757338384970 234263530293893358) (.w4 182330868794856538 151224692648776798 180224470778449266 195247180856236398)) (.seq (.w4 298156979762962126 227232372360153510 118858854291671478 74105277791146186) (.seq (.w4 195981529131192618 178671797178014210 380910803440571454 5003196839040002) (.w4 383302679225734655 84767715534511910 383345431329310718 31314333868563173)))))) (.seq (.seq (.seq (.seq (.w4 113790672561050006 23964031093375442 321385090889482242 113792549361490798) (.w4 204707210290335998 83671754884321190 147988056825466818 124766285385110666)) (.seq (.w4 37229891081014362 195981791173220666 178671797178014210 180219145045873726) (.w4 185427321215716658 3313409506776210 23996994059181470 186129844511244550))) (.seq (.seq (.w4 174735231085154470 77371864061162 119420331004732710 71989478115706918) (.w4 383301249068763466 280566146613707810 384146782057994554 158261481240990106)) (.seq (.w4 156995170292924558 149962942998194762 183455939741291478 185286497784501302) (.seq (.w4 158122195408327830 74105277791146186 180220034241990954 227227781120043595) (.w4 94405350496471682 111114448329444369 341365368780818486 174726019436580998))))) (.seq (.seq (.seq (.w4 151508422548329706 229053889570870418 380910811947536782 37225514632942594) (.w4 182049535599384002 183456880367703210 229479129996236019 37236015990248690)) (.seq (.w4 178812431556221402 380911692541268182 41729444854435982 156996742293399511) (.w4 353893715230660014 169945785191835850 121109236726830174 46239255292743978))) (.seq (.seq (.w4 385273704129824666 180220034287997302 114077656935928206 262411006444375762) (.w4 13722341301224846 341646010534007994 121109223819383022 14711618138867770)) (.seq (.w4 4859959711433018 157417962577793238 380910812168393002 182049535565042690) (.seq (.w4 183456880367703210 133497915406324979 188663213822645678 158123221934085214) (.w4 74105277791146186 175737466 0 0))))))))
def a2 : List (Nat × Nat) := [(1431,4929222282751193048427758527430728),(1852,85406103694069129171107717184605118478),(1881,191585238111964298290339706818948465014591102559305868),(641,740496638236596416276318565231665356193934),(2369,240219718047294013475360774142624987449010100644216837),(1711,6510997668793419805469630272094268),(1655,626471111014211513885029523613),(2261,215081553766040876046810864970706882764831),(1993,1551065095679282119061755415035650125014155024916418002960),(808,12907284502745973736829238723762948234797642992998432054173716),(2706,8966040935821107273773),(670,1094484672225042571),(2549,85407827862312870292072467707885518879),(1340,1732276548061958844256088444046405701275762634855558099296272630669328)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 157417962503345393 380910812168393002 332885102977684650 367396444033582942) (.w4 34129148288641650 4862162963468490 186693120161317902 149122580937904938)) (.seq (.w4 382460083141181858 120267324324644238 202040026936711902 36532590378942770) (.w4 385273704129828082 46243215090456690 178671685351833738 182331014792025050))) (.seq (.seq (.w4 158125558337179862 94374602881697850 180220034287997302 124772610992738446) (.w4 292391750783668634 319236732043596802 228631436516593654 331511872008947994)) (.seq (.w4 186136952825383546 319131297119179778 227898918104797482 172900842926444774) (.w4 210755533604331462 281690758153705186 73538385240856570 315186396504983534)))) (.seq (.seq (.seq (.w4 158261481328809410 151509359034305334 183316142882493534 151227256775576882) (.w4 154602392471932274 186136952825390286 40180937463895042 72183416030350)) (.seq (.w4 186688713441126358 216107256246381206 158544811713433830 178676199489340402) (.w4 118857436884440026 157277023159916910 227221811185389710 323385244130546030))) (.seq (.seq (.w4 195278103620293013 70159800527432290 183456768675874794 229055912500073534) (.w4 154602392405872878 264838268591613134 215965019639318577 323348985987402770)) (.seq (.w4 185427295479211066 229053958264917298 94374602881697850 12601505268175222) (.seq (.w4 195987902553982070 183319501588994522 182330868798657590 128989255232099422) (.w4 185287494148360246 94371476112217238 182049535565042690 183456880367703210)))))) (.seq (.seq (.seq (.seq (.w4 315043322385303607 130255790511691222 178388999266044826 185145811836670938) (.w4 205165753891755158 158689118248573825 119984848620427262 73962092249679874)) (.seq (.w4 150660467009327466 150942023708119426 213718610151810110 101969140150503402) (.w4 147990260342786914 151227256744251602 229060379237748082 3453568525078902))) (.seq (.seq (.w4 71594976018790 37230745981102038 73933317123807546 195987902630267986) (.w4 178675164473268698 183316142882493534 180220034287997302 195979458717065335)) (.seq (.w4 182049539850834902 266743676069024830 41167542861633382 370913657003376658) (.w4 39618833517970566 156859427671576834 238904568769615586 178668648908658622)))) (.seq (.seq (.seq (.w4 121109223782813906 385273704132450670 232854978498862438 380910812168393002) (.w4 195416500251067338 183456910435623030 323385244130546750 206114890036486301)) (.seq (.w4 96624843620814506 323346580758138886 185145618468639086 74103113228162194) (.w4 100987229091203706 195424952817357178 183456910435623030 157284260176532542))) (.seq (.seq (.w4 97782869913840202 132086971161583773 96621076983910654 120263149771889286) (.w4 202030908721137646 100987228966953826 358817332800590202 147990925927977934)) (.seq (.w4 229053958264917298 94374602881697850 195419502641746294 183316258846613622) (.seq (.w4 369614812891518046 158681627816958886 40754822265372690 156853049647891578) (.w4 238910538841003746 78464820083627726 202030908721137646 178812431582569314))))))) (.seq (.seq (.seq (.seq (.seq (.w4 158122195408195694 74105277791146186 182052864164170362 150946520562078810) (.w4 157417962611083994 157284260176533978 102004994564500042 158689118239926537)) (.seq (.w4 211125906505830 40181783471521794 280425735561741414 323349170599563270) (.w4 100987228970879254 147990921683472762 229055916795171026 331511871983391118))) (.seq (.seq (.w4 195419502641746294 183316258846613622 97746792185009246 70868676495575891) (.w4 113650360319545730 383161203064769710 97746792110167490 151509358947800498)) (.seq (.w4 183316142882493534 186136952825385358 232857107907187714 78468127131636102) (.w4 202030861476498474 156998631898684246 178389321319121362 183455832395813846)))) (.seq (.seq (.seq (.w4 118858403280786486 74105277791146382 157277023321395498 228668734084295242) (.w4 158404851559238529 39765609832842122 151228090029642890 187540303522338759)) (.seq (.w4 211125707669606 214133319078717742 235671214262387730 238906677775241578) (.w4 104081641216090882 120263952762079434 73537521723050166 178671685634954862))) (.seq (.seq (.w4 151509410352927706 152492695902688350 74105277791146382 264800464424866090) (.w4 158260171237822638 157281249407085254 180221331285682762 186693120102077610)) (.seq (.w4 47085810563350782 157701189717006962 99578539766521302 85080598671333090) (.seq (.w4 213852991113992838 99997655641034582 180363026445830326 185145811835753566) (.w4 151227256775576882 154602392471932274 150245349888173262 385273704089850226)))))) (.seq (.seq (.seq (.seq (.w4 380910812076511610 156993710002872438 186130828352358678 187540303522336091) (.w4 211125707669606 147986699551713582 196683390999631567 39762938252562814)) (.seq (.w4 133495797718783694 85080598707904426 178672767963564406 182331014795301894) (.w4 158122195439785098 74105277791146186 264800464424866090 158260171237822638))) (.seq (.seq (.w4 157281249407085254 34135818372852298 180224079868662126 71568193325831338) (.w4 90145523540659546 274931656458966486 180220034099646826 150665140076090374)) (.seq (.w4 196683390999633543 79591862204699006 150665140076087550 63833415713788034) (.seq (.w4 220614819975074046 65768399553500162 311101706275066110 156999722884600218) (.w4 87892767017706123 274971367753195142 170511067087700077 274931897027724422))))) (.seq (.seq (.seq (.w4 197956771584348390 280425735561748490 72130155497326858 119699834522372282) (.w4 97322393508842618 156993709901940722 178675967559141654 182331014795300974)) (.seq (.w4 158122195439654030 74105277791146186 264800464424866090 158260171237822638) (.w4 157281249407085254 180221331285682762 219909125859021994 218919342901102882))) (.seq (.seq (.w4 367366711012692950 4895143882987634 96477749525809753 240733679375288514) (.w4 157701142527805906 148975427017048970 111821935865598138 240771256190570878)) (.seq (.w4 105065012635569993 158406809949506742 226521800156319590 157561410236909570) (.seq (.w4 206539348783468694 148550938034505890 34278686032992954 381897524930482586) (.w4 79308153913151414 180360548249701070 185427295405020298 355699322))))))))
def a3 : List (Nat × Nat) := [(1340,85407827862312870292072473205376548895),(2716,384633435147510106166843054559879447670300975311224842),(2610,1272644374136550122030937358350),(2239,601700823440825066769160953921),(2267,27118569250171884099880353092843196323011177941879930055032848),(1881,73449807499370552351531073),(525,601700823477705042468430503994),(2549,601700823477705045217209573434),(2077,73449807346246510786773024),(1624,8966040935821107273761),(1521,25311947108776994175119712535938199453149199215312021294940185),(2264,73449807422809358685708347),(1555,754968197124927607748879172892162272122028288268634619972342526509072),(34,699644143005869781988986874090619794571280),(2713,6156022733817085693698236969653199717803061184605566478593475466191527734170737567684231401837511183562719248045620071325325021294092304)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 157140086816975461 157426638345798438 157283066171560126 154603826846706250) (.w4 118857462653981698 71594985325366 195415117263995018 183456910435623778)) (.seq (.w4 331514131212211262 186132318550430094 105037006251166486 31318925291625942) (.w4 34278686114517178 204850606493340058 77907874295517546 78464918720550846))) (.seq (.seq (.w4 79731015176882162 185004932610069454 218925244290372750 385273704089850226) (.w4 292386717076230522 121106870384791926 152493683743199530 71594984279346)) (.seq (.w4 195415117263995018 183456910435623778 331514131212211262 186132318550430094) (.w4 158541826656207671 208082895677757994 141377333328290610 78323588512943954)))) (.seq (.seq (.seq (.w4 71594984277998 185004932582277258 36529459350410386 183456910435620274) (.w4 28363399531403342 232854978763624850 228636972767711422 121106870384791926)) (.seq (.w4 151232548201107754 229053889545441518 353849379517306026 242145534027957538) (.w4 31881711889490222 214136896928416886 150944368690270618 82969536346003226))) (.seq (.seq (.w4 104079021345153906 71430801615692594 73537732224946006 4861608842168306) (.w4 318706005976750158 385273704089850226 150807325011415418 147990925927977934)) (.seq (.w4 182049539845463262 185286549325026366 151227256775576882 154602392471932274) (.seq (.w4 380910811947541710 150245349968123050 12007598122410102 158548380789182694) (.w4 151508422717675954 156997468030308750 12596110607848450 12319063665453347)))))) (.seq (.seq (.seq (.seq (.w4 216104606182345622 217794005708245714 34978104283699534 148841200577741810) (.w4 76959374704998 28364361375748466 319127084718426094 147990273285368482)) (.seq (.w4 118858467707785426 121109223819383022 331511871911565678 157000749596086646) (.w4 183320304718783230 183456880367703094 180221331285676206 72412162200671402))) (.seq (.seq (.w4 213149320641841318 157558588267366386 150942023894633146 121109223819383022) (.w4 94374602881697850 318706023416140142 157137990795859034 27103616730071802)) (.seq (.w4 178673218913774278 157279707580535902 96656970006997578 89581788670003689) (.w4 97326477992331446 232185045327219194 231585914420529641 124872071436765682)))) (.seq (.seq (.seq (.w4 207380333487689958 180358061408718314 31878253560172754 110554135530511038) (.w4 358816374953675862 71567407356387194 381754463785654022 25403934864642418)) (.seq (.w4 318706023416146630 228636972767714662 74109912094542458 151232548177251698) (.w4 183455939771306966 118858403280786486 158123221937625454 124908092297880783))) (.seq (.seq (.w4 180361450293627614 135322072806953126 181625540774661618 204423956252562438) (.w4 183459955592727690 229055856663008310 110131167144907946 776098503887583)) (.seq (.w4 289009266335745718 92537726863088518 97188863070900606 153055005837821934) (.seq (.w4 158261459850305106 110129341781975002 185145811805604474 158542268978892082) (.w4 72840461477941614 235669711074166950 74100682279029222 195559269326065010))))))) (.seq (.seq (.seq (.seq (.seq (.w4 183456871784719566 152492837637526590 206572948407128462 343756119493776813) (.w4 182331014795297526 180219192265873774 55532546625807915 343893489781380006)) (.seq (.w4 206114885746754958 151509358884494178 151650293902152798 36103991204321646) (.w4 180220034080903534 343754212409908067 158124068046177014 376121223514465835))) (.seq (.seq (.w4 270576679733231622 343763064243032478 36106692840720342 235670888005439862) (.w4 149254827344728426 138138236640501774 72834044761279926 195559393807897606)) (.seq (.w4 182331014823748814 156997506586448986 121109137920037890 235702370096716142) (.w4 47087085981476301 158404692592101326 231591450794723814 78324524976901474)))) (.seq (.seq (.seq (.w4 143627007127128062 195277712740650686 183455939618088494 121109137818195006) (.w4 158545571701922158 45107929776886786 290271076217849282 48770193663137750)) (.seq (.w4 172482550683895734 51869128511390978 358680658178540862 70375235717018) (.w4 270576679907824854 69458655813374366 68610257016161338 38076854504597842))) (.seq (.seq (.w4 16682179385430402 86485808813774574 69461748089423854 88176608658919710) (.w4 198371996159383134 153343885418499206 180500628694565890 331513121819267282)) (.seq (.w4 150805813138494518 180219145022670186 109284921120985210 124911682915864242) (.seq (.w4 182330241702104554 235667108353348614 234720626512170290 384431044364927333) (.w4 50033940536828846 112943988345870050 195418544720908486 215970315403071890)))))) (.seq (.seq (.seq (.seq (.w4 94367846948216042 73679410414686374 74105479608470222 118857325240587214) (.w4 182054058165213550 150805813137445982 180219145022670186 158653526892287146)) (.seq (.w4 376826152132225234 157697453258245182 157560289133399762 315469937313388702) (.w4 71426472306608930 112663690277623218 94367846945860258 157278938714671170))) (.seq (.seq (.w4 292805201395778310 151509358822885334 331513121891356886 183316142883804214) (.w4 16963705672896702 156997493875609898 124875619180024834 97609782625504754)) (.seq (.w4 94367846948212390 180360591179450434 158123221874971710 273141960833174894) (.seq (.w4 206116122657367205 143630799725730106 182331014820596502 158124248474783958) (.w4 26538785494444707 71990285707974970 343898012272365570 229055826599284946))))) (.seq (.seq (.seq (.w4 36103742198055394 180220034080903534 198933249698997807 268463607574763234) (.w4 71989409378013178 119422603001924642 125189807995818238 178677960351878470)) (.seq (.w4 182331014795301894 158123221874970838 186132318521856190 215409813533664815) (.w4 149961864803587486 109258563870065666 94935817617477562 229055921090272718))) (.seq (.seq (.w4 24143850740618410 25121845877342214 363319527933155074 158691381536818806) (.w4 26536075515068418 82128517317072406 36099245540316594 16965148879298130)) (.seq (.w4 158542269057929514 229054890266661850 182054058165211534 156998262625080414) (.seq (.w4 68440796882605058 61152017154113538 158404829949930070 231592348479457766) (.w4 8696281633066 0 0 0))))))))
def a4 : List (Nat × Nat) := [(1649,6654038442389316313646625609135803848626417507247012740727914073810010128),(887,143871470702081848601378972),(1473,49510999757446989410975341177048756443490563621004),(2355,1094487418923475009),(2038,23021338332687370284236748252124870622422089474188),(2049,343041848723140275044240045615154961023121),(695,49695984464733916517440093000871179769697851785355),(1467,12655912251574209679512336901681297621014485669954851275251728),(2728,89395511938818343313788048233780731921),(2443,343045006045246266224451216842060573433873),(2581,699660924509390857160224597098311677354001),(1674,623995229607380587390249844875),(2024,61674152881407183444217585102192513244649967777746078655999032339172866812517601266360336)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 384007036691355425 152212406349143970 119420369621683334 224271572305778402) (.w4 135181710020647230 97603679483268430 141373004037687278 131666034374545354)) (.seq (.w4 178670920946618430 229053889539281922 110413260596908430 182049621590611382) (.w4 142256010719859806 141936744324864325 71426459398245406 263393175222553302))) (.seq (.seq (.w4 180216623817100970 158123221977599282 182049621590611382 142220826347770974) (.w4 151512842037927231 158264131264647382 200307618693059754 90286622867263414)) (.seq (.w4 78746711586576822 182330971875382274 245624334074713178 71428366408554162) (.w4 77759869718431746 141940029996731602 121106840032316962 26671890880729210)))) (.seq (.seq (.seq (.w4 112663806351316706 185004881112930106 152496058802967698 110413260596908430) (.w4 183456871920113078 142220061844509758 180220034178552182 68892922576541927)) (.seq (.w4 210050944065413326 157701142478784202 231592580363913702 99576336487092522) (.w4 28086063625375914 99539310748176506 153198994622319242 154603826861775286))) (.seq (.seq (.w4 158406333170125286 204566648892100634 141373867341846202 71426472282753202) (.w4 224268518543395874 195414481715532150 185286549295403990 152496058802966742)) (.seq (.w4 195558109615034766 182331014823748814 186129668561769562 88179854501319682) (.seq (.w4 212168698106548522 141373059953923766 109566314453600254 209212386177648626) (.w4 112812047012403010 235669625195532234 185003944767328446 195561730239698066)))))) (.seq (.seq (.seq (.seq (.w4 182331014823748814 186130828201759834 9506611857889835 37658636214404774) (.w4 70375187087370 51863355792757122 157134967175841214 292809131290854714)) (.seq (.w4 158404718231618810 385558958826529866 152213123618638994 219907155389648950) (.w4 223989959959452586 78464699680753702 73537848159046422 97603627936974846))) (.seq (.seq (.w4 132090454411119310 178671685481598054 185004052113200090 229053889539413138) (.w4 331513121825296622 183316142883804214 74386868765790574 157844242310040186)) (.seq (.w4 132122817072536106 203577925809809329 214561067941040514 28505631517902614) (.w4 158262292947996370 73401620393693318 147990921535097622 195561730239697106)))) (.seq (.seq (.seq (.w4 182331014823748814 232854978620101722 234262349081282626 132086971134444906) (.w4 16963396609315206 186130828201759118 349668060420278563 203587838594327470)) (.seq (.w4 293796793404950154 151649159920424914 48771220024662382 71567526490637274) (.w4 268043104388192362 182330868749638050 186132318581757070 158260364456140227))) (.seq (.seq (.w4 153055663007534446 268040836611776670 118857432614768774 182054058165213550) (.w4 157421935379944542 157277023081929178 158547972702018050 180219144890814586)) (.seq (.w4 125189807786890410 158123221840889838 34731006246458430 206114722532761757) (.seq (.w4 294217549949242690 119560316847588314 178671685414750190 151509410352927706) (.w4 229053889567986782 231166115806908654 94366756049326458 235669741274993014))))))) (.seq (.seq (.seq (.seq (.seq (.w4 180220034056262042 381754498270398755 178668751941212462 158125558396294238) (.w4 157277023229514106 158547972702018050 82301746194747050 113370010786797281)) (.seq (.w4 183455939769863314 151650238067577910 157419671908718958 226839327118793178) (.w4 119701058630915453 282112966258264050 380626485206655134 151649267403130806))) (.seq (.seq (.w4 268043524482633966 154611746879246034 132086971313359138 157278947227273850) (.w4 157844242380429738 178812431582566954 158125558337179758 183456871920113078)) (.seq (.w4 180219145045742654 135321346909770922 147988782641253418 270569915492894759) (.w4 55947852636295582 63973200919043595 633656160747894 15692962266415106)))) (.seq (.seq (.seq (.w4 270573033664486566 147987468374184874 55944253325775130 176837256727988182) (.w4 158689775369261998 493206149732834 55945305787664230 258085304269079554)) (.seq (.w4 295906962457825273 153194519340715146 110415549846459342 186130884060845506) (.w4 295941352298845142 246823642505351581 200064732887846905 110413264886500490))) (.seq (.seq (.w4 372182381770867135 157702357954405174 207525391704590570 90289345948748062) (.w4 256498150695964594 133773162568550570 78463793395600322 209208460532713494)) (.seq (.w4 185007363561690946 152492695905440910 74101983578362254 110411692939741358) (.seq (.w4 227223816865652954 158541259713088326 102250585134273986 331513121845874986) (.w4 186132318579921974 183456768701961166 138141930244180143 19775801297408246)))))) (.seq (.seq (.seq (.seq (.w4 70937959137850 115345729895077438 78184285533572298 185145811908104950) (.w4 101549032212992398 102954302518268274 158541259713088578 102250585134273986)) (.seq (.w4 331513121845874986 186132318579921974 183456768701961166 146022246044567727) (.w4 141381615528773154 200201317077422242 285773433772640542 59466865360442218))) (.seq (.seq (.w4 357825066329114046 185006959741047198 74101914891654290 15698520206806082) (.w4 102954302662971802 102671096785736050 151649469244838062 157281292392665298)) (.seq (.w4 180221545905720154 183316134431757750 182330860208724334 206112188613465046) (.seq (.w4 195984827504984510 227225470428060162 101545231122895222 178671685482122074) (.w4 158125558367719634 183456871920113078 180219145045742654 102288161724896426))))) (.seq (.seq (.seq (.w4 195416182382335545 198938553983635378 158123196134266418 158541259713088578) (.w4 182049535565042690 182330860208724334 97853853909586902 157417983986698182)) (.seq (.w4 158541259713091134 158125558394328014 183316559462994094 182330868798657590) (.w4 101687638370522206 186127448254647006 16963396529755138 97858827458119018))) (.seq (.seq (.w4 180220034080638934 120549176229335438 144191520449170958 200205925634483758) (.w4 216383890832168366 200344515560932354 331513121891352650 16963396609314990)) (.seq (.w4 180219145022278490 186130884060845506 200380597705577430 70021738752054701) (.seq (.w4 102391352560391738 178390747418923382 331513121891357654 183316142883804214) (.w4 16963396609314990 95259482 0 0))))))))
def a5 : List (Nat × Nat) := [(633,39879659445429189559784276979750273041),(1674,8966040954513946427531),(521,340315933781952900661147100801307165941818),(1922,12698222892164885896154028847837438411156264165380),(1833,125726776027690872974312445401615667158852970112950301),(1753,415989868094994830837382774825),(111,631425893559684536554983833658),(726,40379458761158737292508499752855748637)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 180219144970244493 100843213400020138 156999817450295670 331513121845877290) (.w4 182331014823744682 135322072759243866 185005778806181826 182054058165212306)) (.seq (.w4 235670518615708766 232854978622984566 292774807132771330 151649267379143118) (.w4 186130158187911534 121110885023454210 321381294169954075 223000115859368182))) (.seq (.seq (.w4 271834460953975618 113370336909264270 151508422539022534 158123221977600214) (.w4 195419502503858554 183456910439420982 52425179595772990 50034253740050350)) (.seq (.w4 7957958107268886 156856605968241026 271841539104250014 44825386136441202) (.w4 195420352834510978 78467100619247750 71426459399686934 147990921557117646)))) (.seq (.seq (.seq (.w4 94366751750819122 182054058165209906 70585444774909022 382177479491916186) (.w4 234262349210259834 158124068046182954 176697671411468331 321381083715141634)) (.seq (.w4 378654236056689146 37930280238652850 151649160004568854 34416739165346158) (.w4 321414919341017046 51722983328262093 158404830094761394 256357774104006890))) (.seq (.seq (.w4 195280388401860306 157556668529320878 292805214400481786 185286553587483898) (.w4 70586905036003694 382177479491916186 153054980100657550 94368044391145102)) (.seq (.w4 100845602433206334 331513121894895994 183316142883804214 180220034151420278) (.seq (.w4 15276736975772075 69172490559619218 234965911944497066 205551712449791374) (.w4 193874572719757026 71427034950339926 78324954264307714 266488983336978626)))))) (.seq (.seq (.seq (.seq (.w4 231166042727978710 147990925927977934 118857436911440902 70584396775102830) (.w4 382177479491916186 127299646009184654 275217692713355974 74241904991602730)) (.seq (.w4 157417958288985186 182054058165213658 157279737601791070 149116868791441922) (.w4 80576406331103659 147148214753626866 274514743904111758 193874302141406178))) (.seq (.seq (.w4 71427034944310614 78328463252588546 154604917772454082 16255667599509830) (.w4 178389317223518354 180501332982830038 148975285234502962 158264951537731542)) (.seq (.w4 80011686786312814 147567141417453838 275217692713355974 74241904991602730) (.w4 157417958288985186 182054058165213658 157279737601791070 73576021916719618)))) (.seq (.seq (.seq (.w4 195416676459682945 116605409433815082 152496058864833678 183456871920113078) (.w4 158542934729102398 157426543856522378 235672073370540506 116641019038078122)) (.seq (.w4 133494316220225249 271839254181644794 148831261897982762 195418673502298242) (.w4 275215120052589990 78745684967758678 70583408857647830 100843240269615514))) (.seq (.seq (.w4 157417760604891758 178391915680305526 180218870163641302 195559565678808370) (.w4 183456871784719566 235667190016971838 94930874085317123 90286794871966347)) (.seq (.w4 152493898514105078 110270079278190990 81982484134040578 74246174246901186) (.seq (.w4 182054058165213738 118858403280786526 185286562212551022 330068678144364250) (.w4 120972257309033202 158123196186431194 227226174724182390 81981826931952266))))))) (.seq (.seq (.seq (.seq (.seq (.w4 185428631078111294 209489935480853650 195561932095165390 183317727738406094) (.w4 182330868798657590 17952199935235166 152214669761250298 121110503763286002)) (.seq (.w4 158404761190336990 145458295363667510 200065188170112550 180503763911377342) (.w4 227226174724182390 118855074587675274 72837304721021294 209489935541799094))) (.seq (.seq (.w4 132226518981481422 110274206696933358 195987069512391210 186130884060846594) (.w4 132263653341598678 154602512592475841 181209487132137010 317295341338039982)) (.seq (.w4 148976135666865586 227226174724182390 118855074587675274 72837304721021294) (.w4 116322177752434870 79170281266022386 209209607253854558 331513121897516094)))) (.seq (.seq (.seq (.w4 182049535600694722 183456880367703210 154320775765199051 132229160363165734) (.w4 209209607253856178 234263530212102542 331513121897518038 182331014823744682)) (.seq (.w4 120970980680897626 70019020378673562 235669749860078594 195561124643804898) (.w4 183317727738406094 178671805770568758 330812401340486750 158263388046821362))) (.seq (.seq (.w4 180217719014756726 74241527014299962 185428631078115882 112807060584076434) (.w4 195987069512390458 186130884056521218 381756001464816730 330807158120555707)) (.seq (.w4 195984144670854618 186130884060846594 330844249410966486 265081453893454177) (.seq (.w4 74243571413098114 26535087798656367 227226355257250006 107881175627244711) (.w4 274372395973549746 180501332984139494 60454809849008390 353891490487403514)))))) (.seq (.seq (.seq (.seq (.w4 210622398199959914 45952385570383618 492600598267174 68752369807458310) (.w4 146582928164718474 205555238701175814 130256211345610414 104222275661401866)) (.seq (.w4 72130142551869794 78325057446021106 274798035657754818 178812422969297774) (.w4 152493696601362542 50035611083542726 88885819364682338 112948124692189482))) (.seq (.seq (.w4 94933820469614002 185428631078111294 81981844118770834 178673390622673982) (.w4 331513121845875086 182331014823744682 245624815117210714 120123318414677714)) (.seq (.w4 78322613507002082 358390089764669634 52849042362668546 211129910232358) (.w4 357122160557621250 157133975061725902 202033236651612386 26671517179512818)))) (.seq (.seq (.seq (.w4 178387478909619930 152493696598086618 112524434591652154 330808305015391630) (.w4 112948124692189482 94933820469614002 185428631078111294 81981844118770834)) (.seq (.w4 178673390622673982 182054058165213738 158124162531923038 154603826945529002) (.w4 112947798159205542 157277040387361926 195980317718022198 195561932061612546))) (.seq (.seq (.w4 183456815943197902 185286497784501302 186132318519891094 27241638713201038) (.w4 97185594555828166 110130402601928686 185427295540023670 179093928035160462)) (.seq (.w4 75510380595058098 227227781155591170 183317568752781430 182330868798657590) (.seq (.w4 117026572862198878 283237642160901134 185427295379068334 232856155392906222) (.w4 229053889469159738 178671921730884698 158512703528178750 340240526))))))))
def a6 : List (Nat × Nat) := [(1478,990414600903503638145893802124),(2345,601691452494614912943339593745),(1281,1671717467418942178410360084067497268365139945350055852193651774079040),(844,133604421255307),(1654,133604421673099),(2595,6021531992129439705165452558248500536097120273)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 143632736613509261 153339452963885470 199923673452455238 26952365313953958) (.w4 16262286075570742 179095388338852138 191901417336277090 151649469209315446)) (.seq (.w4 183316228784855406 186130927009338430 324440694735836162 187115020158445670) (.w4 329683499234854122 187819570767407238 186129844666307374 186161786203603570))) (.seq (.seq (.w4 25131625356796841 60025777002878782 186695367439876294 14707559447734138) (.w4 6942173772710122 383023398910494378 265895389930782794 40154971092486074)) (.seq (.w4 37233022133796866 144291877800579274 123927181895339602 124240658673503742) (.w4 500911304809137 126066835740229638 76493013335869577 189542737367078150)))) (.seq (.seq (.seq (.w4 291689321976375593 211117031621926 187679163779580330 118433845866960135) (.w4 144189965671009534 293405745298608098 119032362301197769 40328606890794573)) (.seq (.w4 139440281563497566 124243089781892921 64253413116285749 358538086838240606) (.w4 147986776867538330 192042176433262703 370913657274537299 285638291793347706))) (.seq (.seq (.w4 154039201843578706 21886438433531855 148267082515452154 212689670095573726) (.w4 190353253535388722 86347179136882974 151090543668569394 41735689765065946)) (.seq (.w4 66788457292300306 350367985303357270 151650036085884686 154039498307212282) (.seq (.w4 156713312995313006 353296973715808694 305929723841419766 149256863182555541) (.w4 70753384997874 280987147942175222 245661935417757838 120123318413630498)))))) (.seq (.seq (.seq (.seq (.w4 71427610493521806 279156925004449778 156293041823354602 180642147824768286) (.w4 179937536925570150 154039498309702646 152492150317584522 2327363466758070)) (.seq (.w4 190251166453272914 190208070876210897 180641194289866470 69458711520153842) (.w4 190247700520440166 51589049125635989 264095600015123734 52987675165132622))) (.seq (.seq (.w4 154048187187660162 172062405154246894 213204372358462 297696861020169962) (.w4 173890811351606230 357689049248503682 87893896650492714 86344633205854354)) (.seq (.w4 134342451828428558 156293041823353678 183879135784277070 156012992830181618) (.seq (.w4 156715739577258154 493326403178734 190070709036451686 44412252433785270) (.w4 228773540004701942 355302589378795662 47641248312132826 70383816475938))))) (.seq (.seq (.seq (.w4 55382209626572646 354588108392695518 170227715536136034 172057148081639638) (.w4 156008998486479018 190075244561762230 92260976421406431 327851000778269082)) (.seq (.w4 149254797277473238 278317194420624198 120125899688975394 140106405261806378) (.w4 104219445273890110 71568584160512094 134338049487605494 155026404428155726))) (.seq (.seq (.w4 56235340713890138 350366048304701710 182895270335292370 184019877570483214) (.w4 180079068978943090 150101060534473794 48910823569819758 190075244561764690)) (.seq (.w4 152348333635574047 203295669377761638 120129670490162218 71567192668966206) (.seq (.w4 279156925004454050 180642147684784046 148976118412415218 303646931625246786) (.w4 12567593038319302 37517825684471810 322645238581231898 63685720648679902))))))) (.seq (.seq (.seq (.seq (.seq (.w4 70392698177390 61894011357692282 153899778820350221 24007031152780246) (.w4 302937445913002498 155731264289712010 259027714737381682 69596180631586526)) (.seq (.w4 303646931625385610 203302797737820226 71567192635673942 297737851175243510) (.w4 88036021299643966 155024673560798858 221877364134455566 182892994068942198))) (.seq (.seq (.w4 48911527943148626 156715958806054842 156012765329817666 155310590772581658) (.w4 156008869692772698 213469386099069286 108869022285106293 113930331970411798)) (.seq (.w4 86628663645766146 263110106920720358 65799408071677874 43418904641086162) (.seq (.w4 356136216437654646 214422688312398606 152634434189853014 172057075092493306) (.w4 61858741213270298 2326933869629798 155027104555148242 317970743257928986))))) (.seq (.seq (.seq (.w4 155308553636358602 156434204524222478 268604134517444014 125329123649327194) (.w4 86493780197836782 121392584210057630 16818634762162478 155026198448640146)) (.seq (.w4 179937536924651734 156012756609340406 151227213822628122 313674477808062806) (.w4 313643716978737493 148975890912051266 156008998488966878 66472851566957850))) (.seq (.seq (.w4 353323472462612222 354768724788193122 188946982544675133 289995326635055226) (.w4 51721810841114098 360921291034920146 171493867432912778 2322690407604530)) (.seq (.w4 61864951897727698 172056838843994326 156715954300457098 155278206613397942) (.seq (.w4 189227319370129386 100279590145135375 133070381371165062 171633947703053478) (.w4 155022350007730906 171493850429860350 12042180057432346 179797632666641394)))))) (.seq (.seq (.seq (.seq (.w4 322641214031860506 151655314723640098 380739972302046574 71779690022810) (.w4 349668008869298534 17101097619099862 49611547614422739 349672986770735110)) (.seq (.w4 153201527797416422 75795656870269246 321237172102564302 361906775720140086) (.w4 180642147625277178 48910823593808890 186834210728383666 52987675123853322))) (.seq (.seq (.w4 56229284664780602 55807183806993242 361950902246773074 78321230662802181) (.w4 153194935915325538 75797731096731390 263113456914470822 335026104293855542)) (.seq (.w4 156292681269973138 182892993996981822 179797632631772174 361950902246773074) (.seq (.w4 114211115484650677 182893097222612418 179797632656020562 190075244560847870) (.w4 149121593095268451 360499160419084386 153901823127131018 361916022835709774))))) (.seq (.seq (.seq (.w4 186553238134657306 360645064838288594 350506721215316390 66507729816850770) (.w4 187684223286575114 363744067348435186 176284821999911390 313639894509883670)) (.seq (.w4 66509160025756494 360650596475273226 48910978187334870 350551165689991506) (.w4 36388872108582765 156440818659557994 217517637331128274 128427697766211026))) (.seq (.seq (.w4 153196829974924774 121394117766088686 155030373008869482 149262330586137046) (.w4 152635391896655142 148975332435760086 172343751407632450 126180424879509842)) (.seq (.w4 36391890510389970 142501481154683462 235953037339201666 123360327845748178) (.seq (.w4 71428349233531142 86626563663398898 121392584221722730 179797632657855566) (.w4 126175704678732866 180681017245110582 6402784827209 0))))))))
def a7 : List (Nat × Nat) := [(1303,16309133451),(2585,29319365922905179409203205),(1322,85406428212625205929089075516228616197),(1487,18381205358831536323057317153591508365299469309960046931722250),(2526,5731480734288480518612142504351475260448710670),(1650,210467942336898976823952678919),(2235,866597019969562674096054583361),(178,23097932768330474092431460996818919438),(895,3579443849707690611009381082950611028626513934),(1346,62265657166882299530305674),(1345,5821368506679896366369053819854852),(2084,2854842514803228251348124724662874361564643454),(845,42374132427734160617524721487862513803),(990,1427417854161688927422875087226526510291861533),(882,111234236275872952260100144),(1051,699643644281769370903998060985847956881437),(1364,611615528053167701339468480646),(2635,53337869788816368205328674961636958233),(2547,86070109185024456228126202938081615897),(155,699640819408564913450970815929956803403786),(32,9961593105864873598981),(1511,8634103161024255639690),(2489,23203702653406826746751741446706470675713548853254),(2173,1272679131897854958648538464350),(1607,345764938142016742483503289525385843671069),(2627,12756063879208789407407534975269055682224534393708030772428804),(439,5780803688078790073405284524073020),(1576,23204026044157552778587501595412057351628435726342),(2520,21270224108095972458239572150231465991),(2228,2832506373259401085094473612221176754513346589),(1219,747776236439479440923165016078),(2484,12103521181600755470585734192346780375677658176775436823142412),(2490,2553741613759897560809861719810323587818299399),(1353,20920251299921080818154387208760142458037928730653),(1283,1563334041390712917864713098121649829191171613936696139788),(1490,10871995508027333579019629529407547)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 70392561870729 154045085903946106 209804481678217354 143204506966626289) (.w4 156293033255837130 180640051813886126 154042766751109430 2326019139634542)) (.seq (.w4 190070739155624914 27796853488066998 301681992884757410 172056237576889398) (.w4 22025668185362634 149122237336982374 14712327021076478 99998308462797731))) (.seq (.seq (.w4 297733032345537550 75934049123107610 114077529229952254 180645360394243794) (.w4 65517933094966154 61010931750471502 43700392496924526 12736757729263622)) (.seq (.w4 42582214897631610 52717058132874086 178670899500351906 148975332433531898) (.w4 2326822447023470 350516561156837706 190075244561109794 65806121293747215)))) (.seq (.seq (.seq (.w4 70753205297458 322640763116917774 148975332426327786 303646931625248110) (.w4 65770289415917854 371768939610441558 322616854055823242 13169737955087574)) (.seq (.w4 66779940372678106 86597865581119318 114216935274254266 183034685060490690) (.w4 180079103338943446 183070088614318410 149824142497620949 302659282525162614))) (.seq (.seq (.w4 117026556714224426 75931991820142578 288164747010185134 14707628049110098) (.w4 70384021606078 12596402533765466 12038959034344402 153901823127005298)) (.seq (.w4 152634434227078990 154042440360072186 350511480156000394 313638198282752330) (.seq (.w4 303646931625248110 65794786605443187 183039886264829410 263118581035898070) (.w4 152640923646754882 156008998486479650 303651827888104146 209779071824532762)))))) (.seq (.seq (.seq (.seq (.w4 350511480307263182 303646931625251618 17105418218809067 350551165689997034) (.w4 43137494215886149 49751086533640194 381480337452892450 303646699714452114)) (.seq (.w4 257769077633028910 109425576959086514 178674876633910302 180501324393026554) (.w4 257805160854655330 187392650841236997 300132536171832258 316591155655279386))) (.seq (.seq (.w4 17104219920074314 213750332671070958 178669572492831325 180223620375974978) (.w4 156713368885040423 301534112637063514 301253209049731402 354984333213242658)) (.seq (.w4 70861710107541506 27800423707903338 318424505475733434 22448378917757890) (.seq (.w4 187402417892950034 149960417542742454 170503989013844106 56613401829642998) (.w4 153052020756121166 366139410329314254 57221430858819386 149960417657692878))))) (.seq (.seq (.seq (.w4 172760453145101290 231450103436707419 11369098419568962 295206710858422641) (.w4 239328881415225714 342495477927313426 187116209693467138 353263256938298)) (.seq (.w4 262264316056633666 172765495474068238 179938082374095658 35259287200927954) (.w4 303646630976881126 219199490706409051 45952394418259378 492604852077238))) (.seq (.seq (.w4 12596402504663042 87900488540066030 38777926399627566 176275789435044710) (.w4 306317460678967642 176313473697517926 106195615523736353 150667498094399814)) (.seq (.w4 179656091904836714 134728265534611894 156432765791176686 38777926357295462) (.seq (.w4 202176705677558814 62840532107854154 635408206332174 156570457942982666) (.w4 51722609714464206 357690255911491538 155167850514943686 23296639225889562))))))) (.seq (.seq (.seq (.seq (.seq (.w4 42152280123840598 35259317290599094 75931570802987246 113936345154392358) (.w4 48207917733974334 177264366435108226 151509621023773606 214599331757105590)) (.seq (.w4 99859963235995381 155592799112335710 239326171304494158 24137190080845426) (.w4 156571832374853638 63132216221828530 7811224846796234 155028891207139342))) (.seq (.seq (.w4 68480266684925554 182466825853929078 152490144661967178 75931570961711590) (.w4 48207918003065126 151515547888194478 49612105830044886 133068130755612846)) (.seq (.w4 180219093361430874 322646406793863606 45107929467029082 7810932793607614) (.w4 17104258573337370 180225312591908210 322646406793863606 49612105731343962)))) (.seq (.seq (.seq (.w4 109568264389034207 151086442040072810 292246172865466530 286339317287820034) (.w4 179933490917475446 303645883649037310 17100680865321986 177264581322803310)) (.seq (.w4 100143902605284258 59324087742302202 90850728194542518 150664229412737338) (.w4 39345046542688350 52143855805990558 113927011856221314 322082473207474250))) (.seq (.seq (.w4 237916726232689090 154180059580661982 151227183786824694 121105130710303722) (.w4 155314777153013870 48207917953913858 381474358978352046 187682707254875338)) (.seq (.w4 286295475184542674 263535643821410270 14144570698958646 376121249061076994) (.seq (.w4 182470936418133442 186688800309711178 381474290379330742 187682707254875338) (.w4 342484915538986330 48213380932371842 17100680865589850 154463089464119614)))))) (.seq (.seq (.seq (.seq (.w4 306324409965160414 381505892763899082 339250333529999777 152349858149895334) (.w4 180223620398388218 87900488537049198 352904000347115822 68051306669343590)) (.seq (.w4 11899887987525526 61433685388887402 156290357355810502 27374294079312186) (.w4 219199349260095662 151509315890647846 17104258465075366 75931570961847506))) (.seq (.seq (.w4 58477824446105030 22175983512782650 154189560347426826 359096415581177802) (.w4 57219635403366914 180223620375974206 366841847955368123 155730654462813610)) (.seq (.w4 187678180234170606 359096415439626754 353430994097154 57219635584248106) (.seq (.w4 194288955267524795 322078452929337430 22166895340493622 177264267505238442) (.w4 381478808720451882 180219084886574682 149960447732162998 66358113401013226))))) (.seq (.seq (.seq (.w4 364586195478840486 12843695056556170 172904540730492670 9923391105214014) (.w4 155026966976336610 152498653135311874 329400825644028042 155453139615682886)) (.seq (.w4 156574697357380686 109424640651501238 342346133005732638 176560571728603230) (.w4 35265171181736186 180501290033025226 133494135670509778 342911621354950002))) (.seq (.seq (.w4 303646630976885066 66755185396359902 63975636026720274 303645909311358506) (.w4 174730979970716674 381331499755407131 153625738315238318 69174552206967870)) (.seq (.w4 156716688861759194 270432359225860534 61713407983420574 282957503095703334) (.seq (.w4 179938211109078810 152498652993623038 155027735919267978 54221070808060930) (.w4 199532260048836134 0 0 0))))))))
def a8 : List (Nat × Nat) := [(1490,21270183501186198286217187187027582987),(2641,21270203825686368806533118305979826234),(2124,63307018862930589737415443647157075972),(1300,5172633488169459435336898825371678),(2490,311733046011946119437391594834843253833757),(306,13428906782730623238827204243060128005932414222341),(1831,631415918593498135357950156924),(1353,162609857723026755449675834),(2142,29232854110785495326296531710258677843584484761632),(80,1297379297198339191764907278341),(406,279055967589767685871014812501119865012229),(2710,279055967589767693729290948456987792482314),(2410,4198966399895741873188370257813599),(2606,279055968015720580140071893626772015783946),(325,1182078346846460698652914319457110759770898443),(2428,2157944554103404894715085783775610866687016605304219762717),(454,1489717253786674798346474824277327667950921675361598796456376926445584),(1417,33070154486094004534295508865869287426839024058373)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 54546198661632817 211108420060306 153898528787203994 156721391823036826) (.w4 156578322232183874 188524752773776746 180079107525912670 152498652993753298)) (.seq (.w4 180223620375972994 71849827307033498 117026470876618354 182611557793992298) (.w4 64005834048607522 225683916563752777 156571944242448150 275353950521203186))) (.seq (.seq (.w4 339392973899238146 339536447183982950 345025080464051918 194153182890364274) (.w4 78323472519204134 129411455693031442 71567192591632378 86626563421047202)) (.seq (.w4 75649855374297494 178531063981478030 303646704014136286 314060328965313538) (.w4 116217079968108782 363141644362569 353895540625576854 317866026604210299)))) (.seq (.seq (.seq (.w4 187402391778296166 10067276983904378 41454348044642551 13018237000680122) (.w4 148970698260949258 2218086630622166 29348514508247577 163329254847750030)) (.seq (.w4 163893811126538798 164598159994065470 165441962154463818 166145666776765026) (.w4 166849379989131898 167130747592053286 167412209684124182 167834413559648782))) (.seq (.seq (.w4 168256617435042310 168678821310697982 168960287697736182 169241754084774382) (.w4 169523220471812582 192604155677446622 169804678264722090 160234640682454682)) (.seq (.w4 160092352864653338 159952912223113530 150238121391620882 159671819807822270) (.seq (.w4 150098848590136942 178957502694495190 164879476073899846 160793635000881318) (.w4 190352566326722846 212130874204674 15129295085175206 156715872652955942)))))) (.seq (.seq (.seq (.seq (.w4 208613256514838966 167513610504438518 201893963766892334 182466967902035266) (.w4 313497379011633590 174730666341892382 186693172592317498 25967524783002614)) (.seq (.w4 187684468064452622 14883442512823774 75938249555779457 37933492753338726) (.w4 45106818172126222 12033426771480870 189362675024073058 376128417463730178))) (.seq (.seq (.w4 2186291125490098 185567225415143850 180079077569139670 181908269754291210) (.w4 149965361167536266 303646630976618782 166039684054320086 316449610518959961)) (.seq (.w4 229192002680990230 187819570581800738 5137663541053014 170508739561979918) (.w4 194293168746730210 314060328959935834 180219085037441262 166036106441335222)))) (.seq (.seq (.seq (.w4 230039563026762537 194574248567707358 113368571623184866 254250640731115566) (.w4 71850067786140962 99856303923988462 178531063980296986 95736834461864926)) (.seq (.w4 178674610446731258 108165647215334366 178531063911489038 229159117340742622) (.w4 13027350921285914 154889386564328250 143632599208760774 116885286655168302))) (.seq (.seq (.w4 71426575406796266 135604682528197886 118721823323000570 178530106089345274) (.w4 120968494941803810 148412257899192854 283661138990408962 150099553006851038)) (.seq (.w4 148273964245913286 101687282780146838 113408497811263834 214695788006670709) (.seq (.w4 92403203268253138 77942650712557734 244257691490261817 75368578000693854) (.w4 134758329157619294 70303149531139834 175153145111056674 172900769834667374))))))) (.seq (.seq (.seq (.seq (.seq (.w4 307023587668988222 28077938693312826 23433502853366550 774801401382766) (.w4 367254873160089614 70817611324978 182471705064316522 2608172717248722)) (.seq (.w4 149120635481428274 174593758867460378 9923258023744306 187673838306787342) (.w4 52714489742436550 71676575417634 23297455295895210 2608267208102870))) (.seq (.seq (.w4 149120635481428274 1302533824783414 370781818987282714 155277540717823170) (.w4 27796463696681490 71852812257398526 55247833098162522 174593760061887390)) (.seq (.w4 352056360375090 178666638763556878 180501629310280118 326159208858587346) (.w4 41734066361275358 55279199083109938 380066945502094289 383027874263794006)))) (.seq (.seq (.seq (.w4 14708478683186722 178671642578583554 149116095526408402 23296832640590902) (.w4 336117993695810842 26533786260803230 6122272172609754 155867028344082774)) (.seq (.w4 12321391587172886 12877688832464914 41306699793243410 175575293103505810) (.w4 187814219176678278 180500456809374674 335025670624973010 1477995049985078))) (.seq (.seq (.w4 271985995951441058 154883016970666402 6936689219671322 12039379605849770) (.w4 156156637876650774 10208834817698354 335025670624978762 149111817989850402)) (.seq (.w4 175895942641029426 154891830138307221 205934841903784374 146300310792376062) (.seq (.w4 155871538059347962 27796510820867698 24426859866165498 13018610662834186) (.w4 75735468419718 151650096215301738 2608219963331594 178957670174762290)))))) (.seq (.seq (.seq (.seq (.w4 303646931501650274 131670179030402595 235106743883469018 176701648515438338) (.w4 492591953158246 303646583599726958 148412305171091670 326164929928822858)) (.seq (.w4 14715367596299230 106616955224821902 265224407488598342 282959457140540814) (.w4 109432612147760946 71848667610286066 274238641985097310 187684223379641442))) (.seq (.seq (.w4 238339239625430202 175856819767549546 179938331336967642 182612459733849146) (.w4 2608219990332706 156575917149988146 155867822913028758 307023596146594114)) (.seq (.w4 303645857789576170 336156229392635162 156289790561291934 303649371214387738) (.seq (.w4 270044584992904474 155307510047122769 199214771637653850 270014717631470466) (.w4 35676955451654826 34552129425576270 180496539778614818 154891830107115730))))) (.seq (.seq (.seq (.w4 218741953344119222 274236181075398514 71989417995341450 112663685982653478) (.w4 21045007035075650 178953207725883998 180501629451834366 352300164026530)) (.seq (.w4 48204138437083538 155726337975320918 207243126597550726 322646389503366358) (.w4 151231800854383682 335030141550137466 326164929899598130 12596204945478622))) (.seq (.seq (.w4 35255589292639651 2608267114123598 190075244560065842 212362671457699) (.w4 359098790388372378 2604491928835842 41170990971978730 6696624961295202)) (.seq (.w4 14144377706162735 12885952018715514 370215239524483082 379921040974090382) (.seq (.w4 27806612859715866 98844200185172090 71568073126911902 138981613484705790) (.w4 154324714178811994 39340863321082390 12030278 0))))))))
def a9 : List (Nat × Nat) := [(454,144814847410613539826553567701423994461762219343914122028467331088),(825,3925210218553440056151426726046802274012102685),(2590,9683451997922258408115491905777341525420167897094),(2621,968616508665986428711046878389679428865892922951913938960),(15,1081710018868730041117876170307919052823158788),(189,91278068624320776693456903),(1179,3925210212737499590356121645147466355223822365),(2648,224509946863894595251252500189967712360203792228147205),(36,130271202881923356273541267),(405,70730573095100807267049619),(768,1243019350230218645818754523283),(805,2843626800677847317958971675584352099332399119),(1396,3164323321025653891385540699463685),(553,735076378675332808034501256207066842890256),(2073,47687222397290210713454780259982659176881711054852),(1918,3033245747153421499778707293775022257657184263),(165,4198966390525533294083073135222788),(784,626460229353601821924871462923),(360,85740337690325937143361702479794413572),(2551,1541641412889888966815066655612932),(2699,3044264072413280313135190835701774886180585476),(2630,14363713022348362577240367749425504696503803159685531435122692),(91,22968802853764352839421349995548532852408228861086072134636997176004605311511202505428016676932485152)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 8655383463137637 301675416971969562 180079107479241106 306325316174287058) (.w4 155726333818905294 303646630977409342 8663376592011659 109247890886558834)) (.seq (.w4 246508404694912954 380491859420451170 133498293108019546 156722057651097926) (.w4 14289465729025050 6263241427976578 155867616642409054 148412305170699258))) (.seq (.seq (.w4 149820517708927118 175012394839249778 171770763973694314 21044994025394506) (.w4 1065098487595670 66921072997893402 40321696288933334 9929266468028422)) (.seq (.w4 333346007705780298 50876779367863298 355997480619278990 156149345309762666) (.w4 110411998022013282 776098602881226 1478415837103922 70774632284394)))) (.seq (.seq (.seq (.w4 379928123487359294 21603855169690498 333341270353707290 306315854389126198) (.w4 180219080452940494 175012394839908790 285634972657687427 66921330861478218)) (.seq (.w4 492605160620230 13018623568709082 204151415829233666 313502103329505354) (.w4 322651650808812758 333341287553112962 303646630973346602 112663698867001003))) (.seq (.seq (.w4 21189360885893114 22733857080676602 155872998344164310 23301900674869214) (.w4 178671509405113218 303646626703938554 180224526610142218 2608190049427970)) (.seq (.w4 81847344733059 333337452033936450 247772894764409346 303645746354917718) (.seq (.w4 109432031504602114 274237263246594406 179938331465688678 180223620398650334) (.w4 148979979561538570 64247979031499486 170090821906802538 4159002780206082)))))) (.seq (.seq (.seq (.seq (.w4 23050954486121102 23715076394132585 49756764660105870 355020031928369442) (.w4 170790132726835002 42856053443990318 71977253798514 493326392557926)) (.seq (.w4 148975839369953650 351637387478138954 155307939719090490 228911717566055182) (.w4 55529308074869394 42859231850735206 120970101236501642 6967251153523034))) (.seq (.seq (.w4 13018219820811426 36108930517238118 178953169050609202 149960417543001154) (.w4 313502103618261114 307023596115792010 169946017177473226 172760479057908458)) (.seq (.w4 233137072037991427 13441987100452403 291966471789674658 633333742239946) (.w4 384716423489716918 156579090972214038 148980804192374950 172337815621009482)))) (.seq (.seq (.seq (.w4 303650698451555610 341364277856610999 172337815772795162 303650698451555610) (.w4 282953796372832363 148416591526177462 172337815464781058 303650698451555610)) (.seq (.w4 337138037680345958 7108649909551266 24563431215014150 27796730159899818) (.w4 291970010874973546 176701115726894298 333347296365056358 148412227851845706))) (.seq (.seq (.w4 152919649908756478 172337815630451670 303650698451555610 171919876634776542) (.w4 296086058452456730 155134561337808957 156296022608651194 124770447214191650)) (.seq (.w4 198511221755941214 36531344737112354 16119057518105310 170504315652608218) (.seq (.w4 172337815621013626 313502103484830014 156404467280585978 90850217143632790) (.w4 39340725856050746 155593821180204554 151082838392639846 154891538191950610))))))) (.seq (.seq (.seq (.seq (.seq (.w4 134759484536463582 71426468030123586 243980081988439658 188382460510802238) (.w4 219485844901007662 333063592272274706 169945046524035530 171916045537579746)) (.seq (.w4 151227823711654690 23995743950930454 634725306007926 24699452879078074) (.w4 20196574756275330 27806153020211206 180079103338943446 108022607621755970))) (.seq (.seq (.w4 203157268387399930 178530986790424910 81278118019929078 16824680839876018) (.w4 9752624275067186 39343435920115154 52464513757021498 148274380799548625)) (.seq (.w4 237505311436768646 46802101906118614 172616125060415690 182471640643081210) (.w4 17667814121346118 155271931649266006 156012696609826454 333095697028027674)))) (.seq (.seq (.seq (.w4 191482104032992881 86773751936387066 182612352358353318 277155625979680034) (.w4 156433096425939514 154741841286992194 132789683840425002 156715945891926322)) (.seq (.w4 37366913711285602 151086442145976490 199785783256617122 22448378902421078) (.w4 180079107625390830 153053098911535270 156294240151348586 27807020866409754))) (.seq (.seq (.w4 171912549327246058 308992373865416670 319689940095011350 292242595158102202) (.w4 156290705280926486 373457059367953914 53411103373071566 52285422224082526)) (.seq (.w4 633342319984654 22589039064190122 170091083854709374 180079103332258602) (.seq (.w4 156013014279983306 150805641329054498 37235310550943710 109398459702510334) (.w4 297738392530915166 156017794488144178 114072336529560354 49760865403899602)))))) (.seq (.seq (.seq (.seq (.w4 27802902019903606 337000647077201478 306325943415285266 53420659520509134) (.w4 70585683609182 22589039044001814 170085994473783934 153056547790328618)) (.seq (.w4 177686325511655762 297873510978392254 322116789963789306 225677134796231897) (.w4 119419098348330694 74946099408472058 70867126017533338 179938138209850078))) (.seq (.seq (.w4 191477955107427326 25544071032935758 52565651616760994 148274191746400278) (.w4 335736715313882050 273212450721960150 207526512837333154 190076069131264518)) (.seq (.w4 221386259239218 237494711321821186 114218300971095374 337006161738272270) (.seq (.w4 179938331482329838 156012176757036022 26955809762775842 145599048987807958) (.w4 55946302105260378 86489382361958382 114214804842160726 16825566739763506))))) (.seq (.seq (.seq (.w4 190070533147132406 148412296580502522 172337815630450942 190101985021989654) (.w4 16822895413104945 306324710583239158 192327138851988663 219767448667492394)) (.seq (.w4 372473301504430422 313500192153740470 170372077938344058 182612352358224954) (.w4 171916101358785546 273277840639987998 201296908440246753 154745440642603754))) (.seq (.seq (.w4 84656938766376646 297740492557846522 24136773602449890 211121288717670) (.w4 6544497225957378 322082267027937886 337006161738271918 179938361546969834)) (.seq (.w4 172337815774499838 26955809743115030 337039439094943958 150949282194729357) (.seq (.w4 197112307954557198 148269523365602714 297877089661028346 207521113890032034) (.w4 154886328369482926 16818656218911062 337000470990094838 190101985136678170))))))))
def a10 : List (Nat × Nat) := [(96,1961802340722306886916996816024878194066478382891608907782),(1760,61962871980838125230596113),(2672,5131957243476073965013919112241156),(2010,2821323331226417569849183452204192855236902917),(1450,5731699879289775237462460657864926727927734277),(1280,5111674833872422294589971860955141),(2444,11068528362374430040069),(1551,1188498911459547668782213472409),(384,363986712713923462451741990917),(629,10953115264683471498026784087605272),(1525,5760699550606319274606091309293573),(372,2596448040075770348918481549991941),(767,3249070904709049236504585464985580083897621490927298289669),(2385,23576451770901627901452293),(2318,2843626799846958126135777824850993188981317637),(1262,347121248752426443666830511760364741468165),(2288,5172529494556993862199538061787166),(2349,631411687094613791816875778065),(1941,5172524540680552259859716130349061),(1656,90674048643540112596377605),(1350,57676183277965655476911544461185114318648963451267769152621764359677439737861)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 179656676116731161 179797602592429014 171916101358785546 288305479200641214) (.w4 59325620097749782 90849268099124034 39340876221980674 60306630272950386)) (.seq (.w4 215631156413726 366138490888978454 24700165798566494 233141950990058170) (.w4 170367920261759982 180079103330423534 180506057418543306 171915581682946386))) (.seq (.seq (.w4 70869909023926439 155454973676561822 150944330102154638 71849827400621558) (.w4 172617405263717786 114072336537162746 342911621408564610 171916101358784830)) (.seq (.w4 308991928183727511 39339222664155322 20201887898869874 24136498580489502) (.w4 23719036678111930 326304391802463182 5707116086105018 297740458127730854)))) (.seq (.seq (.seq (.w4 170508666358801814 180079103332258550 151650152136642762 155032653598625982) (.w4 172337815606994450 252840499701584662 178951665787935518 114108727795455046)) (.seq (.w4 90850822619599161 105909351689692254 150664074919613430 183597682215265659) (.w4 179936828186496170 180501401703486430 66358461613708578 372470505658712254))) (.seq (.seq (.w4 100106787582579434 261425809626173278 353291703753712054 177687785782453198) (.w4 237499225421056102 182612352358224954 150524454242947242 306324710589402290)) (.seq (.w4 172337815630451502 75651821613851062 286475824173095014 212731883890490) (.seq (.w4 154892053687238674 322509040883796794 178953164779492346 187116196920366150) (.w4 313497486324469942 170367920267141634 172760534892483310 303646390459372554)))))) (.seq (.seq (.seq (.seq (.w4 219765305594258383 182612442552931606 117308297940771410 182190496319211506) (.w4 13305917375222738 779375512716274 340244420969440210 144753766006204970)) (.seq (.w4 236091897828675874 154748872286344958 154181975396651342 149254797279695154) (.w4 156157308000608698 86770655277812118 71849543793053438 75651822564740386))) (.seq (.seq (.w4 178531063981476686 153339208191251446 155025833224512082 204043440420365006) (.w4 55667996783091981 303793441752026818 85784264532627690 309135380160779726)) (.seq (.w4 313497486324474510 86768782710605030 178955930635668894 2040816154121170) (.w4 306320858019865554 204003703265759570 10918040221622710 156581672102470322)))) (.seq (.seq (.seq (.w4 328422450675777722 297733380194247862 98169154902363046 150240372024740666) (.w4 309135466060256246 155025833224508614 109424743810671310 178671702768683002)) (.seq (.w4 181911087220722642 172342900705525874 180500590072239306 137157948984201510) (.w4 182753446273026050 328457686404895802 207102419036474769 220715301829153030))) (.seq (.seq (.w4 132929776927312826 379227184793586422 122655970311606074 71850059181133566) (.w4 269168330069574886 178671749932847442 179797602591118394 309135466061960190)) (.seq (.w4 313497486324469942 303647356825575938 117026470953653323 182189439887807654) (.seq (.w4 379261613306876882 94228500869359273 17674093518727654 146442113455821142) (.w4 187260662288945202 156715902859158018 202877815307870646 225255072696699314))))))) (.seq (.seq (.seq (.seq (.seq (.w4 322651616303973822 303924128808249850 155028058167251286 156715907295552206) (.w4 377397420373418422 297731005046137474 16820691950674563 181625755543867538)) (.seq (.w4 146159981349114110 225255003965951362 179938361693901150 192323642759258690) (.w4 153340728601022582 150102757210656930 71850609081127202 379226596512566214))) (.seq (.seq (.w4 313497486324470858 328450707199566338 149252619727606065 225294801044313074) (.w4 23444295940250233 225260192330743862 253257958584422590 131946173740425486)) (.seq (.w4 252698925750752298 328415561240612586 182612352358355302 151508620228498634) (.w4 148272813234132054 71567931379487674 149819735941909442 154323236754237106)))) (.seq (.seq (.seq (.w4 106047890182315610 182759201706679558 306324710589402290 374829139382444470) (.w4 155174507698520982 34277346187743466 131946147950172770 322652209149053558)) (.seq (.w4 156431069382126074 145175484650557774 154186923027009582 348544733029672054) (.w4 71850763571105790 105908196383328242 183175714705707962 182612459732800466))) (.seq (.seq (.w4 187256934410686634 204003703385559302 114354786656915666 303650479414907190) (.w4 181488633234034870 348117061602059466 114360782200311978 303650479414907190)) (.seq (.w4 182754335344365750 71433709402657862 182190552221289754 356845984705647570) (.seq (.w4 6544295396845538 378101108680884390 306316494346986126 322645891459351775) (.w4 306320857900187762 107174369882178783 27796493761450298 150528010355676150)))))) (.seq (.seq (.seq (.seq (.w4 303932078797914895 156149581351551458 154468741758259510 104894086963339702) (.w4 242569490138339458 27523651637156970 137151927483310350 71848667568475902)) (.seq (.w4 118012002618117818 192464333063785762 179797602591118394 309134572709417982) (.w4 182759201608765734 306324710589402290 296434209430118838 104923021147443242))) (.seq (.seq (.w4 121673552401599414 72130610918526778 118575339063281646 190635634678893850) (.w4 178531063981481222 182612386719142878 114354786656917158 303650479414907190)) (.seq (.w4 297733199739949238 98349754063194938 70375523295329 186970979530779142) (.seq (.w4 150661953182148643 39618820734255594 69595768210139170 156720266547892554) (.w4 196408762305940198 179797632656936322 150241892495462662 297733259874732818))))) (.seq (.seq (.seq (.w4 135041895818660666 106047890190698914 71426493891938566 309135766634695614) (.w4 290839468085286566 379222730912896426 313497486324470858 118435190201328130)) (.seq (.w4 129413680476784638 178950716577089522 374441933179032646 49894057542625786) (.w4 179797632635576762 313497486392369806 306324409942738154 156575105319996179))) (.seq (.seq (.w4 378101109030726034 144050533959934606 106188631950171078 176558222167315410) (.w4 101128971526538462 101687592158429686 86773537408882014 98308371940970014)) (.seq (.w4 150524321164234962 155025833274315046 250486811577623246 322501030744756529) (.seq (.w4 4019288678142142 176558222359335030 290838784968951006 86768275967776042) (.w4 95634870789672478 106188619021879294 98343320121576390 0))))))))
def a11 : List (Nat × Nat) := [(1350,5172509681469596082943783956783109),(2048,89467890105797601164533765),(2405,347122412090693130027345906676423909842949),(1221,347122412090693122168516152216767562915845),(810,10993692474778877834829571315589267),(2398,49693899358670810399942552877937173271999586771001),(2601,737774213391153009694169364722045643022394),(1687,23878498762875294619672581),(1863,4827783007003541513234824469569681),(1449,7600959378910868562065),(869,82421547373479916966469749444439048272),(1298,8449536637245658095763),(2694,68916372695436519191765046),(1600,1020129090670591886720707600401),(311,4178540376249034661879785975971857),(2205,91056884632183000095574322027350589485),(1367,7600959378910935900307),(2568,6510970433810250078046502359908412),(708,5330441652255972640936578441365940608985989137),(698,3309004475779376904720482467858121260369798594692237546852039498622727726677681643526)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 101124642151145741 151509779722210122 204003703267863066 182190131277139122) (.w4 309135461764240338 306324710589404362 310541993783828918 155023191900619754)) (.seq (.w4 303651222437569230 283379350323110523 152911296335128950 182191497283436742) (.w4 150102104217686994 313497486324864194 170508666338612234 310546354153526058))) (.seq (.seq (.w4 378097002731610706 188140185838101686 99857347600912117 219764609755326138) (.w4 178953164779495598 132931237258269766 306324710589402302 131950662033019914)) (.seq (.w4 372506381477415738 190631983975435553 178531063984497434 306324710589403306) (.w4 316211385952182710 145593793019711829 219772954961711418 310546354153530138)))) (.seq (.seq (.seq (.w4 182612352358224954 155025846257127594 180505095492936398 155727077014153563) (.w4 44266293388582706 109568912981166470 144752950026111398 283378001624633634)) (.seq (.w4 179797632581837710 132932783451607210 313497486324867666 4020285118025850) (.w4 306320858206249938 192041862900687022 182612339473716234 87050073019688623))) (.seq (.seq (.w4 152353109375654538 43845116007885290 311246442486105322 313497486324864198) (.w4 322640814769115258 192045651031566682 182612339473716234 348398738634903726)) (.seq (.w4 348440270974161234 314480574287384581 192046935197816270 179797602591118330) (.seq (.w4 155025846257128518 156013014422725326 86770654448689590 27796991899406678) (.w4 316172585400732962 330673361252978938 178531063981478010 313497486324863990)))))) (.seq (.seq (.seq (.seq (.w4 155701480041161218 346859091683252490 71850587384646430 118293971539661150) (.w4 297734866182148126 273810601372747758 152915286497633050 178531063980299350)) (.seq (.w4 155589972913755102 155025846093026982 180505095492936398 316211385971444558) (.w4 154741948674811345 87895232532123954 215121900392221110 134758762963213198))) (.seq (.seq (.w4 71426927628456286 71991934860202014 320254019794307862 316175750719015678) (.w4 348400366245062102 178953164779492346 187255809009456118 155025846257127106)) (.seq (.w4 156013014422725326 44266704604733878 309134602739722726 310547114408223926) (.w4 306320858142150950 44264102955229979 914997893303039 155174078319624198)))) (.seq (.seq (.seq (.w4 269445016122755526 134758806087081138 143627015717063934 99013588437508842) (.w4 179797632522593050 330667253813158482 180501689468262502 182612339473715538)) (.seq (.w4 322640750062538918 75651113891996282 306324710589408942 143767455963390390) (.w4 121677155989262322 278842757808722182 155454092895781374 273387306458090214))) (.seq (.seq (.w4 134760356551271574 71144980205211058 143065006502645746 373166371693601298) (.w4 70375187353834 6544497226230162 43839906028258494 144755114726065386)) (.seq (.w4 1908178953506462 311241804043068370 154184144193262794 148270446816071362) (.seq (.w4 348397961112396982 192045651149132086 156013014342112598 182190127012061622) (.w4 634346519499742 322923208905136782 244675158044381346 117033067858692906))))))) (.seq (.seq (.seq (.seq (.seq (.w4 135605266929223666 331089706655878906 144755114725678010 150102026909196074) (.w4 155589972918080706 148270446651971238 348397961112396982 294361805183455542)) (.seq (.w4 180502535586125138 178531076981592402 297733242716361786 40153936227278314) (.w4 156440642766307330 300693411454718186 314341932858672078 71428551073927154))) (.seq (.seq (.w4 135604682528197886 309135466062483194 154184144193266318 156572618352561342) (.w4 330667253991023570 313497486288425254 254568280233419190 34274305340281161)) (.seq (.w4 291649869408044018 239219776692617222 71429040740311785 155031777444568130) (.w4 254568198739927758 314517717267186781 155164040863224098 156158888552376826)))) (.seq (.seq (.seq (.w4 273391575654273054 280705698877480002 269451007582473018 182191385446258006) (.w4 150102104217686994 132932783451607302 156013014244336210 75651114025554038)) (.seq (.w4 306324710589408942 139268318807040438 248511650553569075 156431868290603273) (.w4 270717133898718102 150099617589172234 114775478540374342 75651114025554954))) (.seq (.seq (.w4 152920848282101422 71428388059418258 182612352358361302 109291926245155330) (.w4 72130761063335922 269447511533751594 155699422635299898 143205121142761782)) (.seq (.w4 310406376897978978 297731005160956698 132931263062679346 154463918324916818) (.seq (.w4 313497486542440550 71850883987218946 269447511533751586 348087569217033274) (.w4 28227339242900282 291263952499580430 144752744031129578 137151480835150178)))))) (.seq (.seq (.seq (.seq (.w4 134758337748209662 190631107783363882 269447511478446294 180506461077704998) (.w4 178531063980298578 204003570123740126 114780855773237534 303650479414907190)) (.seq (.w4 134480535074547375 182188701047659062 135047054115410994 178952340226770938) (.w4 317406444568384466 236092812808100890 182612459735553082 313497486324863238))) (.seq (.seq (.w4 306320858104930742 144049099392355102 178952340226770938 101128108264592338) (.w4 259000739209744066 13304419406123866 75649069512467910 379781592188125206)) (.seq (.w4 154323099270719806 101128108244016946 114780855773237418 322649958738497846) (.seq (.w4 149261454571541282 71849543818226210 178958348776447458 377501352096109522) (.w4 340800541820125298 155025846143493894 149257361576108750 297730231921224226))))) (.seq (.seq (.seq (.w4 187256487744708074 52681733096022530 5851388288239518 44121325354812182) (.w4 172196940709302394 187256487744700486 310965405601660999 2470935582410854)) (.seq (.w4 297740883442339858 71849543800397290 151515487844503698 178531063980304046) (.w4 154182499245298654 155025846257127106 348440103472931534 88174229149650321))) (.seq (.seq (.w4 379499979778106002 178530956580822342 313497486392366046 269486372365738498) (.w4 143065294137264897 132931263028077210 143175937890918994 237779021050221698)) (.seq (.w4 351500765723303438 118573535237835310 273390192727234662 100138603593535486) (.seq (.w4 182612352358224954 132932783449510058 306324710589402302 145741892052128778) (.w4 307023587811330890 118615784846993070 85359466517175349 2427))))))))
def a12 : List (Nat × Nat) := [(1449,927851486683455635),(2206,631411687094613787967242772485),(703,234138695927004707946994227454890848927755),(1538,40047151762222785411387531079279190077),(1699,794796195459483649203052707844),(2234,174245342653453179941278362323674298843140),(1765,1228113597179661712385094557865),(17,2914932376554564747281),(2475,9408767329078017679425),(1914,5192851517939486755968032426672205),(842,165632246054533274952540307),(606,49422398938972893731106702508589732411797839011983)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 273391219126374133 118293812713035050 178531063924328442 114776002506462174) (.w4 180505177103995190 101687283026301266 348405022039941714 253084808301449502)) (.seq (.w4 348680436908493926 140107736721726598 135602754130217630 195140870886985466) (.w4 178669851501597994 182471614869869626 155025846109017158 269446682712810190))) (.seq (.seq (.w4 155876202343895086 303645836587770390 310682731390537002 30048361365086646) (.w4 357971211308040194 154470932200106362 310680314104840402 71428246275428654)) (.seq (.w4 155448157360954978 190635634711007466 150664087733604470 278738938894289294) (.w4 135040268032220294 71850041969675806 311950151345579202 101687283026301266)))) (.seq (.seq (.seq (.w4 348405022039937366 178670946727562430 178953164779492346 311246528387814390) (.w4 309134572713743558 303650479414907190 303924944972582595 313498323904041978)) (.seq (.w4 303960438441189890 273386284384458853 178953164779492362 86175034789925958) (.w4 179797632569772162 297310819908487299 16822882588626086 76635456083798174))) (.seq (.seq (.w4 154459516209407802 311382988060167562 172056834652447698 275079927318516514) (.w4 86768941789024494 178953169006694142 187256938705658450 156720541571944758)) (.seq (.w4 327821302290910914 264520862003957990 131950988232165886 147853817788441354) (.seq (.w4 241435348130533690 70568471893634 153342992053381054 264660800456820762) (.w4 195136644397468990 100567576381296038 148975156314050730 303786522468221406)))))) (.seq (.seq (.seq (.seq (.w4 71428147377145986 154465108224708342 117025882380109926 118295676750466830) (.w4 278732788519212090 179942312924353490 306324710589404150 6511968377577910)) (.seq (.w4 372609288966440862 187119989175821266 16822654748398794 76640833238408842) (.w4 134758324914294466 87189509069017382 190637271077555454 71854702100024610))) (.seq (.seq (.w4 178671689799769842 155027830411698770 93705249549787854 303645883595695505) (.w4 338438988509810858 313917044458072577 342343959783081902 172765594236823426)) (.seq (.w4 186979251759158058 155586425240229062 148271000724903590 187261083074891914) (.w4 313497486288425254 170684850336637442 64668925350062205 10352497112449062)))) (.seq (.seq (.seq (.w4 186979019838391242 119388867144258758 248899026430135758 54406173961824226) (.w4 27796730054901762 155728906623065166 187960123646877226 148971144973453926)) (.seq (.w4 75369548720972430 71568653059951946 182469905488350970 150099600409825442) (.w4 275072552827687146 126877184644944110 204003737582897134 154463918341820774))) (.seq (.seq (.w4 117025882380109926 118295676750466830 278732788519212090 309135345799730142) (.w4 313497486385419258 39866753233920514 156571402900416546 110693429789004098)) (.seq (.w4 204289550586941634 154462251914961594 179938361468455014 182469905488352246) (.seq (.w4 71567931337674962 150099600409825018 275072552855211394 87189212928741614) (.w4 313497486344260862 134758324914299394 182188288773529178 178956222693449186))))))) (.seq (.seq (.seq (.seq (.seq (.w4 155594727438881746 303645187869185702 286330426851101287 365989915084785570) (.w4 186979019736811286 273496863462986950 156574250645260978 309275344403111882)) (.seq (.w4 253261137063781050 93664275421535330 152497463259890718 348679466151911866) (.w4 100559596280290658 119279297152878790 71568584160512670 273386687982669558))) (.seq (.seq (.w4 269166264194502866 278732788378701222 178953164779492310 311245536250500162) (.w4 313497486505873670 156717418983662082 324584340058738370 40332785893970842)) (.seq (.w4 2470153840829394 187256938431448042 156155693095101451 44261968121237854) (.w4 223425541185802458 6974101488599206 21604864531179522 211121407329470)))) (.seq (.seq (.seq (.w4 376684009991372802 322641918305305730 187256938636969074 37085279819206962) (.w4 303645888080187686 309413552424387775 156575208255327398 150942036477023918)) (.seq (.w4 313497486385550322 155164032549327154 204003737491934018 101828286675489126) (.w4 101687592107188494 303650479262868050 152918662280684123 39905312444451954))) (.seq (.seq (.w4 84517017268719542 156431902435772354 131667370180682074 181908652032857074) (.w4 156715872824792134 309133606315824138 324615743648370130 303650479268106534)) (.seq (.w4 69605719652342555 17245107817091426 156016948367262198 297734741783159298) (.seq (.w4 37087435734321978 155164032370807142 155872994053524290 303650565281876810) (.w4 76635451577639515 358249924531916906 71850059216130350 307582319835021426)))))) (.seq (.seq (.seq (.seq (.w4 44131049062603950 172056834409168978 324620459537666258 155167794672894838) (.w4 101404467914023182 278735180660017978 178531063980299250 309135444585157598)) (.seq (.w4 313497486392369806 156717418983662082 297703479782870722 308149457385628194) (.w4 353323481054779974 365997676422692866 146160531078058338 84656247376119938))) (.seq (.seq (.w4 322648906219063290 172337678183633694 309135354389664726 187256938589921934) (.w4 154328004269904182 204003737491939058 42476803626963302 290561540742128585)) (.seq (.w4 53834002767878990 53869139860587550 261568935143606633 155727506325965990) (.w4 55528152894874222 170508679227709086 383731639334545354 66217724901262814)))) (.seq (.seq (.seq (.w4 27378155261853702 314197660516417718 156430798520526882 178952176903721314) (.w4 187116196922332230 313497486505873670 151230937564258818 156717418983654430)) (.seq (.w4 42437113878482626 278273395622617526 71426665615137362 101825881483453034) (.w4 190638362015764774 132935832800398626 303650479414907190 248305574736368698))) (.seq (.seq (.w4 248367330864080930 67907064408508313 145879180593406838 27796193199853922) (.w4 6408321032856170 311250389678760206 155586425360290082 156011562584446630)) (.seq (.w4 244637135911191734 375424128722215466 69178675312526798 44262479169392058) (.seq (.w4 61151961323212922 156434483856220778 311250389529333818 154328004269904182) (.w4 204003737491939058 42437113834180966 154855813588656566 220824938))))))))
def a13 : List (Nat × Nat) := [(2207,124527071082677501099663388),(944,1148531168100343955),(2159,1356859058111391493005157589139),(544,125132013472700753014579230),(2034,190079616211850895315820660646839517895253659840938013),(2306,3894418258074660028712140813869073),(1980,9445660817225436889235),(301,62267059196000791903707201),(382,47500230633831264839220587959032679216297919569960),(2202,554659404843626402921701335056),(1764,174245675893494963535899480491925627576337),(45,62267059196007389846462529),(2186,76472159049999807115583553),(1684,60452047026980327325933640)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 113933793923635793 348254917227775422 49892790405638306 311250389538906730) (.w4 313497486392235202 37092834508087810 132931340387684678 156570651255837010)) (.seq (.w4 330352867684327978 78322613507008726 16822843821590722 31455913463317610) (.w4 146446794970042674 307727296647466370 180496024359603002 151223563001205074))) (.seq (.seq (.w4 309135466059207638 155594641665102134 303645187869185702 155410667782344994) (.w4 154889605574106326 16960317056684334 194299143048987118 353894548778588050)) (.seq (.w4 11190045560473054 66076257225611106 68752365486278078 179944047987982338) (.w4 187116196802401278 156575238287860430 11233081233704170 155456055957721389)))) (.seq (.seq (.seq (.w4 16960355873660810 150944484679155786 272125170206449934 11189779373040038) (.w4 309977653275204642 195138727620317394 136312471663740618 104360457649982906)) (.seq (.w4 305334759283689738 113227774136879098 307023587668861374 179659910212027574) (.w4 178531063981478870 182471649230787550 155031842031473734 204003737742680782))) (.seq (.seq (.w4 278775046575559014 379641485874104213 48776996721328146 183568455981926326) (.w4 118438355564045454 134760459702046310 109566314447572226 182190169893047326)) (.seq (.w4 182612386718356434 141415257962778954 122657185834017425 263682844973142370) (.seq (.w4 178530956585016802 44267654829642718 306324409942741286 92960403420388679) (.w4 323911905881955906 357965803785363998 73256734175075146 71568584446118410)))))) (.seq (.seq (.seq (.seq (.w4 283379049655898230 294359163665587802 150102104217293882 113227864337490574) (.w4 322926932338738570 180501290010481866 88174710216006982 278739943976014134)) (.seq (.w4 307023587811330890 294396907783000422 256639562742964493 180781351921721222) (.w4 97184804389327910 178953169247340526 303790482309977158 172765113336140794))) (.seq (.seq (.w4 86769216502303506 183175658737829882 151509354550206638 101685509098118470) (.w4 132931340483633746 113231815646712102 303650698310652238 307270661171123402)) (.seq (.w4 156570458007479106 148276790363891646 303784911862174510 118292051661883810) (.w4 179941861956982058 150102018317947962 113227864337490574 322926932338738570)))) (.seq (.seq (.seq (.w4 151509367409284298 88174710216006982 278739943976014134 307023587811330890) (.w4 101727286224556390 156575229708413477 44265043337875526 88174710215610674)) (.seq (.w4 309139262788800854 306324710589407886 132931340387684678 307062521540977078) (.w4 48776708841478109 156434187365844362 365717395151848318 187116196799128538))) (.seq (.seq (.w4 156712325148382410 35540925380108726 39758342645256259 154742391041763490) (.w4 154462088643809622 187116196665561154 151226986342584630 154327922519507998)) (.seq (.w4 154462075821133891 362189496134206778 634733938026926 67907936287391750) (.seq (.w4 156434483630114186 146442134920695866 313497486392103202 303645913607245970) (.w4 52295030070218819 69172481969685798 61151875420194722 297738735957872699))))))) (.seq (.seq (.seq (.seq (.seq (.w4 39767929120162762 71964361955898 179934989902479378 37088943262995454) (.w4 88317539274524042 154741824200708454 313497486477560258 303647356826624514)) (.seq (.w4 71594103644694 151223473102062698 375558307853147959 220952486019434) (.w4 297731387347118522 141375413508834410 187258437422747926 154041650057121994))) (.seq (.seq (.w4 155729507929099086 87895283823615798 88317539255650250 307025056547144734) (.w4 132931340457283730 306324710589407886 273811489333027254 156013014250889078)) (.seq (.w4 155729507861202278 49893580692332342 88315456295473454 178531063908730982) (.w4 155026924176085982 156712325146550990 132935064220274754 311250222079742278)))) (.seq (.seq (.seq (.w4 141337932584788562 155730615883336870 155030922926949482 37088943262999246) (.w4 278739965295268198 303647356826619586 236272406860735118 348964192512845489)) (.seq (.w4 104219724622533930 71567205476534942 264942537468088162 155167223502147182) (.w4 150660428353704258 61155135382821434 69174547911741710 44273396913603718))) (.seq (.seq (.w4 178670895110621130 150101992548144186 156712325146546438 132935064220274754) (.w4 309139391682646342 75651113861063170 324620102170812854 61190238144760634)) (.seq (.w4 236267673544762377 139122350997315133 281549659953763442 150803695652244086) (.seq (.w4 182612386718356474 303650479414907190 139163625629749530 192319957658963693) (.w4 255656354319242582 182471614869869626 272442027122299974 261143170727878241)))))) (.seq (.seq (.seq (.seq (.w4 182612459732800470 269133615033033142 272401688814749690 178953164776217698) (.w4 322613821835514946 187256487784939634 96339129623554207 216956379858536434)) (.seq (.w4 180499541930743910 273672359356862802 297734178982138186 154741824133863994) (.w4 154470850440661446 182190131280414822 150102104217686994 37093895365660934))) (.seq (.seq (.w4 278739965295268198 303647356826619586 146481889290035854 48776708841480301) (.w4 154743555094152586 365717395151848314 187116196799128538 149261673584858314)) (.seq (.w4 156713317179527370 40156530132722102 31325260258541570 87895326888232330) (.seq (.w4 35547376426093006 311245424557098938 313497486392235202 151230937559540226) (.w4 204003737743328286 146481807521550694 155735116974597493 371487228555762578))))) (.seq (.seq (.seq (.w4 155586425239708242 156720562820159142 87754589296987842 146442083326693670) (.w4 303649637601317174 52290403614827010 176555181289842610 314197780673004678)) (.seq (.w4 49896054854189846 210658183733381066 156429720502606085 273387323647404006) (.w4 135189582664504418 71989405080555110 74950179428829534 182612352358355978))) (.seq (.seq (.w4 44264081175421582 297733242895667554 87332333870192482 87471027068801366) (.w4 313497486354354482 204003737491939842 156719699605398038 204043607921594050)) (.seq (.w4 4022295016843633 156012765329817658 156149765961488038 154884275338940710) (.seq (.w4 278735150786482242 313497486341771622 182475501938873546 46383801158443446) (.w4 68751841462262594 67951933931192322 0 0))))))))
def a14 : List (Nat × Nat) := [(2697,345764105751730996864183795879316423966749),(1004,42540367064265773087671358208370245690),(1873,37222562563495986126065741249266049053),(2181,927851486146355264),(1038,190085827381952471602568116002505378513227567113412633),(1997,2832368885888978390366876703464784061901570077),(1678,23878683293372474684842001),(1935,42540448218673870435831747634420646035),(2599,41712626605526134473072657),(944,113263120867475),(482,23202765913203840526451795683320415761595367931936)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 67946277556258697 295622438048434977 155163929445081474 76354616780587174) (.w4 327329480079380162 211742894988659489 278770360736620930 23580889025807001)) (.seq (.w4 171215661044269846 36666863947949142 18507733548729374 365577181613195470) (.w4 48485527336849762 303645913638047958 44543954243228442 2044750248873670))) (.seq (.seq (.w4 109252787297133522 295622416540700602 305897666245366038 312931504242233698) (.w4 70163133523362582 44548670098051430 303645883631732858 109568264389035567)) (.seq (.w4 297733242801035138 36666863947941422 355714214559679518 503492614235982) (.w4 51863355744387078 2046004489160126 156713334464652242 172056203207188918)))) (.seq (.seq (.seq (.w4 133068654613566238 47469029872437370 353322583415004442 47641248606529354) (.w4 173458956555715874 368245567819285950 179938073799890134 172197567665607746)) (.seq (.w4 255766057358787062 75368260383088118 86626563406759918 151082812781695306) (.w4 303646618114921430 55701411673214658 236933024423020425 55672588009014718))) (.seq (.seq (.w4 355719312689269170 172056203185426574 359659421191443230 151645182762756074) (.w4 156715958615215810 365567697582268854 51728257890977106 155023488365166594)) (.seq (.w4 151645182762755966 156715958615215810 355754441242911158 186552735795846517) (.seq (.w4 785212374193338 47932670738237322 71947325610818 369124502636668850) (.w4 69324012770232205 15410761418081574 170233105406436638 364198686262891702)))))) (.seq (.seq (.seq (.seq (.w4 117168071685641493 110698618228343175 155589895535530178 184585421841173698) (.w4 205554598797710470 115056532532170262 13724084903545886 44407447261219662)) (.seq (.w4 155022844130824410 181908699279594490 151227059204854850 355718715615416530) (.w4 357543591351619266 156715958615216922 213818941553713590 114951052387885490))) (.seq (.seq (.w4 31178076266893625 75937141499954042 128990040939007682 346716425636219074) (.w4 17522652815495482 33989054810096750 114353957482078478 279161331708662090)) (.seq (.w4 181908690687561086 149115983978635702 27942697847196086 125336239336949306) (.seq (.w4 78467674988448098 263252790008678386 297732431127578606 87478929810329170) (.w4 40182367656284302 178530956772704258 156715958615217118 172197567741366410))))) (.seq (.seq (.seq (.w4 303651986800314478 38643411080941250 56084741780744582 148135279889682594) (.w4 108730071404453366 71851257468358542 86626572190025714 155027095886176002)) (.seq (.w4 115057507412804626 179937502725869862 132931138503644150 303645913718130634) (.w4 71849134910312586 179937489825896202 149115425648874486 68046577831021767))) (.seq (.seq (.w4 265544558669662038 339391105437207329 179937631349710594 191616407670428662) (.w4 121109159329079710 129413723429343446 303645892265972806 15451400521717026)) (.seq (.w4 147708128192172109 278455900390361090 15418857576270670 183596698712476870) (.seq (.w4 129417576175837662 178953207726803298 156153025953600582 75932404178817162) (.w4 87477589813430346 303645892210659470 332038431735615702 63831424166993050))))))) (.seq (.seq (.seq (.seq (.seq (.w4 31181198480579962 333619253525811554 189648518080826546 150242004166316138) (.w4 278316662032242442 78463793503999774 297733667818113046 151227918224790522)) (.seq (.w4 148412464062203850 156009784445832562 87472899813484414 381614087057476807) (.w4 87471860460492734 132930253740905430 303651986801756234 381614087057476807))) (.seq (.seq (.w4 182471606425556926 381584736321342834 300022709392974158 55952010053092473) (.w4 152212372104093862 305053275711279298 278451493870705922 179938361699934478)) (.seq (.w4 75931570925277322 303645892167405250 40323315761186979 35406222234166110) (.seq (.w4 304772761890292178 14708341054708218 33989329969414146 27936891867571266) (.w4 332070127440405571 352064548817413622 155735168553911278 70162265798419522))))) (.seq (.seq (.seq (.w4 303645862068031826 380073142143525134 45115949412327562 341641655338082774) (.w4 774505048901530 40884242515165202 70158864196109446 129383363312419282)) (.seq (.w4 180923644149698490 182188645335507698 190353025890587614 156398501534831626) (.w4 341649841618092954 326586111384559846 151227059204858126 74663554820149370))) (.seq (.seq (.w4 77760161847381750 299984136198228318 16397062125982034 156715958615216438) (.w4 131949844911727030 68610751005822662 31879117995050906 155730774984820502)) (.seq (.w4 303645913785112874 40156126512353482 68055288024729502 155730774715990922) (.seq (.w4 238065907746802794 314764162596148266 100986614971568482 77760161847387202) (.w4 71427241088190814 155022843822022990 121106925934152902 156150384512274114)))))) (.seq (.seq (.seq (.seq (.w4 303651986801758566 169947327069195463 353851604182307078 314061634685047682) (.w4 172863520761648346 41167543059814246 774062628864206 245528104093681098)) (.seq (.w4 77760161865732966 71642245040026 153334861536896794 353437775468103626) (.w4 153901831855080430 242991702655539823 97322157314216030 244256553458148530))) (.seq (.seq (.w4 129557226896428938 243836148990674926 155165368104722274 150238117101641998) (.w4 182612459732800470 156715958615216330 133072056323871754 147461760303698266)) (.seq (.w4 134897842771005789 113506968386212166 330532288677220550 244256553458143422) (.seq (.w4 129557226896428938 243836148990674926 74945798606102370 182612459732800470) (.w4 156715958615216330 133072056323871754 276940249590600026 172906310532661377))))) (.seq (.seq (.seq (.w4 275916926139835394 132931185718665654 70158177240814766 239466273374250367) (.w4 170367941626888746 295623816767934778 149817386455340574 37509867243770166)) (.seq (.w4 180079107607036958 303645883653492418 295764120579642091 150660394109706630) (.w4 302661168058664038 71426468018064422 100005631562686066 148131732036067730))) (.seq (.seq (.w4 131669058002947242 186270818534101346 53700936284971278 23996968015955390) (.w4 178671724001428026 190353021593392094 17668063149494474 156293041855466862)) (.seq (.w4 156715958878146654 115057610580889814 187780633773154742 104891192213706242) (.seq (.w4 153899435024912654 246082838008237082 274236017705682938 302377545404328542) (.w4 337738268920317938 0 0 0))))))))
def a15 : List (Nat × Nat) := [(482,2832368885889140689263228410185878878972002336),(1980,344405803145039276174210010036138115448890),(395,2497961165881086990130595590726765028311572543),(2622,23203100425744443334970502055858380825957675302943),(2587,1557133710849625946521743243715672246501628177873530650631),(97,1337048088031194322838155026577),(816,40047293756425403685790698941470449809),(221,4219236426471669828643465546113079),(2463,29232720264118126961358053818611280203883825602622),(916,911196408632676370025089081389),(772,1341994709958423027194201735196),(2527,42207532621151208950570817103703154753),(1886,345748155015781576362551662172103638474797),(109,6043847708920840254850982560574858482835619898),(2379,5152244608467693830002660613447825),(2131,10912565308012039435063160967684241),(2263,1918038332416976697278063891570959427874168863),(2427,1967891910172866717780475938347391823958986176691060334608),(923,371174467918720932608866155679004689666484720580583566),(2320,2832499566448400042040967146179308480184811585),(2236,49328512797602860271967126745940097807932540166272),(817,42207532621151208950570836346230521921),(552,2596428233035547665246900302520327),(628,157162660505831933727085992678384926601306275101218059367800373254),(2504,2832499554317936917585180087628967546821550097),(1691,514556788323179906708305467636665672900614),(1047,345764107232470703723076142710839088390161),(1967,29232865246184506764118213198949863013095093698592),(381,702385012857438139797355760556273291501574),(1531,520005627848071197858892055168367410528262),(2399,64651233069759743453103754366925243411523179676734753585909840231120537097305131471900033426855040236561350085259706642903547958)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 131669058002953597 179797602592429014 156717002396865534 133072056323871754) (.w4 76359353969742150 83114722441793218 86768941699243042 178674610277780518)) (.seq (.w4 182471640640066554 235389179911836742 135322437829761526 83108388225359830) (.w4 178953207728772122 180501637929047038 286756762237045051 118716076573264910))) (.seq (.seq (.w4 182612386718356474 235422694706058530 150950042266182093 155448200310760822) (.w4 155165625782965566 295628330810804614 119559552328993186 381618068485769210)) (.seq (.w4 63553230527339042 233840033511573818 155728361199440226 37517147213336886) (.w4 68475365967987742 178667879997179042 182471640640066554 17668063149494474)))) (.seq (.seq (.seq (.w4 156293041855466862 355717513097717538 303645759099834710 77125851516610) (.w4 155449278539039622 111256362617999714 295628330810806586 71849543776536994)) (.seq (.w4 155728361104154226 37517147213336886 179938331463975966 180499885579768798) (.w4 186834704758673746 40182647056012479 150944351618797922 218748000546398646))) (.seq (.seq (.w4 130964601885888146 109425594138955366 155732789278084138 132935824310211542) (.w4 40467711423910922 370781539514261774 63826424566714722 132932018976528534)) (.seq (.w4 17671821325830090 156579593483228351 148126303163712454 6967732079756390) (.seq (.w4 211121264984166 68048673775617946 156012052205605222 170227178621571366) (.w4 775304109004951 110694812964819266 302660704050154586 71849543776542930)))))) (.seq (.seq (.seq (.seq (.w4 337425311941992050 155590024428324986 151082825508267670 178953169078786198) (.w4 180500611327135946 156011197510124022 218816796317262262 51441637258242325)) (.seq (.w4 51863639276192862 257619979186144378 151227209421892250 303645913718130634) (.w4 61472825552736990 69178799866577097 61441051524534386 155027096118960398))) (.seq (.seq (.w4 151082825508267670 53698028477552790 352481809259761758 156011017121497590) (.w4 70161694682982270 355758452728074582 195837063387220849 154467380194123438)) (.seq (.w4 178671750078602866 155730645947323358 71568347951597562 86485366386395550) (.seq (.w4 86907596047452962 76355574395373958 303645862200676034 221984181306459534) (.w4 224970075584660362 44544263323196422 34837143448519158 279156744635845147))))) (.seq (.seq (.seq (.w4 59885036183032102 359967652511942 46655896980094990 182893986413350790) (.w4 156016020791431962 140112405534807486 71568193353747718 36664733644163486)) (.seq (.w4 181908690687561926 152350472355910722 156712720288909434 139862575723651510) (.w4 128996613353054477 346714836445235182 178953164776212918 155024673581896022))) (.seq (.seq (.w4 115092704758669750 150802398598995041 149822532043868874 148131500318459398) (.w4 208931976346272534 154459932529862230 170226658829208774 365576408691971254)) (.seq (.w4 54678616676046754 40182367569905126 70383776891066 355302700760892714) (.seq (.w4 178952340136334110 150102104220963890 70161694719021270 156712720190738666) (.w4 156159098990301462 332784538318905782 133356387569963354 120123391594142494))))))) (.seq (.seq (.seq (.seq (.seq (.w4 156011562608432086 249642386507629046 156148782676647613 28644576835772854) (.w4 77757464678142047 132931185836754450 156148782494582730 3133078921748918)) (.seq (.w4 170510491564839654 40328035660005382 297732443736704118 156713334448656598) (.w4 156148782493929610 370035711064089014 154750478465172378 77762232119265714))) (.seq (.seq (.w4 230187004913587386 179934289816127386 182612459733587002 155026992790835414) (.w4 303645892243817870 113932972260426230 71595130818890 147424187786659730)) (.seq (.w4 155024673508491766 153900500259112334 156012271439384454 302765790230938234) (.w4 139827408520415670 132931185599648082 355715528823345386 22351342814302550)))) (.seq (.seq (.seq (.w4 151648339603693981 310680185318838151 178530956721724730 155024673584387038) (.w4 355265846800622006 77857062721730 120968641130596514 188379269346037978)) (.seq (.w4 303645896409289042 44832378584734931 274199301200352110 85786682566184798) (.w4 179938331468303526 155024673610601438 287919225222275510 24138216619967129))) (.seq (.seq (.w4 33988754162909190 131669006361498798 68189261021650786 245380580776814230) (.w4 178953448378143646 76355836311834838 156011773035741686 132931207100305718)) (.seq (.w4 355297052996207778 56691289972999458 287884234323593105 70159366741889370) (.seq (.w4 139827408424077434 156712720288911698 56691289950851306 156298066995388405) (.w4 71595285356222 154459932625667658 70161694687039366 355715528823345386)))))) (.seq (.seq (.seq (.seq (.w4 22316158442213718 154741824221777799 263252089832541362 155453504519342490) (.w4 39622200875090882 179938331357422690 180079103338025938 303645862104207562)) (.seq (.w4 312934582488239810 297733552087831302 253547821808821846 71569726657070322) (.w4 113929614686887678 179797632542380362 155024673508496434 151509165525770678))) (.seq (.seq (.w4 76640081620933671 181910941221847542 151513172750831298 44404359171447847) (.w4 303648868655765234 143774048723371978 297732826007280954 153344469472186662)) (.seq (.w4 70163099162317782 303645862171840854 279155145881260242 155026400189417910) (.seq (.w4 33856446743683510 145882530755973470 152211409906247310 279017866942679126) (.w4 125190108649955874 84374420025969922 263251170694728394 181908664916448214))))) (.seq (.seq (.seq (.w4 155024673581896770 154459932612169414 303645896538395398 150941989448617447) (.w4 155730628661806186 189930860823650346 104078948445134586 178669207209707610)) (.seq (.w4 151231697799156690 212866449745553039 33855391367238910 155730778980680810) (.w4 85785961206190278 347271932293221142 155166901366493486 17663403070923022))) (.seq (.seq (.w4 156293041869754662 220473013032130290 68891230339269482 43700611540255870) (.w4 70375193117870 46233680116908042 172062422202778922 22311159114830034)) (.seq (.w4 152349858149894266 179797632820909290 151226487975645354 303645913718130634) (.seq (.w4 83253892283863178 71849462202308906 266209703161301910 303645737510568910) (.w4 297735776751785066 355303027402250539 230640596394902850 0))))))))
def a16 : List (Nat × Nat) := [(1661,520005627848071197859334849092526973452294),(1672,41543263510887489020130785149899137082),(1391,2799022587191022359581366234412483328866787386),(646,435606628765530997706188524762180970979345),(1773,732373393363397157495149337819265500717073),(1047,42207532621151208950570798410059096081),(388,2832499566448400004899440130022075287155867665),(2151,549707342270449939189820801052),(1844,304927731041504752594682961801449608445969),(1743,174243349176567638163473364991236980744198),(2045,5071199155114800213777596918743070),(402,239472708870461365620189220422573605785973254921650206),(1468,275390755997917005896637535614034159913576765885784094),(1217,4888610421520091567205170820554782),(889,16070753724733277073606536029005020470143884008200567509229598),(2467,27119041271519015647234158607394385131456319813872117873123360),(2527,628941247182357444622677819457),(1610,2787904881698697489510035087448969679594807340),(1638,1786307931008413486619442281052233011610321857366358578618366712487943)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 634729809123725 172052805765496834 226662459338753266 230600103431570210) (.w4 114353961814918010 85785961060831430 179935518212689802 151649224455427062)) (.seq (.w4 76354869944193226 132932366861538722 17667178490958898 303645862114431278) (.w4 94226704595132686 56648039651414210 347274487744496530 154746097713221834))) (.seq (.seq (.w4 97188321806852534 355293252010026639 775467131415050 40744750566932498) (.w4 17667805451453558 71428532779451634 70166724271868730 194856672763904502)) (.seq (.w4 181907260473152478 171352605851980870 155025008596553938 111257761945723318) (.w4 179656048937870458 151513172774032342 139552277424672639 86626108152285278)))) (.seq (.seq (.seq (.w4 186270818325694854 179937455175827538 76352228615197686 17666611667996982) (.w4 266180833371817202 312087671829758802 155166257366762274 263251170744797166)) (.seq (.w4 362337750097529658 17668170629842506 177405030906926498 156299175083053306) (.w4 181908664916448214 190352080967636038 156715958615216330 355719767954362506))) (.seq (.seq (.w4 155024673603522770 360609859858670006 362374836997653842 80996892082771597) (.w4 77346307260879150 350793985954358922 71426755793063346 355296503161101626)) (.seq (.w4 52004325204502510 52989290011230226 171349247471978082 178671724137220218) (.seq (.w4 181908690686645202 156150384495235286 153197302580449638 172056203377972474) (.w4 57502711314354974 353860679582418158 172059072265782610 170230099210700083)))))) (.seq (.seq (.seq (.seq (.w4 230183302792680630 234015809294369954 186693473409246493 47922530311798790) (.w4 315927969737016626 119137949836712773 154461710617610222 51730667166041330)) (.seq (.w4 152916708007149570 50043625491211542 181908432837215274 70161694682976426) (.w4 148979897962008918 151514761920319746 44553307607503646 154459593463238830))) (.seq (.seq (.w4 13721907496949502 71430221940461302 334044300666803134 37517989073457498) (.w4 181908664919855246 151649224455558210 156715958615217442 188944753327677878)) (.seq (.w4 152353586178238334 205586342871242034 156300218923421989 362330126260709362) (.seq (.w4 132931185807529362 188949344654395338 126911608562323666 44407391625613657) (.w4 70158864276456690 126914653939503446 18226241585750997 114349215762813254))))) (.seq (.seq (.seq (.w4 114918492208963854 154462063115050750 179797632531108686 151506047379510322) (.w4 150809485309055774 92819038843604147 150662799214840434 135611172223782142)) (.seq (.w4 297736476804583162 224976574004790050 40748023654846758 634648325456070) (.w4 52144835016196110 262127061903672770 170232791905666374 230185016451339378))) (.seq (.seq (.w4 177827251963631010 362051855441269698 47641248337307890 70705930241314) (.w4 178953164777393686 151650216592872498 156715958615217442 355719767954362506)) (.seq (.w4 152353586197369042 155026400179590450 109251348605376210 252139446113996730) (.seq (.w4 5699896495086591 1055743848284830 211121281893038 148412936411481546) (.w4 359760761883001622 236939054261283042 194858747339145734 152916695070216494))))))) (.seq (.seq (.seq (.seq (.seq (.w4 55666446516816306 178952245821769290 151649224455558194 151509672331908386) (.w4 36666868238586654 303645896458184682 362328683146806831 156300029675505130)) (.seq (.w4 55666390631259902 151650195115545594 188944843448585922 36666868258246866) (.w4 279161330493530550 44544770270499162 126875964736341550 179797632681054518))) (.seq (.seq (.w4 303645896538788914 190915052397209470 216636452948218630 135608831508940998) (.w4 194858781620248082 152914066473290518 334048952211539950 153342012643544258)) (.seq (.w4 178953164777395158 150102104220439542 155026400197284054 39871679561404710) (.seq (.w4 91308060538897350 213853931550083253 213890344274692166 155168395951800977) (.w4 150665917572515258 70158756815768098 156149598536536858 297731868186190262))))) (.seq (.seq (.seq (.w4 287040504998958955 139545740451063550 84515161813616818 86626563406759918) (.w4 193309376409575170 213859699585254970 40462768828121658 633320893515426)) (.seq (.w4 52989290059989002 255091467246577714 17526548350570798 205551656571044342) (.w4 171352541553300786 179937502554821406 70161694682977270 148979897962008918))) (.seq (.seq (.w4 86593970238330106 150808742149689274 279332786777297914 324336368768853225) (.w4 362617236243021838 57492116596270614 63831728967192922 303645909310711094)) (.seq (.w4 276201801959710990 222156326677188362 278454663482509506 178952395905507166) (.seq (.w4 282567970796277882 178953169168179677 326554789236510858 156715250196225794) (.w4 303646360394600790 282539138947784451 156150384512274114 355718677028737382)))))) (.seq (.seq (.seq (.seq (.w4 155730560067768658 326554682075586306 279296215107700110 171357158609981798) (.w4 322646389640044291 63836131408936966 276736767750898638 382740352176034858)) (.seq (.w4 97181810770121058 155031498192783342 100989367908633014 150101060443512578) (.w4 156150384495235286 156018361683874150 249993488410284806 129693592241904414))) (.seq (.seq (.w4 109567474088740858 84412817103328214 303645883611292057 77757464689154387) (.w4 156579082382681882 153899018561849110 178948861356344850 156713334448656598)) (.seq (.w4 156018361683875066 147431785589572086 119389202152624902 84801795011841358) (.seq (.w4 74946520265597298 212269605238542674 44827263358543574 151084719648084314) (.w4 152353027833136658 152918911279505454 120545655414397766 178950776728784206))))) (.seq (.seq (.seq (.w4 70162265912185926 335172094654484838 17667315927951230 76354663857721686) (.w4 279298259631018294 190352682193064290 155699474291429058 303645741808164342)) (.seq (.w4 153898391496597551 303645913842648594 282644907688137478 109566331681184542) (.w4 190349740216492078 154464622737952450 373842800285523714 67766468938406722))) (.seq (.seq (.w4 51863544759780978 272968220602991738 188944753254273226 358679334275482102) (.w4 275917072484597762 156571536042690426 156152300068081834 67810513655767478)) (.seq (.w4 155727068450460845 131522827383279730 183596720104607194 129693252806056734) (.seq (.w4 132932366864946142 180501594951976906 303645896409289042 58197324458397287) (.w4 40192048405488594 11496729678082 0 0))))))))
def a17 : List (Nat × Nat) := [(402,11843381705805690052625),(991,68463274112358752858640147907712098381),(2574,479154793604974237587802560650838551404576),(2665,2596462900193642319044760224137247),(332,871611946611468533410162122784),(1662,46953572468141145469092468946114151900693919948828),(2244,3925105396462877766149720035422450614800744479),(1791,328070255082417784162242890859667839410234),(129,2164123171843465359154117846707640183132496052175589548049),(648,792320314938127972791988191277),(1217,628941247182357444622677549121),(2576,23021327149640019556976329637784195088941951713296),(2009,76472195965997706133004433),(2719,12756615577603501495372451050712096138495870668562745520160772),(1984,5152286699336646243852213858476097),(599,133897758826714870427525267),(1620,1094414559971487931871148531770),(532,626467180787776609983443132492),(2059,5152286699336646243861010622603329),(2656,58492887823618160510571755385326673952),(481,23021148743678929772487135979524036169893178351633),(921,411579324414854650027781168066615798560158929622769681),(2676,1967820065583455092706945977539196938520696638879857516548)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 303645883611554193 33999599091229075 152914904025473426 70161694682976426) (.w4 303645892410020098 346577559592862198 150101133420070486 335168469683212502)) (.seq (.w4 17671821325833226 253826946477957390 207241683399545702 346570817735168114) (.w4 41730170689881550 70375187087378 40181783471391878 148972772589113558))) (.seq (.seq (.w4 154037720168600826 303645845130513742 493846238104911 253821831968920474) (.w4 153200248855397626 49509743893353722 24137735716410161 149816566083551238)) (.seq (.w4 187818789020044314 179934152374294926 49510177805374462 174449449254721805) (.w4 195802532887332214 196971699317181606 58478198250083122 49193483853168650)))) (.seq (.seq (.seq (.w4 71620775323418 148975259391165822 154047409645490434 156011562717352050) (.w4 155729426318692630 17665207042512046 71990569071216586 147431364814638694)) (.seq (.w4 355719231200891174 195802541711888742 196971699317181606 52567223739159346) (.w4 211129909052562 6544497226219522 302657478461560578 155735168511709298))) (.seq (.seq (.w4 151649224397100206 188944753254272706 156148782493934902 129691792497248678) (.w4 154463892718166286 156722048973086466 32163250328543670 207520091882459438)) (.seq (.w4 155025399471211614 71855273198555462 151082825508258834 274234729294528518) (.seq (.w4 57496690955986546 156572523855024378 71989877566803278 147431364814638694) (.w4 178674764973539830 182471640640066554 151226487975646278 335171111109724106)))))) (.seq (.seq (.seq (.seq (.w4 171352653211969406 52291468558049718 41730501570789394 77768554069434494) (.w4 154464163084707610 332777487148197162 171352653181161690 151655499408680246)) (.seq (.w4 156715958615215810 52291331313082806 41730501570789394 77768730163093630) (.w4 369260506952574746 19923440641448149 322226199992799546 290132516269919994))) (.seq (.seq (.w4 150101283943287978 176842063753579886 156574473873068902 199746133438435674) (.w4 38529028512613322 341369191454806065 17101746043032786 217062805920747858)) (.seq (.w4 182612352504765630 155730087574443018 217125846217073078 217092353972316049) (.seq (.w4 359098026155249778 19071104663491802 20056318362060714 46374984547108018) (.w4 492592008331950 58476432854679554 58337482126329474 369229570315461910))))) (.seq (.seq (.seq (.w4 70161694682976426 156012035030319590 335172094654489014 201757645974046335) (.w4 213144232067090 272970776459282254 303645832001422698 297706473108211658)) (.seq (.w4 217127280615692314 101122761069370193 35255808409669954 120969379714245046) (.w4 342664617805549250 105485739051653969 151086441976109146 179939035970077790))) (.seq (.seq (.w4 132932366862586870 201791640466428106 12737999161201457 342631572274216966) (.w4 153198264515368986 131663977065686326 62388049905652050 175153141047560066)) (.seq (.w4 134339209148174582 41167310983339690 211125560609594 40322533844919930) (.seq (.w4 156574473925100614 109426045142772182 71850179455290622 274231765688061546) (.w4 57496691039736930 58481093058040754 182612459732800470 70161694719021226))))))) (.seq (.seq (.seq (.seq (.seq (.w4 156013014282863078 58521839391023542 276201420585903777 332778376184270582) (.w4 131942256618573506 28644848467386638 51268293676962130 290141385687105694)) (.seq (.w4 46374598057731954 172473798422495246 153898223835219586 152918911161541910) (.w4 129271366991944478 36663157388412910 151649224455427030 156148765234106050))) (.seq (.seq (.w4 188944753471721810 58477274944963374 290413901055166087 302238452836409610) (.w4 277050982299013470 109433960813108906 220610125747260186 258888789592180730)) (.seq (.w4 190491581471858290 182612352358360394 70161694682976426 355718728445530470) (.w4 94227775153836374 58025763292254538 381609706260334202 35546633319426714)))) (.seq (.seq (.seq (.w4 58764633895412466 28649165028135258 150247424295371554 153198522380519038) (.w4 151649224455427030 156713334465695426 156159099004322278 299810710997373266)) (.seq (.w4 31037360076687866 303646626704593082 222464527734011 39759566711095298) (.w4 155588478129607930 155170522237569018 150097379613286670 17104387346600138))) (.seq (.seq (.w4 153899490908508502 35539117202542202 129274837205586274 156293041831743122) (.w4 178670298209004126 303651986800710722 40323315745069843 70158769941194078)) (.seq (.w4 228321663005557222 155027087249706494 352340826916719686 133075750027594554) (.seq (.w4 228391025760341698 195845301370430901 277045072424147290 243837970134797466) (.w4 130398061255656434 152915286243613714 129271366991944478 179938331416267806)))))) (.seq (.seq (.seq (.seq (.w4 151227011990361086 154882127919515594 133072056356644734 303645883631735130) (.w4 120966957468523539 346435676661261663 70161694682976426 17104365949888058)) (.seq (.w4 358644654781698354 339113762448015362 2614151444109290 154038669524541710) (.w4 70162253011292374 355718728445530470 344358716170637654 71851223100103597))) (.seq (.seq (.w4 314064074079806334 156296164295779834 151082838421082438 199785783256622470) (.w4 40322731423631006 178953169206181894 180497969997745858 359096454063264082)) (.seq (.w4 2610315766334938 303645857883554278 352584624546799 172903574362849894) (.seq (.w4 322650568494875994 218635690367854558 156148765446045770 187784335986463026) (.w4 176560563212456806 71642262344558 132931185913305158 2608340226736614))))) (.seq (.seq (.seq (.w4 175051517678133518 170091517823887545 132931185718661854 2608404521748426) (.w4 353432209456828722 177542319694087514 218641028951905190 17108690840916706)) (.seq (.w4 153905710053921074 111114822171263051 156011562583523402 2643524736192866) (.w4 370778962834303241 70388071860122 64670102150382718 2604762409404202))) (.seq (.seq (.w4 17104387346600926 303645896724123954 92115715156709634 71428847423136970) (.w4 381616423687884522 152913001464142630 101131200635275386 355300982874902214)) (.seq (.w4 156293613082707330 259873849010627410 347832915244812450 14708478493656658) (.seq (.w4 356364362907698 297730158763376654 40322529549555850 36663290712753270) (.w4 182612459732800470 205885610 0 0))))))))
def a18 : List (Nat × Nat) := [(2148,42041663164562363966131068865510268986),(349,1277592810743969539107166879772),(2527,76775054587690117751791681),(2623,167628393055441641496469054109353317731211054470537220),(273,792320012116377257125983002641),(1542,344405803145083847153558899939084907716621),(2434,6021545609406413332061797935363004180801757213),(1085,6021525185650826661928456911488034498381324305),(1567,1557204808612358881835408209140519449636270184317055410234),(1088,5152286696917872141293186932285457),(1342,8843625819731507858573534125563959),(1732,5999246222511970125492832400522512513062281233),(1796,732329861146480724581763633484114101223441),(2391,735052120649857227086494121863229950238848),(2446,404099176715285389566975654006660606516511910285148177),(1208,2230312743432834717561681740476705960104173573),(18,2832499566448399980133688057745173818703740945),(1570,258732168541335809732239402393343984986990069813213081880737050624748030071454066599247716369)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 132932366836111497 154882127919515594 180500358004156286 221068085188825426) (.w4 77762232001435673 303645892221671046 71431007930717831 120967932255603514)) (.seq (.w4 359096471335280910 132932366853146786 154882127919515594 156013014282872702) (.w4 220613521875771830 120969379714239290 347871904907988678 41730754940836341))) (.seq (.seq (.w4 155022345641986438 170085865359743046 86634539371669110 131662100158547954) (.w4 179937648658943686 156011562579727350 17105796175565058 156713334656143666)) (.seq (.w4 221034850731888982 46239753529759367 352477041908843906 151651268878870298) (.w4 17104387346599618 303645896724123954 353855856364032258 77764950831728002)))) (.seq (.seq (.seq (.w4 70162266086385442 17104383304208742 344286944183390550 257624742231085046) (.w4 221032978045538658 303651986800709314 143773851124601090 63829203496016914)) (.seq (.w4 303647876518707274 67489009740842775 77764950935666690 63834739891316514) (.w4 221028305236854542 156713334448656598 156159099004322278 249991710153712054))) (.seq (.seq (.w4 381617140933795294 71428220389363594 182612459732542194 156715958615216330) (.w4 132931319032778926 28644848467386638 76354817558684086 132931207100308406)) (.seq (.w4 353153161136640342 29211045421056834 10344211848168378 336435042830583714) (.seq (.w4 40186684028296118 230176164359635302 180079077568881626 148408203450061014) (.w4 153897562495979778 182471606469073858 71428259042892574 155172686811566326)))))) (.seq (.seq (.seq (.seq (.w4 297734741803205410 156293041855464214 154885662737498926 156715958615222142) (.w4 5569830832808374 369658328417773622 42996717928777166 68891006992973834)) (.seq (.w4 153898520197269422 170227715486981054 221034957849174770 352484755528811466) (.w4 17104387346600150 153197521672278322 152915226253004414 303645892453273294))) (.seq (.seq (.w4 130573261588206550 76357584608107729 130538669798265142 129279029085671118) (.w4 132932126343105878 303645892243296614 274231220483034751 156575208457183606)) (.seq (.w4 35255825344045326 190356719559185366 347806717012414146 297734926300811510) (.seq (.w4 132927406034330354 154886388526548938 71433541877573502 50042933075349118) (.w4 156581070951354714 35537257619988750 71433881240536042 151649404816789118))))) (.seq (.seq (.seq (.w4 154886371347205826 275181650535196542 75262337642993590 223280027726979041) (.w4 153901191817269558 302665179406208166 75226367323474970 156573541817065842)) (.seq (.w4 150942032183501070 180079077569139670 172337583674955042 48624886313849042) (.w4 359524889938170650 132931185594795250 56648013881608138 156159099004326146))) (.seq (.seq (.w4 306146036867076454 134901626551338994 95075885232887202 219345201869425378) (.w4 129270001069132726 86486233972149278 180079103338025978 151228240351138866)) (.seq (.w4 155730092016345358 132931288729194822 156402246905172314 252413662614854678) (.seq (.w4 183879148731437378 117168071746852118 297737868295998350 181908699277238002) (.w4 155730800550285514 155024673583468870 378205322963132854 236515067989395326))))))) (.seq (.seq (.seq (.seq (.seq (.w4 275923699320694778 172051663601469002 48626943309457334 55391606212887014) (.w4 357693412984034206 359941381502341474 156294231461396558 17100964527155182)) (.seq (.w4 303645896458178774 33575290653681591 349949384760434498 179937545508820386) (.w4 182612442553979870 301250735007015350 12571501469439266 36672121175869342))) (.seq (.seq (.w4 109257481551808458 211746245030252474 327852731611155062 179935965122209046) (.w4 154886233902093310 76359353970265798 151090199184379586 186273489961419870)) (.seq (.w4 357695006368531222 151227892633112886 359656380376748242 322644748792440810) (.w4 48624886020122614 17104387346600730 303645896724123954 266180760447292194)))) (.seq (.seq (.seq (.w4 349101532617575318 155169821946612434 155449308296061298 34135655169069410) (.w4 150942032183493602 190352128213592054 303651986800709314 251994697097711875)) (.seq (.w4 178671857308343694 109395904314155446 189934794799648606 301251469539874718) (.w4 34137927075303754 150942032183493602 190353004412474326 359980577377029826))) (.seq (.seq (.w4 313074127125548069 178953169102902550 40154924064642098 153905027279161246) (.w4 109151133058797894 97180380364736494 251999065072537910 94227139622147186)) (.seq (.w4 151650139281100990 154882127919515594 100990003760009558 301257860359196966) (.seq (.w4 281584586600816910 141941559085439973 71426472346455538 182471704988420822) (.w4 125648974182683718 72270897222191349 154745642390196030 31878018304248746)))))) (.seq (.seq (.seq (.seq (.w4 180079103338680506 303645879384478822 155167829082706078 331758013479846790) (.w4 93524384013422518 139971234116870922 182471614802103898 154886371246543942)) (.seq (.w4 297739350087247742 151512498420389154 31037214116222030 154460366424180742) (.w4 303642099786256642 129271770633244251 31881776458041350 151509457600054150))) (.seq (.seq (.w4 153197470078667574 244778646382387638 322650813188089714 173881237790064642) (.w4 39769591472391286 70162253170283586 172197567760761318 251253743235433830)) (.seq (.w4 141796848719437902 104359027378294666 155447972631355534 182893981958996870) (.seq (.w4 182471705065624562 150668567431156806 359944718695860170 156159099004326098) (.w4 299807004440596838 31037360077998586 99301050737430854 72131018736733082))))) (.seq (.seq (.seq (.w4 94508807690455034 31742795644079822 281550097901490362 178671724270127926) (.w4 181908699276579794 156153025953599658 153197469872099634 151514890717176246)) (.seq (.w4 91132270984931198 220747710664090186 303646704016363870 106331358021883170) (.w4 144893613604966586 356103812119727978 172335071256707074 12606017915687710))) (.seq (.seq (.w4 356146060495749402 351739137521428490 105486031170504658 179799552484510230) (.w4 149965060379448318 155730280836406007 242852386804138590 353327192030782418)) (.seq (.w4 61291736694720266 70383777285594 288864079261008250 180079107518694278) (.seq (.w4 172337802684076318 178672733452571422 72131207731811294 155032567928261906) (.w4 117447626694141182 132932109137941782 61335627087020118 0))))))))
def a19 : List (Nat × Nat) := [(534,89727676869284645251217198000536420490),(1088,76775054587690117080031249),(1790,39216871052594243739346745239609442348),(2557,61662596286191278293000253),(2224,626466576287991343764426874938),(892,71285003632472320355389875541008154771),(2000,5152358504694628074361172450091052),(2194,1376666099625374271342964645945),(647,1262775918427212800223059099838),(498,943348092778379280420071251980),(225,25922481481476807980960517438239383564),(435,347125901314152349732634696687783919403053)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 303645703139173041 144752215679992415 326163898968510094 24418605258581070) (.w4 187673838306787342 356146997067579682 152916536151049690 109428858413586334)) (.seq (.w4 155032567928262398 117447626694141182 132932109137941782 303645857740951718) (.w4 156152093853261843 360649660132303986 288863697008531194 133489600103911778))) (.seq (.seq (.w4 152916540430421174 144050280548997022 155027070346930166 117447626694141182) (.w4 132932109137941782 371627999241937334 100983913306722594 268881752777887718)) (.seq (.w4 217656347747882306 154183727565840754 178672733452570322 120404913553347550) (.w4 333200734899736574 189928824752638370 303645187892646098 64255259956257139)))) (.seq (.seq (.seq (.w4 49757932924113190 155025399462561758 303645187804046590 100988086842000750) (.w4 259140132173449326 156293424056438134 52566970317086870 492604875933350)) (.seq (.w4 12596402504663042 9922961749771450 152921466737328194 150101992548276126) (.w4 335030296326901974 86774830050513202 151509702382258170 2366619445695538))) (.seq (.seq (.w4 150241901063903981 371909956613116250 2755623400313174 236936275676561474) (.w4 61300262462624098 155588787476964658 178672733452571426 155026464537777118)) (.seq (.w4 117447626694141182 132932109137941782 70731249393181110 246510075428243151) (.seq (.w4 131422896289287830 154323434262040549 365147423215257294 191757600430031650) (.w4 150107283874190650 114494020697134370 130256941497651450 16117326596868098)))))) (.seq (.seq (.seq (.seq (.w4 100141953686119478 333200734754117534 189928824752638370 303645187892646098) (.w4 327534205079720926 71006841172070250 365148183424468686 326162013473934138)) (.seq (.w4 133496738426323402 212729380291546294 144047875367572438 71849135963050294) (.w4 181907827408440586 156401765868834498 364020732775173106 103090702297795094))) (.seq (.seq (.w4 180079103338025254 172342321027944650 327534205062025390 71006841172070250) (.w4 135848732449769434 35400252497137930 156573473142938142 121395045327901822)) (.seq (.w4 156150960014565286 151649224455563622 100139389590376650 90709475327938122) (.seq (.w4 155025936230714266 56093155582354686 61293493534269710 189928824752639998) (.w4 178953169102902322 132930631634718930 284083256872962531 235243792067793246))))) (.seq (.seq (.seq (.w4 184581994221211614 285067487346496646 15837732850306562 89021016212832666) (.w4 75937927483164366 150102018318994046 133494212982542550 178672733452569782)) (.seq (.w4 120404849128838110 72131207764052858 117871217838984466 71849135963050294) (.w4 181907827408440586 236940647961530050 117907416030056774 110695753692287305))) (.seq (.seq (.w4 39340872111958478 154038261241553358 104501749215470006 151509702382520322) (.w4 134583413604029490 304630294441956658 32302442736586602 152917090187026030)) (.seq (.w4 144048940519200670 156292955920205818 90712847047921978 151509702382520322) (.seq (.w4 155695084718724146 246511621633288646 376306126017204010 156574306349556777) (.w4 260296134489739566 376266449103423462 326159217650377682 101406074231128522))))))) (.seq (.seq (.seq (.seq (.seq (.w4 150240865999981390 172336548571320534 178953169102901498 333200734721871434) (.w4 189928824752638370 335029647795884242 303645879433634062 134478671031340619)) (.seq (.w4 154323430093031378 292913899758096730 246506085457138818 114494020697132842) (.w4 281410245376249835 156293355364883414 150105797866620622 114494003497997602))) (.seq (.seq (.w4 296895028288063183 365154522504827226 156434462243357462 95073810672460182) (.w4 75931154275437530 105485782054802762 180079103255977790 133494122788622506)) (.seq (.w4 155025588413598902 236940647730324734 72131937894205134 100138844120091922) (.w4 181908999867009018 178953169028585374 99475486431973586 156570947571747737)))) (.seq (.seq (.seq (.w4 191757145302700326 178672733452570322 333200734721872862 189928824752638370) (.w4 303645187892646098 377783900925526794 156570956444010046 145597349114614102)) (.seq (.w4 155730134738076686 133494122735932538 184480929399246530 191201174559067881) (.w4 274087244438775582 133495316788089182 86774830050512054 135042016097273550))) (.seq (.seq (.w4 212728297866201886 90712846931529410 151509702382520322 155163916449551410) (.w4 303645900908470542 90709741637241363 132933049877467482 144047875367572438)) (.seq (.w4 151509702382258170 2889831248663602 15834030527291854 107737813802750274) (.seq (.w4 179797602591121110 91695088783135742 155025936230714318 117447626694141182) (.w4 132932109137941782 56093155646046986 339778280727453966 346998939833533454)))))) (.seq (.seq (.seq (.seq (.w4 20347349805897542 52708042705274626 70375187087370 59463407804548770) (.w4 156431352572085910 90709990664112686 61294210717647626 335032821884587594)) (.seq (.w4 144048794634228022 72131018777102754 117449027083503610 178672733487042810) (.w4 151649224454902750 155589998654328514 172197567741370806 39899518219488531))) (.seq (.seq (.w4 347697695663296714 59885736373197182 492604870427206 40181792061587458) (.w4 71003697136734470 138418658372846486 266209711865662358 35396541357429090)) (.seq (.w4 56094113400557762 71002928478884858 34032554347529110 96901091613674185) (.seq (.w4 179937631331355674 184160615170511870 144897362914287886 179655958713667926) (.w4 184019877682156538 52708017013297175 70383938373150 28359830154585394))))) (.seq (.seq (.seq (.w4 144894021587011554 150943921967932514 184160619214343798 266065207496868646) (.w4 303645187864465758 150941989448614863 33888170457637302 17244244596429101)) (.seq (.w4 179656117813185934 151794647749432314 252556739937276050 149261489051994182) (.w4 178670843829754910 155163946490467294 95633702604054966 86485366404352018))) (.seq (.seq (.w4 86907596047457094 86626108184663698 126597444623213822 152218465381355202) (.w4 364440441286370258 267049472282788846 255794111247225186 340095016351502630)) (.seq (.w4 245661918135521610 119278760262440594 149817635552300066 99151744603719678) (.seq (.w4 76352731065682342 34274309631315470 179938331490586762 114494020693332990) (.w4 89101090 0 0 0))))))))
def a20 : List (Nat × Nat) := [(2052,699662920663829315908681796193388675473453),(1018,694247479716416187912840611374910399709359),(836,631418336186747814299394646070),(925,96718788228420168508112927),(2380,6511267537605847248638254063820841),(241,1563331049605238666712429582228100928248229677321133826079),(690,4645167032682859879390232334254124),(1890,6511267537605847113529715486892073),(243,190836309599008896693933386659419642951975598515626015),(240,131781363847581082958929979),(2251,190898215203627134806053405909060414970832927960241309540252393505),(679,438002524641447492504129194109875323450307512601244932371056860464805695773211197398678110249)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 153339075014232733 266065207496868646 132931185723380062 121390796448440758) (.w4 126595701118669142 155026898252136926 154892590435206238 71003048818051742)) (.seq (.w4 133494122788622686 28364185354702530 329504564398723386 123501361775316482) (.w4 104218302774579198 144613385125956502 329540679655267751 183736560010334202))) (.seq (.seq (.w4 329505414654137454 184019873219284818 315885316284780375 28367316479181962) (.w4 16400532377110506 123782849710694323 156293089080707070 155727063838826418)) (.seq (.w4 138982919230787898 250306354086743026 143632775455253630 71426914696236314) (.w4 150101979642400598 184019877570482390 117731077523705870 133498774241873078)))) (.seq (.seq (.seq (.w4 243130034000465602 155173034524737562 154464124520571286 151929874768792562) (.w4 137860455385474302 117027432895154606 144189965670483966 267053234825531378)) (.seq (.w4 123499330133759634 133494135698952206 151509165508595394 117732524850091086) (.w4 303645879340175634 922213414116775 302519966724981538 107598523718635822))) (.seq (.seq (.w4 333200640213061818 203299509096488870 119279232708839854 71567192591633662) (.w4 143908464991735818 178951567017316322 133494212982940086 151509165508595394)) (.seq (.w4 143591634910908690 154182134136899566 123782849710690127 190918591435048958) (.seq (.w4 183737470549954382 35546902891172974 177963874865719030 43700637310065630) (.w4 374724942262375326 70866576125526482 55807179440457058 340068392945520986)))))) (.seq (.seq (.seq (.seq (.w4 238909611095560382 120546063454643746 119279297135186010 71567192591632386) (.w4 86626563421047210 374718293962853902 70865553927767278 267054162433872214)) (.seq (.w4 182612459709337386 133494212982542550 303645879319596738 184019873274728658) (.w4 17109110814772498 266066586187539554 155165999368438678 153337219764003986))) (.seq (.seq (.w4 156150414560530646 125329312579391838 100278099777097114 119281225683898586) (.w4 182892989730719730 333198655890591074 77515228591100214 239616352172835381)) (.seq (.w4 175997454046794998 46805061249995994 322225345416338242 20478900195109386) (.seq (.w4 33426426985251014 633342337418042 40744750566932494 33857366818227330) (.w4 151649224453198014 71148051121639106 303645866354344854 101126346114957814))))) (.seq (.seq (.seq (.w4 66368528770240682 377107300791944314 297731236852334674 254387788398529338) (.w4 28218405460709706 284646305543947158 151787745716281554 120546063454640774)) (.seq (.w4 72131143316474658 86908055563339774 333199867075430814 133494212982542646) (.w4 172337802684075714 117732490479472850 153760480029771750 47932669392953782))) (.seq (.seq (.w4 345299649207009302 172343008104088818 155410259516134170 56234653482683466) (.w4 139545997971882990 288727478010978054 75368749750880454 71568584195639650)) (.seq (.w4 134901020856099086 121533330230550342 155163967966350158 179938331490589614) (.seq (.w4 182471705065624542 151507400311246530 303645883653358034 90849143525248895) (.w4 13726618868322618 178953164677515870 151507963093914674 94224596987186659))))))) (.seq (.seq (.seq (.seq (.seq (.w4 155174104178828886 156571815179519330 191757145255907622 178952468955074678) (.w4 132930631671681194 143625654161181878 303645896509294574 287706870275314802)) (.seq (.w4 135604141363890802 249319555323465450 154460280525228566 132935824310211538) (.w4 125047438192611590 48625109514224443 33851886471942450 303503574129778702))) (.seq (.seq (.w4 32306982437850366 155166106841845518 329399199017670574 150801333343815790) (.w4 71427189568638846 181908664916577762 132930631668928682 183738372498984118)) (.seq (.w4 16398088670876778 297698789678584150 359937172324944694 28359589846385758) (.w4 151508521280671958 303645905154282606 52290271551193895 40744750567456790)))) (.seq (.seq (.seq (.w4 108583669134038759 280140846258262322 27937506259833162 180079107502971506) (.w4 303645905049030858 34835493190992338 206258058557457346 106047134240018702)) (.seq (.w4 154743838513630242 107455256417079618 99997041486007258 90856101198634942) (.w4 179794458535203130 114494003497997310 184160615058838298 156290335896045542))) (.seq (.seq (.w4 153760479956504034 303645896537738514 775518974937919 28650616589330458) (.w4 44405767948936246 77476487819759962 155590754573158374 156433311207330594)) (.seq (.w4 23399779901575442 152209090729673710 155726093471915802 271982087816286514) (.seq (.w4 180079107795921210 154181975231111606 14711618211221714 6544295399063866) (.w4 6685037185270446 172338515845785174 252280497286579579 371910411683172658)))))) (.seq (.seq (.seq (.seq (.w4 174733698718827534 155168512063767930 60312711971411790 774505048900822) (.w4 6685251887759366 345304820062552250 154469347083364458 303646626703938554)) (.seq (.w4 149116628223725782 120688600610407639 100418381999574334 28363339411819290) (.w4 132930631810877550 28399369726790838 28363317671822549 303645905154282602))) (.seq (.seq (.w4 101410140373356782 287778599450380822 151227007557902797 128003316280369615) (.w4 235564024951148094 180079098975951737 304453634957579374 269873219927344702)) (.seq (.w4 300549684664012990 303646704016624090 353858403217116866 46232653872568058) (.seq (.w4 40321292561482146 359936210257249398 106894866477158706 155164066633030182) (.w4 143208101864218610 143626384410351250 73256600818224470 104219445280313230))))) (.seq (.seq (.seq (.w4 71568584160511998 134901020915076866 156292681068518858 151227982649295654) (.w4 172336548571320606 156435299777188050 149115425626595766 120125650656985895)) (.seq (.w4 100988232935509306 13726674707743686 267194856954988526 154743185694597038) (.w4 16114925744754982 303646682510852538 182892989774368982 132930408361301102))) (.seq (.seq (.w4 211494938247611 154882836445724958 28222511538439282 155173021647569858) (.w4 154468174749962570 119138061436525630 73256600818225138 117025401330404242)) (.seq (.w4 135604682587441138 156574156159520506 71003057225797978 149111843532771618) (.seq (.w4 154182533605037010 182892989756673746 132930408472580446 6973281176683303) (.w4 206434830681309214 0 0 0))))))))
def a21 : List (Nat × Nat) := [(679,39280700185878989775059934639765064993864243847233),(877,90392676354296135120960483297611808958),(981,163214431502472240390996168),(979,42540468496134736392587235632673783998),(984,42374193294774848605464916129761263806),(1092,631424683047300791102561853494),(718,1064701280347551266255966298254),(1465,6510970429577976732263967743287328),(505,631417127260928199670219939894),(2044,70457035077921490036956075973231640710),(2163,316945293452502390466148565004),(1673,2942744668796087946957235886650217376372946614134038986784),(759,16086592257206858752147),(846,10912567786915096646670080560750737),(110,2843682610974355438239044382696405762717261855),(201,347129224972455497831656343080087910359071),(1466,26566662454017590561809243887677496485966878705002652404637702)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 39345974400058497 151649370649602378 151509165542805186 303645905048896302) (.w4 90849328039110987 307409139389109238 95633590892170802 371903359301916662)) (.seq (.w4 88034561138688910 179797589707264130 84517635720155338 103233428119948178) (.w4 106330232697194478 28644711083608066 126175232322244902 203302592749179226))) (.seq (.seq (.w4 151506549833534782 86907596047455310 153756571608491262 71146857105132818) (.w4 150949573385626038 327708442167415114 155165999589821298 151227059232773114)) (.seq (.w4 103233591327656994 71990285538494446 28644135787235750 156434487934259494) (.w4 60025776896582070 34833243516633782 297734900409763386 98871158718140578)))) (.seq (.seq (.seq (.w4 95211683535854154 371903535541584794 114494561859212242 72693242926797926) (.w4 100278099777096286 133497215167693614 121250115845426690 71568653002807942)) (.seq (.w4 120547240227441054 155032511839406078 132931305947595558 303645823524079590) (.w4 316879837484059231 154886328351656606 93383878352241130 121250060090278702))) (.seq (.seq (.w4 106333376755211274 103234686571056482 72130542021052434 87048320605161470) (.w4 333198647314155942 71146650828214582 151507499124986130 114494003497996490)) (.seq (.w4 251818145136447814 497982441457318 274228235470442746 155728223587345506) (.seq (.w4 342909220478329106 178953169215098382 180500534093615274 32300114842297730) (.w4 297915345013770210 222576945736913713 52284193838799042 211125560214674)))))) (.seq (.seq (.seq (.seq (.w4 28219685389928098 225115026681403587 52716022924381642 156158991485960726) (.w4 337844921520950634 32300114863787714 303645866377938914 225115026681403587)) (.seq (.w4 633535802938291 28223280277562978 177264142111705058 322225272303845942) (.w4 41165932298568258 633333730312726 59885624508874758 28219681094436526))) (.seq (.seq (.w4 28395422576870294 28367535598935525 251887086621236214 88736693945573645) (.w4 269589550363911562 326164405793398150 132931185745535954 156152974382010654)) (.seq (.w4 41588393955500470 775990042133918 194015683655698150 189088806439162666) (.seq (.w4 155588787507500238 303645853588850162 363420825679888622 70980972254602) (.w4 151646089288418778 32300114842297730 156016596285851618 52820834160151826))))) (.seq (.seq (.seq (.w4 322229262122551134 29636684341679362 353328789805926210 60870894320026718) (.w4 633947948254698 333760764139610386 71003048596541642 251851103566628338)) (.seq (.w4 155167842197639518 132931185722461458 223043001208606890 172897282259092625) (.w4 194017238638073050 20619972931950406 53552781160284706 187819501983138339))) (.seq (.seq (.w4 209664659167581578 240073581702354081 18789079913273157 62559739866841102) (.w4 634587899828902 150103336871199266 28221459279188182 156290615119774614)) (.seq (.w4 223043001207558494 61583262015235889 70383834832290 210756156245345922) (.seq (.w4 223003938496123798 71003048596541138 156437404192671218 117731644355978626) (.w4 150100588068802846 172867626804646234 41166336266802570 357188972642838))))))) (.seq (.seq (.seq (.seq (.seq (.w4 59750393168592902 28224671846303390 44826524342354838 156017816056568822) (.w4 151649348949184826 303645900827594434 20346400584408055 352417137361174)) (.seq (.w4 59743065954517010 59498587881408174 239610820550664997 155731307397060990) (.w4 327708442282760870 60729461037532938 633342358259282 20618675551928330))) (.seq (.seq (.w4 322219078756270658 151227059082560674 148693926058461154 32306939422377626) (.w4 132936867846885726 150100124215611730 170790217430311350 20056344277615146)) (.seq (.w4 337840914175164678 28221459300683458 156434487918003094 155170766756581506) (.seq (.w4 68611300485996982 210754983719010874 18793864371180438 53558300164032154) (.w4 151649224431044578 132936867944927518 32300114828136786 71046513783804254))))) (.seq (.seq (.seq (.w4 188839921803007137 8943696059630857 148696546143048922 34833076003967107) (.w4 148127127767810138 177123525952176987 47922675096982446 52570702539729418)) (.seq (.w4 178251052396286190 52717083906221882 37367007934087170 357020438810530150) (.w4 189928571416546561 155731582280735982 280002001679524278 148271670739675242))) (.seq (.seq (.w4 85780566484652326 104078016439066314 109145257328183282 180079103338025978) (.w4 303645862151000258 242429650542569383 25545462657913178 96053337950723146)) (.seq (.w4 345310111417041102 87754589297247586 85785832225706102 71850608907329226) (.seq (.w4 154890692186278806 156571540307510246 156715924319571470 184019752880112674) (.w4 180500589929108594 109005756825280950 150805714350969030 124632332873863362)))))) (.seq (.seq (.seq (.seq (.w4 104365375339964286 34833608800145762 359939002088104206 184160619350794678) (.w4 150805714350967834 35122126303105218 138981841162013598 37370461196328110)) (.seq (.w4 179936201121009982 181908699276186682 184019774460862902 152669596986315890) (.w4 156158106776315473 207520104635896154 155033242161192726 179934019210776934))) (.seq (.seq (.w4 172337665306203126 109284843779461458 178951055847792098 154887114396996562) (.w4 266206030964261858 152633136935013262 303645737650558062 117728036582500263)) (.seq (.w4 154997328742917374 156722048848437666 154892504559199486 86632138455581666) (.seq (.w4 71426459398114190 152633136970271782 178953164776214722 180500589958468718) (.w4 212718090428854 211328310307793090 156290692404413210 288694223238795606))))) (.seq (.seq (.seq (.w4 295621394318956410 135603617376308478 213290771077861114 281549921939292550) (.w4 117451230301589858 156716744695285786 154464158859987066 359945393004941570)) (.seq (.w4 194818096411251462 211323847883300526 100138844185239822 154464120149444602) (.w4 149256755880727878 207520044505174790 179797602592432546 156717002396996658))) (.seq (.seq (.w4 155307875141093498 373976919087587766 156290692404413210 156152918545997566) (.w4 132935824289502258 121252842269806802 105630220717100742 179797701307337638)) (.seq (.w4 106331358068151294 154459481865097019 27943888539160794 126315956836042298) (.seq (.w4 126351136838721974 171356411143065905 297734342153014790 297314148370418294) (.w4 98486853705337882 0 0 0))))))))
def a22 : List (Nat × Nat) := [(763,1084492905142721369528918499382),(836,77076400486272847770558518),(1260,911162559004888581884191514641),(1344,477436539706916903),(136,398112316607468198557860991197556459512397089359642665),(1705,34348923939790735263212287124260374361298017255480),(504,42374172997497570668154363729278320657),(1341,807234832479660335429063376968),(1056,138238755212905755339136900148681215476245472518854661834419609608),(214,47318122733559496968697727963171014296335806447620),(1259,41209475631095029330388585359702564872),(373,162000782631740726590046225),(2536,2832466890534086713292897536426789379449937952),(832,71031919074765929207455802),(774,8965392081805332617299404683485245),(1307,38053208324297954635218578469359583264),(518,4616600016215184679269251583913940848480731166),(945,1143929442382357901514152206478),(974,1376666098961246453092469334070),(699,566358919823062129534939941673258387871545922509224144145308515905537172900403170957070966838)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 119279297133349613 71989426566270214 86626576306079730 156716744669988890) (.w4 132932366839779638 156256024743579966 181763666913732094 155171892062651282)) (.seq (.w4 155589908403784418 381611879439075514 85785325414716482 355718728462436474) (.w4 87895283882205454 207526671639712038 95076542194715042 72977148851590102))) (.seq (.seq (.w4 37085498594365770 179938365823718366 155023483881852610 87935012387882026) (.w4 105485949518813313 71568262098913730 183596015787379966 179797602594523790)) (.seq (.w4 190352201256997886 156013014282079938 38352084560840730 156712333632406558) (.w4 220715744325472454 137011164089617338 98871141505764294 182612386719142970)))) (.seq (.seq (.seq (.w4 86909528782703547 154464068824012802 129557227002340786 155024673609814998) (.w4 180500568435921110 36666868165841234 37366947801662530 129593308935819622)) (.seq (.w4 153197405692956965 297317189147627862 100138062382698386 179797632610273274) (.w4 155307875141093498 38352084560840730 156712333632406558 136906568794055094))) (.seq (.seq (.w4 85787868025260449 180500005849861838 132928887839330642 38355705217618250) (.w4 37366947801662482 178953207725887846 156750988585931766 322641922624530253)) (.seq (.w4 27797370140820574 156579541843771474 122090310403558202 122516688890827094) (.seq (.w4 144329354553133038 172056838782912514 203302798936048482 71990904051141950) (.w4 155729357441665446 151084337368468514 117728015280050470 178674610378969426)))))) (.seq (.seq (.seq (.seq (.w4 178956287131846650 303645681790422722 216825317075423 151223631718719938) (.w4 304098616150262574 80862356519196661 17247216562802226 255800231581520018)) (.seq (.w4 178671724132509814 75367504309588946 81278117956487154 151790640459220974) (.w4 303645892149842214 98871158870806067 178953164697574838 91587714516848810))) (.seq (.seq (.w4 156575221127522781 154182529377570166 245659942428676102 86626108184663698) (.w4 86907596047453710 117728015108345554 178674610378969426 132935128439654394)) (.seq (.w4 254427461112239070 297453459855969841 297737919914642830 155736409755159082) (.seq (.w4 150519849778483418 156013710031788870 178953169160180746 151648717620060598) (.w4 71850351267353890 71568652915247522 86485366404352414 144328946517740898))))) (.seq (.seq (.seq (.w4 156719763971966978 176419717061119682 7114735939687642 211125598225870) (.w4 52709979753219758 352206025002124450 120827899085654178 155730800567723250)) (.seq (.w4 342915547184309634 339534986859450578 117308435483529466 86626571996694522) (.w4 178953169043660590 156715804213842994 149150610022404266 108587723388029993))) (.seq (.seq (.w4 178953207689185934 241408729141154814 322650645785542706 103100542043101382) (.w4 312510365440217402 150101146601458426 156150616441033030 154459833730796906)) (.seq (.w4 109426453144342874 274229188771777402 155731547919556566 151085767703200782) (.seq (.w4 156013014261240790 149116099853356306 180817949498216806 223149134303666713) (.w4 181384704582292446 338972333437168117 170790214503700662 94232834626097902))))))) (.seq (.seq (.seq (.seq (.seq (.w4 120827899187630242 14429649292824794 117731670014497098 156715743945884698) (.w4 303645844998783790 346013665763824659 335173121324689910 132931185718661934)) (.seq (.w4 28642451995034638 156712320822215066 109399748315386202 154891942025168890) (.w4 326164663517651214 151087155152361670 155726471223119570 36947183578711054))) (.seq (.seq (.w4 303645900714479974 338688989906250231 1903755268660922 5846792967622962) (.w4 155730087586109690 291651707654050086 297458334723802098 187815713795150566)) (.seq (.w4 274232319834916858 292668273721283378 41167555853097402 11049166340687322) (.w4 70375187349922 276760470572957902 151087154966766646 155726471240552734)))) (.seq (.seq (.seq (.w4 117731670148580366 154460267640194074 156720459821026818 345723445362659010) (.w4 222586682598958698 276765457184662838 132931185718667766 117731669993915406)) (.seq (.w4 28644861470770202 377994975886119258 297178380151623673 297206241596870510) (.w4 71850166687178353 178670641795237886 343298319906575326 152912361334449686))) (.seq (.seq (.w4 137018281008111886 90567758573670178 133494213008364502 156575225524584858) (.w4 117731670125912318 132927672440652826 90609024661393766 222545916269361)) (.seq (.w4 151223631718721014 90850217065227767 180079103269609018 303645879358918854) (.seq (.w4 290276432331048931 126030422969878322 151223631718581370 35404762170433595) (.w4 239610346990702786 291687303047227874 153898052040858118 126030422969876502)))))) (.seq (.seq (.seq (.seq (.w4 39337354246030474 106470076892127686 260158850130578686 90566766439370078) (.w4 156575702401617922 44829655424901374 156289855012809206 151086308861875166)) (.seq (.w4 190351526916854046 36526130622959298 36947183578715146 154464176054931766) (.w4 176982667068809654 291689309006533474 70375246988434 39337354246032894))) (.seq (.seq (.w4 216533711034618058 326167986761466862 150101236634293014 326203580172537538) (.w4 338692932674325277 133494092608512270 151088301860363703 117731669993915406)) (.seq (.w4 90609024666633242 143906261844304105 114074917711456862 178670259538432018) (.seq (.w4 120969680308999234 101410790060756639 32300243712020782 156013014282342598) (.w4 149116099853356306 183559965067907430 71850437161985038 272259903285037042))))) (.seq (.seq (.seq (.w4 101406134343372830 131664698591875258 178952430338776502 132932366835586118) (.w4 180500576936071498 155023470961955154 180821754702401678 101832074882129933)) (.seq (.w4 72728315571016714 154886255553483093 181061057473355686 303645892221669578) (.w4 39306470449677066 303645905012860210 170511796381913290 40330582718873606))) (.seq (.seq (.w4 98024861227617294 277748635307674594 181067822046842666 178530995377735222) (.w4 151086308859515894 109427093029064918 117026470795742558 190353025891634794)) (.seq (.w4 281695169091011338 329398309991813450 78606635457121054 178953224994752506) (.seq (.w4 36531748782147566 180782872383918366 155023470961955154 303645187869184142) (.w4 150951399510673971 337604351953277234 0 0))))))))
def a23 : List (Nat × Nat) := [(750,2832518627245856862172229672315603977899524142),(1113,1144024266380419135),(2160,95791294363780847188859735397686304282162453394104331),(650,748663581196213259330918114755640135147662),(1059,60452748057310421464916031),(2037,2843669000842955995396231901934229858169282618),(1288,21924163838978984950408955527849204984676631060484),(2685,39880896788794978264948221716824858687),(2111,42374274372409504475033146431607300154),(1024,1265251797361950304819538452622),(2429,128717373596957678308482738272963423437427293462724612),(2161,1094416070649147089945369255997),(2062,784732012735791654665878913946776717062346292431025192964),(1538,4888568330349461109774221849403453),(2317,1563295125437682757308523286252604070223053260244803379217),(935,347130055983297214317898262355282949726266),(1284,495228911642751604076908650559),(516,89731003276072950499960791395539755150),(1709,2765564654938494871105389097526441800085348384),(652,495228911642742589180871188543),(2398,37186950496181456382712729660786106386108610038452136932063643768988223380389528788772907482207338528)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 156574697335760249 27375659981277746 281696135591432506 78604943217592306) (.w4 381611892376799214 180787674246354018 180079077569139670 151086308861875266)) (.seq (.w4 190351526916854046 36526130622959298 117731670148583750 156715743945884698) (.w4 71288306352890294 151090762695512406 155586408065863362 155023470961955154))) (.seq (.seq (.w4 14434859094315150 126175558734090411 156153013097533790 156572618377201618) (.w4 117731669993918634 149116099853357382 132930631668801974 257910197472170342)) (.seq (.w4 71567205511274098 178953169038807038 156394975420026578 143064435191515090) (.w4 133494212985429438 180496269194761546 155727158403731794 303643461290755086)))) (.seq (.seq (.seq (.w4 156715250019145026 90850783110598854 179796739166505910 150140982239892478) (.w4 297734926299764681 150106484943553326 135041191625558994 183594246261247014)) (.seq (.w4 178670611726016114 133494213011772382 16120294487692578 180496269120573734) (.w4 155727158403731794 303643461290755086 156715250019145026 108548159346512070))) (.seq (.seq (.w4 180079107554085214 183594954911025783 105907144098778146 27796734438215850) (.w4 178953207647248654 190352063818044414 155728348143878602 117731670148580366)) (.seq (.w4 149113699076604954 267903075622260418 326159990548890391 106471111978715670) (.seq (.w4 129833672453857734 142364338386175994 178670611622203254 182612386719142878) (.w4 154459885421007046 155586408065861742 36947183578715146 132931108340568374)))))) (.seq (.seq (.seq (.seq (.w4 16157802541814118 156153012933175797 154464004394127006 155586408065861742) (.w4 155023470961955154 156715250019141754 156117078223298998 156300515088598266)) (.seq (.w4 156433886802284514 267897827172090314 117731670148579738 36522505802158406) (.w4 75930205131313462 133494058401469762 154182529423445698 60026365342749030))) (.seq (.seq (.w4 377254330415384010 41730273988383962 322640694361260758 44834525872727834) (.w4 148408456857715190 155730813488276450 178951790364918794 297704609359270234)) (.seq (.w4 322645418667876870 148416948072158850 52857034218770642 211129911024058) (.w4 5812494138278094 361033708720691450 55000245403321882 497269224834793)))) (.seq (.seq (.seq (.w4 156441042121328310 152915531112976606 55951636522540462 84516781049454194) (.w4 71426476577988878 86768460755044338 154743512079600042 17241530075255090)) (.seq (.w4 54964854846989626 154183405481563094 323208171168924370 178948826837882138) (.w4 191900219115115530 151513542086173634 155304954563334358 156715804213841618))) (.seq (.seq (.w4 62276362278578483 60454879617286846 151930892668833954 152915531089645890) (.w4 309842065515552174 128427362868594230 71855573887422082 306458064951117826)) (.seq (.w4 86485843112431058 207522153335556510 335307592176304282 179797632656019602) (.seq (.w4 148411544817439006 36385393298187234 152493838362285022 120832962964428098) (.w4 155026971391763214 303645205047739426 371100896248139974 145316200548077917))))))) (.seq (.seq (.seq (.seq (.seq (.w4 128429192462928970 86485370651740514 87753623081388446 151087180737745906) (.w4 155023453817475430 303645205047739426 187782793922941166 238487072430822246)) (.seq (.w4 276057362984404786 287325428689994326 341925527002097630 154182494813890070) (.w4 190075841559724754 155304928794186086 303645900854464210 371059016017191694))) (.seq (.seq (.w4 136590167135790615 249465750598816030 156430708426739990 144052591219118114) (.w4 154883798637676962 343056714154845594 155586068785992662 323208171168924694)) (.seq (.w4 178948826837882138 322083598467404810 151649267529223530 133494247236112694) (.w4 371059170635620790 154882596054803991 145314134783103326 86769057663360070)))) (.seq (.seq (.seq (.w4 274235549554643222 179797602592429014 155727154144019154 151509414627968010) (.w4 155026030952781134 303645205047739426 297704325754589382 343052298695155998)) (.seq (.w4 191906889339179258 315748242654565698 155730813451964762 155304954563331082) (.w4 190352081110634194 200455004764050442 143624786658660086 154181923797803294))) (.seq (.seq (.w4 120968550776378658 207490354462920382 306458073613535650 179938331570806386) (.w4 25407731757945822 191478861236867402 37229796689126338 151090960265711934)) (.seq (.w4 91975111095325030 154743331754938690 32440976790719414 180079103338680506) (.seq (.w4 155304941678956742 40850043046661842 151229713391484950 95920107213000986) (.w4 155455213972693290 35396550178709774 156430704224178370 303362905481878390)))))) (.seq (.seq (.seq (.seq (.w4 81279075768405786 153899782987779326 280280900761356270 178674610381859422) (.w4 182471649230001146 155586068759123014 190348563394659350 155304954563333646)) (.seq (.w4 180500529940205266 156715245697962194 174596294111171683 64810869997114214) (.w4 40181783433641990 374894099771098206 174730920032015153 64811634208089990))) (.seq (.seq (.w4 40321292561483042 71567590943196278 87330989596939950 253719998415576106) (.w4 10495459274196245 341369736969266130 155452297711256938 155586283396600110)) (.seq (.w4 153337357027443734 298302192605407646 191477405377171090 37229796689126338) (.seq (.w4 183596720218771654 315753907561890294 155731831359606906 133494247235322578) (.w4 151689094612848926 272261080116300753 151649417686229422 297731237149085882))))) (.seq (.seq (.seq (.w4 183596720163725598 191482705344135670 315748246773244866 154182529308758226) (.w4 190348576279429842 148408817633922574 36385393267119386 315789006013534526)) (.seq (.w4 132790452521082633 156289163547971926 364450543110259190 21050100895262550) (.w4 181908690687568270 37229796600123590 190075841554485530 155304928794186086))) (.seq (.seq (.w4 172197567766925010 156009221684007078 65771015256089358 255795081842331878) (.w4 71567592026741942 178670796473174430 180079103338025978 155023453817475270)) (.seq (.w4 56229155784426530 24699452891009274 315749316099121478 155315240885355218) (.seq (.w4 255830146028342994 65524861086800037 197390651794330438 61010940538330010) (.w4 492798106208110 24700174383775766 21216823041262266 0))))))))
def a24 : List (Nat × Nat) := [(1066,8884190639845579252015209894060086),(669,5071114970053640613687725088989242),(948,900816142607065151),(1646,675987801721869956851939278895),(1598,24848371485926358017025423640339282541413258084356),(390,675987801721924002796246794287),(1032,1262775918279638842135622959287),(1888,1563325810761554584218733638443440204228199439263437635632),(229,596247158047081764221331987165001776881721),(1695,174245343525596792898300190553406104141828),(2663,11693418215753528047942190169427206409168898752516),(460,436943829330310677989251280548064985038852),(2243,4198966403823717683688395143372817),(2659,281787033492262832814192245270033759313937),(150,256692272531405349632358096779448369671193043623590505576621058849386402133908853373960044556)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 2886834370455949 154037956387344550 156716993938002042 133494247235326282) (.w4 156012760894608350 104045440220734222 108868571275137014 156431563140172870)) (.seq (.w4 143906699804613126 258610754884274590 178953207725889438 155730736169554934) (.w4 153483497587805710 117449658234736907 182891258955107342 65796775256723722))) (.seq (.seq (.w4 155731582278112250 214380379661738422 87754546450333946 145601463849393222) (.w4 156153013191904958 151786740589991090 40331828299891806 633325146538358)) (.seq (.w4 66641238759899150 181908690687559494 155586068759122122 37229796694361110) (.w4 156716993938002042 133494247235326282 303650767031047134 84479716581253390)))) (.seq (.seq (.seq (.w4 207526809016668090 48911042613938622 179797632631375202 97567757660000566) (.w4 109569754739574782 318849397918993238 290698008912792834 242424921594073866)) (.seq (.w4 12737982123279454 493360794904458 6976351886180358 5851796310130878) (.w4 173745748743229786 178668279571613234 180079103337632762 36807601314926794))) (.seq (.seq (.w4 190075841554485558 178948826837881190 172060665563255582 155304954713018706) (.w4 66819733526875858 156292681068517425 221984855621833778 1057358816942334)) (.seq (.w4 66643712599860386 231726273889900006 217936680126711346 282395381897693866) (.seq (.w4 109285140306924930 71426468030253410 86485834545039346 154886328397007262) (.w4 335307592156518154 297731649179029650 179797632656020250 155586068759122942)))))) (.seq (.seq (.seq (.seq (.w4 148408817633920022 155730813488276450 178951790364918794 148452132528787794) (.w4 38638056332400033 178957352341147842 25407727465600050 133494247235326282)) (.seq (.w4 183984891846795702 36385393144824906 38676891441893694 357825809604486097) (.w4 66078284449906702 347104751844791074 87472053712916434 152209073416769878))) (.seq (.seq (.w4 154041044389272130 55807999881185386 182894570463105370 86907596047453502) (.w4 117310492638515538 154467856783706098 156712303677740322 133494247236112694)) (.seq (.w4 181908690687566262 312229504687834187 297734728741101402 363174744556247878) (.w4 57641328144356158 59889975639745734 70383825651210 55803593162950502)))) (.seq (.seq (.seq (.w4 203299998741107034 189930495598335058 25408668061077842 154041044362268998) (.w4 119278601338161258 120544302395362794 154467856783968254 156712303677740322)) (.seq (.w4 133494247236112694 55843085493281206 75788840546673601 156715804108329254) (.w4 133494247236112694 121114436865991094 254954014363715690 75368260167868166))) (.seq (.seq (.w4 178669022592436210 322607808878941178 77764534266042550 119732957379495162) (.w4 71427425824347713 156296387624505330 322608659258352054 176988410552721946)) (.seq (.w4 103232315728137546 148269244082749942 126594146158060482 297733779563024594) (.seq (.w4 280282721830643018 155730272311776266 190352231185585118 37229796647047462) (.w4 151086476319854910 775302841999798 140668105362310238 108866647143813314))))))) (.seq (.seq (.seq (.seq (.seq (.w4 81279664163063258 156429720551492642 352197748666599426 86485843166298614) (.w4 85785681903421854 120969706067005786 75791851247702234 151512459784294090)) (.seq (.w4 178953207725888522 151086308859515894 37229796694360786 156717002372747118) (.w4 133494247235326282 305622473670238646 7248004328788766 300976247896965327))) (.seq (.seq (.w4 71852322620251318 143908477931030514 156293033346273298 180079077569139670) (.w4 155730272263278878 7258517504893366 109670227934642678 154884262632556546)) (.seq (.w4 179937433987389194 155027095972418550 55105797593342390 44694385633994858) (.w4 154469257088405766 303645862177739742 71990812706837282 277328806490084630)))) (.seq (.seq (.seq (.w4 138979637843264758 179797632666898786 156715804071892018 155023453817471698) (.w4 303645205047739426 156572614161896739 183035307815804826 119278700197516366)) (.seq (.w4 86907583117331718 179797632747899294 36385393267119154 133494247236112694) (.w4 189898520647508406 71427855321079242 303364047887730674 156293754798411126))) (.seq (.seq (.w4 70863483673579862 126594494054470706 155304954563334502 190352162715012818) (.w4 143908404968723507 156158785599901946 242706478102029918 323209193399062382)) (.seq (.w4 172337678281675046 180079077569139670 156715898561040586 155023453817471698) (.seq (.w4 303645205047739426 75330938041599066 131529432952933738 280280883584634158) (.w4 178953169034222322 36385393144828106 75792645952179726 37229796612968786)))))) (.seq (.seq (.seq (.seq (.w4 156720459799925054 71854855736496326 303365499587075458 221314474418578370) (.w4 70722737675112794 75795691052533726 190348649294271498 151227892455116302)) (.seq (.w4 155586068764364998 155023453817472022 303645205047739426 192321387935075855) (.w4 305761554466408442 156153017304157994 182189388173608914 156715898561041362))) (.seq (.seq (.w4 37229796610740550 126602637291884862 118297837041911763 303646579462310854) (.w4 142786168668588999 180079077569139670 268320653785468891 310999344428163718)) (.seq (.w4 65941043205448365 176977591384346354 374432090039718826 44271786633669094) (.seq (.w4 154469484750110842 187260645262426834 156152892775145986 151508602907068370) (.w4 310966187291519514 179938331563724758 109426320054490110 305756052513952074))))) (.seq (.seq (.seq (.w4 122653857264898406 36806089529691902 151090960265711934 182190127012061778) (.w4 339643083692903950 181630333833773542 258473483512385790 273245551136410474)) (.seq (.w4 219766211778125402 258187275626818074 182190169958061042 182612386718356434) (.w4 308576377138385098 156152892746567422 155031674372820490 71849827231663138))) (.seq (.seq (.w4 155727154117020614 156715267204776970 303645909343342790 232438478577771075) (.w4 65092357708387938 351863110173362 375990982706005482 150945528342061326)) (.seq (.w4 257909399896263694 182893032842923894 179937657079013954 155726806250361854) (.seq (.w4 153342841733710858 126457398655394386 36806089529696754 155027125987381446) (.w4 303645205047739426 296467236803741651 257913020267045134 103517270))))))))
def a25 : List (Nat × Nat) := [(1548,89728062314306460854888786564178141296),(2542,518618907881599297847469338988010306658349),(538,631411989510729838829501554718),(535,1563334790501757430514955181687211003209271138096325460026),(1724,23295503671015913787823415644463066635968247709744),(125,2596428233035584527209851336663054),(899,932355083894005823),(753,20144772379977983352886),(1014,73448487705029419170905499520954687546),(2209,10061224049147830221135358639849672),(500,1135017067125678143),(789,1015386948948631955275221101988529488023180160056519829186716586029250166428975152)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 327575993980756321 144758194173582506 126456990597189486 95775604023960050) (.seq (.w4 106047890158456574 155730761889555026 36381776782364998 154181992414381078) (.w4 179938331463979366 151126144681186270 149256833057232285 322643327293663246))) (.seq (.w4 25685354287796342 26399353928876038 95354220498854158 260578773374931138) (.seq (.w4 71849822928314866 190632533712504818 179938468904636278 180079103337632826) (.w4 187256938705653958 114213073981608254 303650479414907190 351925615448855639)))) (.seq (.seq (.w4 40332841728409606 35396438283715702 144752937178042718 126462144735809826) (.seq (.w4 305478352957154354 105908565730725882 258607318915287454 178531063981478870) (.w4 151086308859515870 132931297422287442 313497486324338974 127056357795504642))) (.seq (.w4 55528899878782485 328878361453855466 149538325197824925 18940756687920214) (.seq (.w4 264098421725528798 154743052437880838 52989277170764182 149252641326303306) (.w4 153062423288948538 270292791021732974 142642209780345278 178531063981477386))))) (.seq (.seq (.seq (.w4 114213151308059638 121813564240892214 172337815751561510 60588714961871442) (.seq (.w4 24006241148143446 35401188808130562 138983048208262098 183178927216070934) (.w4 311250222013550910 360825083941687494 145171936891048285 71850853738418466))) (.seq (.w4 192045633962972506 180506839125272362 71101073532466 322645951569793362) (.seq (.w4 138983047934977154 178534590100345110 151086308861875166 187256938705658450) (.w4 114213177060823358 303650479414907190 110974074855724118 126461766673959350)))) (.seq (.seq (.w4 84937730776834538 330390722236713102 121811425124882534 156012219736592038) (.seq (.w4 179938361548543258 182612352358224954 114212528541606482 183179189382746422) (.w4 84057817771348322 299282815291952210 310257977148902890 121811425124882454))) (.seq (.seq (.w4 155027022957843442 309133919989605070 303645892265973862 178953276445234246) (.w4 211890261888491 176977591676108966 357977228392338330 125331447414981866)) (.seq (.w4 153902033706356934 127017935035760766 152352387885896906 126457398619475926) (.w4 156579804083589430 369475445610712942 142649025872597138 152352190318184414)))))) (.seq (.seq (.seq (.seq (.w4 154187485677294658 77063621091201378 306320857977655150 142681895335956798) (.seq (.w4 357264135281383313 40321292561483042 141654860121343094 154884232497793438) (.w4 39486905110302866 156430678269690990 154323099260490070 250166703263911906))) (.seq (.w4 71850097976085446 4437584117309966 138983047973774290 179938331490586902) (.seq (.w4 179797602591118394 311250389534183626 155309533028357314 155025828932947650) (.w4 127024849917911758 307869820780057799 155026400307915298 134906149265810126)))) (.seq (.seq (.w4 182188284478559574 215121963890742226 377679974396134634 149261853866524674) (.seq (.w4 156439564523610670 145175484650555534 126458498308575250 190638877575155946) (.w4 134901274477140934 76774943548837150 127021293640550386 178531063981478870))) (.seq (.seq (.w4 309134503987581918 132931297422418574 313497486324338974 127056357795504642) (.w4 125756837977334073 310259909872650226 74808681873613998 180500452470885766)) (.seq (.w4 178531063981478870 132932130639385566 155025829077258502 151548357263827662) (.w4 369510517023117665 109426319925648554 172334538469221330 154886229612633570))))) (.seq (.seq (.seq (.w4 178953164777395158 150805933396661246 306324710589402286 26397365209863254) (.seq (.w4 155307694633193766 150844669682192066 180499855461000365 379501229508200450) (.w4 110973783834826114 155031777489130462 111015960617493198 150802411495432689))) (.seq (.w4 156152866878463458 114213933017535446 154890954223325494 297730979245788242) (.seq (.w4 150241325560562414 303645836433886746 131943596811522335 86070476825498634) (.w4 126457076513181066 26960315167215902 183173717442364142 179797602592427182)))) (.seq (.seq (.w4 132931297535923270 303650479414907190 294637726767289335 118012767342631878) (.seq (.w4 88319407645460462 152494637224495970 306324710589402634 129418164454236598) (.w4 153337520297019378 145598491652068306 182612352360063570 71148581590027))) (.seq (.seq (.w4 31315313114686358 154044858403066182 305480281301912762 77197173228904970) (.w4 135604682570532846 182472860422970546 152498567093883082 140107749657349642)) (.seq (.w4 216949022411138186 145598491705020678 330668301777576530 155308532130710270) (.w4 309697569769197250 179796894040531662 311815365780545974 2021917525138)))))))
def a26 : List (Nat × Nat) := [(1073,109961028313151),(2336,318525067100158883445062623291571163209739),(1277,9408767329078822985793),(1282,631417429713879169344350609553),(2157,347127231231881303673049901206731165401153),(470,5776105367043489978624736256045567610414407684)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 35).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 43 then (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x28065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec27d64fa89f493e827ce4f989f293e418ca316461a8bf717262dc45538a8e150e2a1053b8a5b147828344ae091811da22a444688340cbe196829d0538054a07dc0f581c600c4017c00b0014 else 0x28865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a029404) else (if page < 3 then 0x29065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a229444 else (if page < 4 then 0x29865308a6094c0297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a429484 else 0x2a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc29965328a6494c8298e5318a6294c4))) else (if page < 7 then (if page < 6 then 0x2a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a829504 else 0x2b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa29544) else (if page < 8 then 0x2b8c5714ae215c32b845704ae015bf2b7c56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56b0ad595aa2b52569cad315a52b485688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac29584 else (if page < 9 then 0x2c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c7 else 0x2c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b049608)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996722ce259c0b37966e2cda59b0b35966a2cd259a0b3316652cc8598cb3116612cc05978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b249648 else 0x2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b22d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a) else (if page < 13 then 0x2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca else (if page < 14 then 0x2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a else 0x2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a))) else (if page < 18 then (if page < 16 then 0x2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b82f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd0179f2f3c5e74bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a else (if page < 17 then 0x3020603cc07180c30166028c049808300e6018c02980430066008c0098002ffe5ff4bfe17fb2ff45fe4bfc17f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf517e92fd05f9cbf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc else 0x30a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b18153028604cc091811)) else (if page < 19 then 0x31226240c47988e311a6230c45988a31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c299852 else (if page < 20 then 0x31a26340c6798ce319a6330c6598ca31926320c6398c6318a6310c6198c231826300c5f98be317a62f0c5d98ba317262e0c5b98b6316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a6250c499892 else 0x32226440c87990e321a6430c85990a32126420c839906320a6410c81990232026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d631aa6350c6998d2))))) else (if page < 32 then (if page < 26 then (if page < 23 then (if page < 22 then 0x32a26540ca7994e329a6530ca5994a32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b9916322a6450c899912 else 0x33246644cc8198e331a6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a32b26560cab995632aa6550ca99952) else (if page < 24 then 0x33a66748ce899d0339e6738ce699cc33966728ce499c8338e6718ce299c433866708ce099c0337e66f8cde99bc337666e8cdc99b8336e66d8cda99b4336666c8cd899b0335e66b8cd699ac335666a8cd499a8334e6698cd299a433466688cd099a0333e6674cce199b33346664ccc1997332c6654cca1993 else (if page < 25 then 0x34266848d089a10341e6838d069a0c34166828d049a08340e6818d029a0434066808d009a0033fe67f8cfe99fc33f667e8cfc99f833ee67d8cfa99f433e667c8cf899f033de67b8cf699ec33d667a8cf499e833ce6798cf299e433c66788cf099e033be6778cee99dc33b66768cec99d833ae6758cea99d4 else 0x34a66948d289a50349e6938d269a4c34966928d249a48348e6918d229a4434866908d209a40347e68f8d1e9a3c347668e8d1c9a38346e68d8d1a9a34346668c8d189a30345e68b8d169a2c345668a8d149a28344e6898d129a2434466888d109a20343e6878d0e9a1c34366868d0c9a18342e6858d0a9a14))) else (if page < 29 then (if page < 27 then 0x35266a48d489a90351e6a38d469a8c35166a28d449a88350e6a18d429a8435066a08d409a8034fe69f8d3e9a7c34f669e8d3c9a7834ee69d8d3a9a7434e669c8d389a7034de69b8d369a6c34d669a8d349a6834ce6998d329a6434c66988d309a6034be6978d2e9a5c34b66968d2c9a5834ae6958d2a9a54 else (if page < 28 then 0x35a66b48d689ad0359e6b38d669acc35966b28d649ac8358e6b18d629ac435866b08d609ac0357e6af8d5e9abc35766ae8d5c9ab8356e6ad8d5a9ab435666ac8d589ab0355e6ab8d569aac35566aa8d549aa8354e6a98d529aa435466a88d509aa0353e6a78d4e9a9c35366a68d4c9a98352e6a58d4a9a94 else 0x36266c48d889b10361e6c38d869b0c36166c28d849b08360e6c18d829b0436066c08d809b0035fe6bf8d7e9afc35f66be8d7c9af835ee6bd8d7a9af435e66bc8d789af035de6bb8d769aec35d66ba8d749ae835ce6b98d729ae435c66b88d709ae035be6b78d6e9adc35b66b68d6c9ad835ae6b58d6a9ad4)) else (if page < 30 then 0x36a66d48da89b50369e6d38da69b4c36966d28da49b48368e6d18da29b4436866d08da09b40367e6cf8d9e9b3c36766ce8d9c9b38366e6cd8d9a9b3436666cc8d989b30365e6cb8d969b2c36566ca8d949b28364e6c98d929b2436466c88d909b20363e6c78d8e9b1c36366c68d8c9b18362e6c58d8a9b14 else (if page < 31 then 0x37266e48dc89b90371e6e38dc69b8c37166e28dc49b88370e6e18dc29b8437066e08dc09b8036fe6df8dbe9b7c36f66de8dbc9b7836ee6dd8dba9b7436e66dc8db89b7036de6db8db69b6c36d66da8db49b6836ce6d98db29b6436c66d88db09b6036be6d78dae9b5c36b66d68dac9b5836ae6d58daa9b54 else 0x37aa6f48de89bd0379e6f38de69bcc37966f28de49bc8378e6f18de29bc437866f08de09bc0377e6ef8dde9bbc37766ee8ddc9bb8376e6ed8dda9bb437666ec8dd89bb0375e6eb8dd69bac37566ea8dd49ba8374e6e98dd29ba437466e88dd09ba0373e6e78dce9b9c37366e68dcc9b98372e6e58dca9b94)))) else (if page < 37 then (if page < 34 then (if page < 33 then 0x382c7054e0a1c1338247044e081c0f381c7034e061c0b38147024e041c07380c7014e021c0338047004e001bff37fc6ff4dfe1bfb37f46fe0dfb9bf637ea6fd0df99bf237e26fc0df79bee37da6fb0df59bea37d26fa0df39be637ca6f90df19be237c26f80def9bde37ba6f70ded9bda37b26f60deb9bd6 else 0x38ac7154e2a1c5338a47144e281c4f389c7134e261c4b38947124e241c47388c7114e221c4338847104e201c3f387c70f4e1e1c3b387470e4e1c1c37386c70d4e1a1c33386470c4e181c2f385c70b4e161c2b385470a4e141c27384c7094e121c2338447084e101c1f383c7074e0e1c1b38347064e0c1c17) else (if page < 35 then 0x392c7254e4a1c9339247244e481c8f391c7234e461c8b39147224e441c87390c7214e421c8339047204e401c7f38fc71f4e3e1c7b38f471e4e3c1c7738ec71d4e3a1c7338e471c4e381c6f38dc71b4e361c6b38d471a4e341c6738cc7194e321c6338c47184e301c5f38bc7174e2e1c5b38b47164e2c1c57 else (if page < 36 then 0x39ae7358e6a9cd439a67348e689cd0399e7338e669ccc39967328e649cc8398e7318e629cc439867308e609cc0397e72f8e5e9cbc397672e8e5c9cb8396e72d8e5a9cb4396672c8e589cb0395e72b8e569cac395672a8e549ca8394e7298e529ca439467288e509ca0393e7278e4e9c9c39347264e4c1c97 else 0x3a2e7458e8a9d143a267448e889d103a1e7438e869d0c3a167428e849d083a0e7418e829d043a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709ce039be7378e6e9cdc39b67368e6c9cd8))) else (if page < 40 then (if page < 38 then 0x3aae7558eaa9d543aa67548ea89d503a9e7538ea69d4c3a967528ea49d483a8e7518ea29d443a867508ea09d403a7e74f8e9e9d3c3a7674e8e9c9d383a6e74d8e9a9d343a6674c8e989d303a5e74b8e969d2c3a5674a8e949d283a4e7498e929d243a467488e909d203a3e7478e8e9d1c3a367468e8c9d18 else (if page < 39 then 0x3b2e7658eca9d943b267648ec89d903b1e7638ec69d8c3b167628ec49d883b0e7618ec29d843b067608ec09d803afe75f8ebe9d7c3af675e8ebc9d783aee75d8eba9d743ae675c8eb89d703ade75b8eb69d6c3ad675a8eb49d683ace7598eb29d643ac67588eb09d603abe7578eae9d5c3ab67568eac9d58 else 0x3bb0775ceeb1dd53ba8774cee91dd13ba0773cee71dcd3b98772cee51dc93b90771cee31dc53b867708ee09dc03b7e76f8ede9dbc3b7676e8edc9db83b6e76d8eda9db43b6676c8ed89db03b5e76b8ed69dac3b5676a8ed49da83b4e7698ed29da43b467688ed09da03b3e7678ece9d9c3b367668ecc9d98)) else (if page < 41 then 0x3c327860f0b9e163c2a784cf091e113c20783cf071e0d3c18782cf051e093c10781cf031e053c08780cf011e013c0077fceff1dfd3bf877ecefd1df93bf077dcefb1df53be877ccef91df13be077bcef71ded3bd877acef51de93bd0779cef31de53bc8778cef11de13bc0777ceef1ddd3bb8776ceed1dd9 else (if page < 42 then 0x3cb47964f2c1e573cac7954f2a1e533ca47944f281e4e3c9a7930f259e4a3c927920f239e463c8a7910f219e423c827900f1f9e3e3c7a78f0f1d9e3a3c7278e0f1b9e363c6a78d0f199e323c6278c0f179e2e3c5a78b0f159e2a3c5278a0f139e263c4a7890f119e223c427880f0f9e1e3c3a7870f0d9e1a else 0x3d3e7a78f4e9e9c3d367a68f4c9e983d2e7a54f499e913d207a3cf471e8d3d187a2cf451e893d107a1cf431e853d087a0cf411e813d0079fcf3f1e7d3cf879ecf3c9e783cee79d8f3a9e743ce679c8f389e703cde79b8f369e6c3cd679a8f349e673ccc7994f321e633cc47984f301e5f3cbc7974f2e1e5b)))))) else (if page < 65 then (if page < 54 then (if page < 48 then (if page < 45 then (if page < 44 then 0x3dc07b7cf6f1edd3db87b6cf6d1ed93db07b5cf6b1ed53da87b4cf691ed13da07b3cf671ecd3d987b2cf651ec93d907b1cf631ec53d887b0cf611ec13d807afcf5f1ebd3d787aecf5d1eb93d707adcf5b1eb53d687accf591eb13d607abcf571ead3d587aacf551ea93d507a9cf531ea43d467a88f509ea0 else 0x3e407c7cf8f1f1d3e387c6cf8d1f193e307c5cf8b1f153e287c4cf891f113e207c3cf871f0d3e187c2cf851f093e107c1cf831f053e087c0cf811f013e007bfcf7f1efd3df87becf7d1ef93df07bdcf7b1ef53de87bccf791ef13de07bbcf771eed3dd87bacf751ee93dd07b9cf731ee53dc87b8cf711ee1) else (if page < 46 then 0x3ec07d7cfaf1f5d3eb87d6cfad1f593eb07d5cfab1f553ea87d4cfa91f513ea07d3cfa71f4d3e987d2cfa51f493e907d1cfa31f453e887d0cfa11f413e807cfcf9f1f3d3e787cecf9d1f393e707cdcf9b1f353e687cccf991f313e607cbcf971f2d3e587cacf951f293e507c9cf931f253e487c8cf911f21 else (if page < 47 then 0x3f407e7cfcf1f9d3f387e6cfcd1f993f307e5cfcb1f953f287e4cfc91f913f207e3cfc71f8d3f187e2cfc51f893f107e1cfc31f853f087e0cfc11f813f007dfcfbf1f7d3ef87decfbd1f793ef07ddcfbb1f753ee87dccfb91f713ee07dbcfb71f6d3ed87dacfb51f693ed07d9cfb31f653ec87d8cfb11f61 else 0x3fc07f7cfef1fdd3fb87f6cfed1fd93fb07f5cfeb1fd53fa87f4cfe91fd13fa07f3cfe71fcd3f987f2cfe51fc93f907f1cfe31fc53f887f0cfe11fc13f807efcfdf1fbd3f787eecfdd1fb93f707edcfdb1fb53f687eccfd91fb13f607ebcfd71fad3f587eacfd51fa93f507e9cfd31fa53f487e8cfd11fa1))) else (if page < 51 then (if page < 49 then 0x4040807d00f201d4038806d00d20194030805d00b20154028804d00920114020803d007200d4018802d00520094010801d00320054008800d001200140007ffcfff1ffd3ff87fecffd1ff93ff07fdcffb1ff53fe87fccff91ff13fe07fbcff71fed3fd87facff51fe93fd07f9cff31fe53fc87f8cff11fe1 else (if page < 50 then 0x40c2818102fa05e40ba817102da05a40b2816102ba05640aa8151029a05240a28141027a04e409a813102520494090811d02320454088810d0212041408080fd01f203d407880ed01d2039407080dd01b2035406880cd0192031406080bd017202d405880ad01520294050809d01320254048808d0112021 else 0x41448285050209f413c827504e209b4132826104ba096412a8251049a09241228241047a08e411a8231045a08a41128221043a086410a8211041a0824102820103fa07e40fa81f103da07a40f281e103ba07640ea81d1039a07240e281c1037a06e40da81b1035a06a40d281a1033a06640ca8191031a062)) else (if page < 52 then 0x41ce839507220e241c2838106fa0de41ba836d06d20d941b0835d06b20d541a8834d06920d1419e8339066a0cc41968329064a0c8418e8319062a0c441868309060a0c0417e82f905ea0bc417682e905ca0b8416e82d905aa0b4416682c505820af415c82b505620ab415482a505420a7414c829505220a3 else (if page < 53 then 0x4250849d09321254248848d09121214240847d08f211d4238846d08d21194230845d08b21154228844d08921114220843d087210d4218842d08521094210841d08321054208840d0812101420083fd07f20fd41f883ed07ca0f841ee83d907aa0f441e683c9078a0f041de83b9076a0ec41d683a9074a0e8 else 0x42d285a10b3a16642ca85910b1a16242c285810afa15e42ba856d0ad215942b0855d0ab215542a8854d0a9215142a0853d0a7214d4298852d0a521494290851d0a321454288850d0a12141428084fd09f213d427884ed09d2139427084dd09b2135426884cd0992131426084bd097212d425884ad0952129)))) else (if page < 59 then (if page < 56 then (if page < 55 then 0x435886ad0d521a8434e86990d2a1a4434686890d0a1a0433e86790cea19c433486650cc2197432c86550ca2193432486450c8218f431c86350c6218b431486250c42187430c86150c22183430486050c0217f42fc85f50be217b42f485e50bc217742ec85d50ba217342e485c10b7a16e42da85b10b5a16a else 0x43de87b50f621eb43d487a50f421e743cc87950f221e343c487850f021df43bc87750ee21db43b487650ec21d743ac87550ea21d343a487450e821cf439c87350e621cb439487250e421c7438c87150e221c3438487050e021bf437c86f50de21bb437486e50dc21b7436c86cd0d921b1436086bd0d721ad) else (if page < 57 then 0x445e88b9116a22c445688a9114a228444e8899112a22444468889110a220443e887910ea21c4436886910ca218442e885910aa21444268849108a210441e8839106a20c44168829104a208440e8819102a20444068809100a20043fe87f90fea1fc43f687e90fca1f843ee87d90faa1f443e687c90f8a1f0 else (if page < 58 then 0x44e089bd137226d44d689a9134a26844ce8999132a26444c68989130a26044be897912ea25c44b6896912ca25844ae895912aa25444a68949128a250449e8939126a24c44968929124a248448e8919122a24444868909120a240447e88f911ea23c447688e911ca238446e88d911aa234446688c9118a230 else 0x45608abd15722ad45588aad15522a945508a9d15322a545488a8d15122a145408a7d14f229d45388a6d14d229945308a5d14b229545288a4d149229145208a3d147228d45188a2d145228945108a1d143228545088a0d1412281450089fd13f227d44f889ed13d227944f089dd13b227544e889cd1392271))) else (if page < 62 then (if page < 60 then 0x45e08bbd17722ed45d88bad17522e945d08b9d17322e545c88b8d17122e145c08b7d16f22dd45b88b6d16d22d945b08b5d16b22d545a88b4d16922d145a08b3d16722cd45988b2d16522c945908b1d16322c545888b0d16122c145808afd15f22bd45788aed15d22b945708add15b22b545688acd15922b1 else (if page < 61 then 0x46628cc1197a32e465a8cb1195a32a46528ca1193232546488c8d191232146408c7d18f231d46388c6d18d231946308c5d18b231546288c4d189231146208c3d187230d46188c2d185230946108c1d183230546088c0d181230146008bfd17f22fd45f88bed17d22f945f08bdd17b22f545e88bcd17922f1 else 0x46e28dc11b7a36e46da8db11b5a36a46d28da11b3a36646ca8d911b1a36246c28d811afa35e46ba8d711ada35a46b28d611aba35646aa8d511a9a35246a28d411a7a34e469a8d311a5a34a46928d211a3a346468a8d111a1a34246828d0119fa33e467a8cf119da33a46728ce119ba336466a8cd1199a332)) else (if page < 63 then 0x47648ec51d823af475c8eb51d623ab47548ea51d423a7474c8e951d223a347448e851d0239f473c8e751ce239b47348e651cc2397472c8e551ca239347248e451c8238f471c8e351c6238b47148e251c42387470c8e151c2238347048e051c0237f46fc8df51bda37a46f28de11bba37646ea8dd11b9a372 else (if page < 64 then 0x47e48fc51f823ef47dc8fb51f623eb47d48fa51f423e747cc8f951f223e347c48f851f023df47bc8f751ee23db47b48f651ec23d747ac8f551ea23d347a48f451e823cf479c8f351e623cb47948f251e423c7478c8f151e223c347848f051e023bf477c8ef51de23bb47748ee51dc23b7476c8ed51da23b3 else 0x486490c5218242f485c90b5216242b485490a52142427484c9095212242348449085210241f483c907520e241b4834906520c2417482c905520a241348249045208240f481c9035206240b481490252042407480c901520224034804900520023ff47fc8ff51fe23fb47f48fe51fc23f747ec8fd51fa23f3))))) else (if page < 76 then (if page < 70 then (if page < 67 then (if page < 66 then 0x48e691c9238a47048de91b9236a46c48d691a9234a46848ce9199232a46448c69189230a46048be917922ea45c48b6916922ca45848ae915922aa45448a69149228a450489e9139226a44c48969129224a448488e9119222a44448869105220243f487c90f521e243b487490e521c2437486c90d521a2433 else 0x497292e125ba4b6496a92d1259a4b2496292c125724ad495692a525424a6494a9291251a4a24942928124fa49e493a927124da49a4932926124ba496492a9251249a49249229241247a48e491a9231245a48a49129221243a48649089209240a48048fe91f923ea47c48f691e923ca47848ee91d923aa474) else (if page < 68 then 0x49f893ed27d24f849ee93d927aa4f449e693c9278a4f049de93b9276a4ec49d693a9274a4e849ce9399272a4e449c69389270a4e049be937926ea4dc49b6936926ca4d849ae935926a24d349a4934526824cf499c933526624cb4994932526424c7498c931526224c34984930525fa4be497a92f125da4ba else (if page < 69 then 0x4aa8954d2a925514aa0953d2a7254b4a9495252a325454a8695092a0a5404a7e94f929ea53c4a7694e929ca5384a6e94d929aa5344a6694c9298a5304a5e94ad29425274a4c949529225234a449485290251e4a3a946d28b25154a249441287a50e4a1a942d284a5084a0c940d28125014a0093fd27f24fd else 0x4b50969d2d325a54b4696892d0a5a04b3c96752ce259b4b3496612cb25904b1e96312c5a58a4b1296212c3a5864b0a96112c1a5824b0296012bfa57d4af895ed2bca5764ae895c92b8a56f4adc95b52b6256b4ad495a52b425674acc95952b225634ac495852b0255f4abc95752ae255a4ab0955d2ab2555))) else (if page < 73 then (if page < 71 then 0x4bd697a92f4a5e84bce97992f2a5e44bc697892f0a5e04bbe97792eea5dc4bb697692eca5d84bae97592eaa5d44ba697492e8a5d04b9e97392e6a5cc4b9697292e4a5c84b8e97192e2a5c44b8697092e0a5c04b7e96f92dea5bc4b7696e92dca5b84b6e96d92daa5b44b6696c92d8a5b04b5c96b52d625a9 else (if page < 72 then 0x4c5698a9314a6284c4e9899312a6244c469889310a6204c3e987930ea61c4c36986930ca6184c2e985930aa6144c269849308a6104c1e9839306a60c4c169829304a6084c0e9819302a6044c069809300a6004bfe97f92fea5fc4bf697e92fca5f84bee97d92faa5f44be697c92f8a5f04bde97b92f6a5ec else 0x4cd699a9334a6684cce9999332a6644cc69989330a6604cbe997932ea65c4cb6996932ca6584cae995932aa6544ca69949328a6504c9e9939326a64c4c969929324a6484c8e9919322a6444c869909320a6404c7e98f931ea63c4c7698e931ca6384c6e98d931aa6344c6698c9318a6304c5e98b9316a62c)) else (if page < 74 then 0x4d569aa9354a6a84d4e9a99352a6a44d469a89350a6a04d3e9a7934ea69c4d369a6934ca6984d2e9a5934aa6944d269a49348a6904d1e9a39346a68c4d169a29344a6884d0e9a19342a6844d069a09340a6804cfe99f933ea67c4cf699e933ca6784cee99d933aa6744ce699c9338a6704cde99b9336a66c else (if page < 75 then 0x4dd69ba9374a6e84dce9b99372a6e44dc69b89370a6e04dbe9b7936ea6dc4db69b6936ca6d84dae9b5936aa6d44da69b49368a6d04d9e9b39366a6cc4d969b29364a6c84d8e9b19362a6c44d869b09360a6c04d7e9af935ea6bc4d769ae935ca6b84d6e9ad935aa6b44d669ac9358a6b04d5e9ab9356a6ac else 0x4e569ca9394a7284e4e9c99392a7244e469c89390a7204e3e9c7938ea71c4e369c6938ca7184e2e9c5938aa7144e269c49388a7104e1e9c39386a70c4e169c29384a7084e0e9c19382a7044e069c09380a7004dfe9bf937ea6fc4df69be937ca6f84dee9bd937aa6f44de69bc9378a6f04dde9bb9376a6ec)))) else (if page < 81 then (if page < 78 then (if page < 77 then 0x4ed69da93b4a7684ece9d993b2a7644ec69d893b0a7604ebe9d793aea75c4eb69d693aca7584eae9d593aaa7544ea69d493a8a7504e9e9d393a6a74c4e969d293a4a7484e8e9d193a2a7444e869d093a0a7404e7e9cf939ea73c4e769ce939ca7384e6e9cd939aa7344e669cc9398a7304e5e9cb9396a72c else 0x4f569ea93d4a7a84f4e9e993d2a7a44f469e893d0a7a04f3e9e793cea79c4f369e693cca7984f2e9e593caa7944f269e493c8a7904f1e9e393c6a78c4f169e293c4a7884f0e9e193c2a7844f069e093c0a7804efe9df93bea77c4ef69de93bca7784eee9dd93baa7744ee69dc93b8a7704ede9db93b6a76c) else (if page < 79 then 0x4fd69fa93f4a7e84fce9f993f2a7e44fc69f893f0a7e04fbe9f793eea7dc4fb69f693eca7d84fae9f593eaa7d44fa69f493e8a7d04f9e9f393e6a7cc4f969f293e4a7c84f8e9f193e2a7c44f869f093e0a7c04f7e9ef93dea7bc4f769ee93dca7b84f6e9ed93daa7b44f669ec93d8a7b04f5e9eb93d6a7ac else (if page < 80 then 0x5058a0ad41528295050a09d41328255048a08d41128215040a07d40f281d5038a06d40d28195030a05d40b28155028a04d40928115020a03d407280d5016a029404a808500ea019402a8045006a009400a8004ffe9ff93fea7fc4ff69fe93fca7f84fee9fd93faa7f44fe69fc93f8a7f04fde9fb93f6a7ec else 0x50dca1b5436286b50d4a1a5434286750cca195432286350c4a185430285f50bca17542e285b50b4a16542c285750aca15542a285350a4a145428284f509ca135426284b5094a1254242847508ca11542228435084a105420283f507ca0f541e283b5072a0e141ba836506aa0d1419a8325062a0bd417282d))) else (if page < 84 then (if page < 82 then 0x5164a2c545828af515ca2b545628aa514ea299452a8a45146a289450a8a0513ea27944ea89b5134a26544c2897512ca25544a28935124a245448288f511ca235446288b5114a2254442887510ca21544228835104a205440287f50fca1f543e287b50f4a1e543c287750eca1d543a287350e4a1c5438286f else (if page < 83 then 0x5d16b549654ad155908c56d73c2e79596ca7a58f92fa9662abc19730b3505c9cb8e177ea9a66020c18185cabb05de4c4e1896aef8595cbea19b4b3d358bec4019062fae5fccc9e15dc30735d9ccf994ac323d62dea931893a8d0519ca331465a8ca5192a31d461a8c25180a2f145da8b9516ea2d945a28b3 else 0x64c8c89d9442c365556bcb15d62ab75e8ccb0d71baee16222ce9d80ba99766facf099972a9f588ea7718a82b605d56b17161baacc52b6ce3d6e929f4528ccdd19aaac7055facacd53e32a1679aab354c3b1955d00c179534b2f15c96c60d9c42f095bf4cc3d7afaaee5efcc6d19782f1e52aea7499953382)) else (if page < 85 then 0x5506ce819a2aac95de6c4d1803319e577abefd7da2f325fa4aead5afacd26564c8398c53282612ab0ed665aa1458cea6619a933755632b39d9af30c65f8ac4116a2b1bc6110b48d9e02ab56472c4a55abb1a663acc2c54a4301c63e2bf695fb31d5667ea9b964e307e5f9ccd81630adfc6538c4dd73eafaf else (if page < 86 then 0x5558b889506ad575ce8bf814dfae775c46b1ed61929a5590ab0b97e031aa6266acc17782c055af6b43d6852d0c5948a89d84cabe96506b351698b13b5430aca55df31c9620eb2cd8f3b334606ab5dd5a6b28e5ceab5d195caa48662caa518cdb3975696be2d5c730f767acc4419a3abbf5370c0d98fdafb5 else 0x1586b1a45c72b8d192bad6863b0b4b561429b45fe6ad395a8b3255e86ac0d9cf2fd6612eb4fd55eaf755f4aaf516b0afe45676bce58a2b1a85a6ec5d971fb12c5782c69d612ad0559d0b0f563bb31f)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10551 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-10551)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 42, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5546) : wantedMask i=outRhs i := by
  by_cases he0_43 : i<2752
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
    · by_cases he21_32 : i<2048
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
      · by_cases he32_37 : i<2368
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
        · by_cases he37_40 : i<2560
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
  · by_cases he43_65 : i<4160
    · by_cases he43_54 : i<3456
      · by_cases he43_48 : i<3072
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
        · by_cases he48_51 : i<3264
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
          · by_cases he51_52 : i<3328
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
      · by_cases he54_59 : i<3776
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
            · by_cases he57_58 : i<3712
              · have h := outPg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
              · have h := outPg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
        · by_cases he59_62 : i<3968
          · by_cases he59_60 : i<3840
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
    · by_cases he65_76 : i<4864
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
          · by_cases he73_74 : i<4736
            · have h := outPg73 ⟨i-4672,by omega⟩
              rw [show 4672+(i-4672)=i by omega] at h
              exact h
            · by_cases he74_75 : i<4800
              · have h := outPg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
              · have h := outPg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
      · by_cases he76_81 : i<5184
        · by_cases he76_78 : i<4992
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1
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
