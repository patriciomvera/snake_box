import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x488121043410b04241080414104040810003a00e703740db03680d8035c0d603540d403480d1033c0ce032c0c502c40af02b80a702900a1026809502500930244090023408a020407101bc06d01b006b0194060017405a01540480114043010803d00f0024006c01a00640180058014 else 0x7901e207801d7072c1c9071c1c607081c106fc1be06c41af06901a306641970658194064c192063818d062c184060c182060417205b816c05ac164057c15e055c150053414a050813f04f413b04e813904e013704d413404c813104c012f04b812d04b012a04a412704981250490123) else (if page < 3 then 0xab42ac0aac2a60a942a40a8c2a20a842a00a7c29d0a6029509e427809dc27009bc26e09b426a09a4268099c266099026309882600978258093424308e423808d421f086020e082c205080c202080420007f81fd07f01fa07e41f807dc1f607d41f407c41f007b81ed07ac1ea079c1e5 else 0xf383cb0f043c00ee03b50ec83b10eb43aa0e743960e503890e203870e183780dd436e0cdc3290c9c3260c903140c4c3060c143040c0c3020c043000bf82fd0bf02fa0be42f80bc82f00b782d70b582d40b4c2cf0b342cc0b2c2ca0b242c80b1c2c60af42b60ad42b20ac42b00abc2ae)) else (if page < 6 then (if page < 5 then 0x137c4de12fc4be12f04bb12e84b912e04b712d84b512d04b312c84b012b049c1260496124c48e122c489122048311f847d11f047b11e847911e047611d445a114844f113044a1120443110843e10e443610c842f10b442c10ac41b102c40a10244080ff03fb0fe83f80fdc3f60fc83d6 else 0x175c5d117205c216ec5b116b05aa16a45a81614581160056d15b056b153454a151854014fc53e14f453c14ec53a14e453814a8529148c522148451f147851c146851914605171458514144c511144050f143850d143050b14285091420507141850013f44ee13b04ea13a44e813984e4) else (if page < 7 then 0x1bb46e91b906d81b586d41b406cc1b206c71b146c41b0c6c11adc6b11ab06ab1a986a41a8869f1a686991a606951a306891a0c68219f067219a8668199c66519906631988661197c65d1968653192862e189c6251854614184460d182860917e45f217c05ea17a45e4178c5de17745d9 else (if page < 8 then 0x1f5c7d61f487d11f407cf1f387cd1f287c91f147bd1ef07ba1ee47971e547931e487911e3878d1e307871e187851e087781ddc7761dd075f1d647571d587321cbc7291c987251c907231c887201c7871d1c7071a1c647181c5c7131c3070a1c247081c107001bf46fb1be86f91bd86f3 else 0x259095d257095a24f4918245c91624509132448910243490a24249072410903240490023e88ec23ac8db23648d822ec8ba22d88892220887220c87021bc8462094820207481a205081320408071ffc7fe1ff07fb1fe87f81fdc7f61fd47f41fc87ee1fb47eb1fa87e41f847e01f747da)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x29c4a7029bca6e29b0a6b29a8a6929a0a672998a64298ca622984a60297ca5e2970a5b2968a58293ca4d292ca4a291ca462914a442908a412900a3f28eca3a28e4a3828dca3628d4a31289ca1c286ca0c2828a0628009ff27509d0273099a2660996265498e262898825f097325bc96d else 0x3bd8ef03b84ed93790de23780dca36fcdba36d4daa3694d7d35ecd793588d5b3558d51352cd4134f0d173438d0c3428cf333b4ce83360caf329cb3a2ce0b362c7cb122c34b072be8af52b40ac72afca8f2a38a8d2a2ca872a18a852a0ca8029fca7e29f0a7929e0a7729d8a7429cca72) else (if page < 12 then 0x465d18945ed16c457914f451d145450d14144fd1334499119443510643f90f243990cf42cd0ad42a50a642950a0425d0934245055414d05140c502f40b500e403100a3fccfed3f98fe43f8cfcd3f1cfc23eecfb93edcfa13e68f943e3cf4e3d30f4a3cc8f2c3c9cf223c74f113c3cf0d else (if page < 13 then 0x4fc93f04fbd3ee4fb53ec4fad3ea4fa53e84f9d3a84e953a44e8139d4e7139a4e5d3944e4538d4e1d37d4dc53654d713544d1d33f4cdd3304ca13224c753124c112f64b952d54b2d2c24ae52b04a9d2a14a5128d4a05270497d24e4905238487d20f47fd1f647b11dd473d1c346d51a5 else 0x52bd4ae52b14ab528149f527949d527149b52694995255494524d492524148f5231486521548051f547c51ed47a51e546a51a546851994555151452513d44e5135449512144750f54285095424508d422508541d506d419505d4155051413504940250054004ffd3fb4fe93f94fd13f3))) else (if page < 16 then (if page < 15 then 0x56c15aa5685599564d591564158f562d5895619584560d582560558055f157a55e557855dd57455cd5725595563558555e55715595555551554154f553954c550153e54dd53554d152e54a9528544d50a54054ff53d14f353a94e553614d753594d553514d353414c652f94b252c54b0 else 0x5a696995a616915a2d6835a0968059f967d59f167759d567159bd66a5991660597565c596165759556535949648591d64458f563c58e963658a96215871617584d60d58115f757d15f357c95f157bd5ed57b15e9579d5e657955df576d5ca57215c256f55bb56e95b956e15b456cd5b2) else (if page < 17 then 0x5d4174d5d257485d1d7465d157445d0d7425d057405cf173b5ce97395ce17375cd17315cc172e5cb172b5c717195c597145c417045c016f85bd56f45bb56ea5b9d6e25b796dc5b696d95b556d35b496d05b2d6c85b1d6c45b0d6c25af96bb5ae56b35ac56af5ab96a75a8d6a25a8569d else (if page < 18 then 0x612584360f182e60b182b609d822607d81d607181a6065815604180b60117ff5ff97ef5f917d25f457d05f317c75f157bf5ef97b85ed57b45ec97a45e757995e517935e457905e3d78e5e257835e057805df977d5ded77a5ddd7715db976d5d957625d8175c5d657585d5d7565d51753 else 0x66f19ac66859a0667d9926645990663d98165f597b65e997765d99716591963658595c653d94d65219416501916644990763f98f563cd8f263bd8e963a18e7635d8cd631d8c462f18bb62d58a0627d89c626d899625188561f987d61f187861d587361b186b618d861617985d614984c))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then 0x6cbdb2c6c75b176c21afe6bf5aee6b81ad46b49ac96b21ac76b01ab56a75a9a6a5da8d6a1da866a09a8069fda7b69e5a7169a1a5e6921a446905a3f68f5a3c68e9a3968d5a286895a246875a1c685da146845a0967f59fc67e19e167819de674d9cf67399cd67319c467059c066f99bd else 0x70b1c257091c207069c17704dc127041c0f7039c0d7001bff6ff5bf76fd9bf56fd1bf06fbdbec6fa9be96f9dbe66f95bdc6f6dbd66f51bd26f3dbbd6ee1bb56ec1bac6e89b986e59b956e51b916e3db8b6e25b816dedb796dcdb6b6d95b616d69b566d49b516d39b4d6d29b406cf5b39) else (if page < 22 then 0x7461d177455d147449d117441d0c7425d077415d04740dd017401cfd73cdcef7399ce47385cd7734dcce7311cbe72f5cbc72edcb972e1cb272bdcac72a1c9e723dc8d722dc887215c847209c7f71edc7a71ddc707191c607159c557105c4070f5c3c70edc3a70e1c3670d5c3470c1c2e else (if page < 23 then 0x7825dfc77e9df477bdde97781dd67741dcc771ddc57711dc27705dc076f9dbd76f1dba76e5db476c5db076bddae76b5dac76a9da27675d9c766dd9a7665d977659d957651d937649d907635d8c7615d827601d7c75e9d7175a5d677579d5d7569d587559d557519d3774d9d317481d19 else 0x7bc5ef07bb1eeb7ba9ee87b9dee67b95ee17b81edf7b75eda7b61ed77b59ed47b35eca7b25ec87b1debd7ae9eb87addeb67acdeae7ab1ea77a81e9f7a71e8c7a21e847a0de827a05e7d79ede7379b5e637969e497921e44790de4078f9e3d78dde3678b5e2c78a9e267895e247855e0d))) else (if page < 26 then (if page < 25 then 0x7fadfe97f9dfe57f85fdd7f71fd97f51fc87f1dfc57f11fbd7ee1fb77ed9fb37ea5fa37e89f9a7e61f957e39f7e7dd9f757dc1f6b7da1f637d6df507d25f477d19f457d05f3c7cedf3a7ce1f367ccdf2e7cb1f277c8df227c85f1f7c79f1d7c55f137c49f0f7c11efd7bd9ef47bcdef2 else 0x83fa0f583b60e783960e483860df836a0d883420cc83120b882de0aa82a60a6827609b825a0958252093824a090823e08a8222084820e07981ce06e81aa069819e064818205f81720588152052813204480ee03780ca03180c2028809e026809201f800e0027ff5ff37fc9ff17fc1fec) else (if page < 27 then 0x889a225887621a8866218885e2138846210881620187f21f987e21f787da1f587d21f387ca1e087461cf87261c8871e1c6870a1c086e21b286c61af86b61ac86aa1a6868619f867a19d867219b8662196864e1928622187860a166858a154850a13b84ea128848e11c8466110842e106 else (if page < 28 then 0x8c1a3058c0e2ff8bfa2fd8bf22fb8be62f28bc62ee8bb22eb8b9a2e38b762dc8b5e2d18b422cf8b222c78b122bf8afa2b98ade2b58ad22ac8aaa2a88a622958a2a2868a1628189ee27389c626f89b626a89a62678996264898a25f897625c896e25a8962251894223688b222a88a6227 else 0x8ff63f48fca3f08fbe3ee8fb63db8f623d78f5a3d58f523ce8f323cb8f223c48f023bb8ec63b08e863a08e7a39d8e7239a8e623948e4238f8e1637f8df63798dd636f8da63648d7e35e8d6a3558d4634d8d0e33c8ce63328cc63298c8a3218c8231c8c5a3158c523138c3230a8c26307)))) else (if page < 34 then (if page < 31 then (if page < 30 then 0x91fe47e91f647c91ee47891de47691d647491ce47291c646f91b646c91ae46a91a6464918e4629186460917e45e917645c916a457915a4559152453914644f913a44d913244b912a449911e446910e44190fe43e90f643b90de43590b6428909e4269096423904641090124008ffe3fe else 0x93924e3938a4e193824df937a4dc936a4d8935e4d593464d0933e4ce93324cb932a4c8931a4c593124c3930a4c192fe4bc92ee4b992e24b792da4b592ce4b292c64ae92b64ac92ae4a8929e4a4928e49a9262497925a4959252492924248f923a48d923248a9226488921e486920e481) else (if page < 32 then 0x94f653c94ee53a94e653894de53694d653494ca52f94ba52d94ae528949e525948e522948251f947a51d947251b9466517945a515944e5129446510943e50d943250b942a507941a5059412503940a4ff93fa4fc93ee4f893da4f593d24f393ca4f193c24ef93ba4eb93a64e8939a4e5 else (if page < 33 then 0x963258b962a589961a5859612583960a581960257f95f657c95ea57895de57695d257295c656e95b656c95ae56a95a6568959e5669596564958e5629586560957e55e957655c956e55a9566558955e5569552553954a551954254f953a54d953254b952a548951e545950654094fe53e else 0x9a9a6a39a5a68899ba66998f25ea97825d697525d397425ce97325cb972a5c997225c697125c397025bd96f25bb96ea5b996e25b796da5b496ce5b296c25ae96b65ac96ae5a996a25a7969a5a4968a5a1968259f967a59d967259b9666598965e5969652593964a591964258f963a58d))) else (if page < 36 then (if page < 35 then 0x9eae7a89e8279f9e7a79a9e627969e527919e4278f9e3678c9e2e7899e227869dee7799de27779dda7729da27659d7675c9d627569d567549d4e74e9d367479d1a73d9cde7309c767199c367059c126fd9be66f39bb66ea9b9a6e59b8a6de9b666d89b5e6d49b366cb9b2a6c49b0a6c0 else 0xa2ae8aaa2a689da27289ba26a899a262896a256886a1fe87ea1f2879a1e2870a1ae860a152850a13e84ca12a849a122845a112842a0fe83ea0e6827a08e81fa062816a03e80ca026808a01e7fe9ff67f99fda7f19fb67ec9fa67e69f827dd9f6e7d19f2e7ca9f1e7c39eee7b99eda7ad) else (if page < 37 then 0xa98ea5ea8eea3aa8369c3a6ce9aea63a97ba5e694aa4ba920a45a915a452912a44290ea43290ba42a909a422907a41a904a40e901a4028fea3ee8f9a3e28f6a3d68f4a3ca8eba3a28e7a3968e2a3868dfa3768d9a35e8d6a34a8d0a33a8cca32e8caa3028b7a2d28b2a2c68b0a2be8ac else (if page < 38 then 0xb12ec4ab126c48b11ec46b116c43b10ac41b102c3fb0eac39b0e2c37b0d6c34b0cec32b0c6c2fb0bac2cb0aec2ab09ac25b092c23b08ac21b082c1eb072c1bb06ac18b05ec16b052bffaffabf9ae56b81adfab36ac9ab1eac22b01abc6af0aba2ae6ab86adbab66aa8aa9ea9faa36a68 else 0xb2d6c98b136c4c))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2436 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 4, refAt (2432+i.val)<11446 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2436) : refAt i<11446 := by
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
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 6392, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2436) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 6392, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 152207935335769613 341925681597187066 121671280385527182 191618795619944586) (.w4 342805935136122266 11199073543070285 130112656463144447 58197242924306630)) (.seq (.w4 67625997474269278 154185372455733578 96760736357227358 150663155807357550) (.w4 311107659325671519 258614392673076326 342768818035559166 52004527094564322))) (.seq (.seq (.w4 53271907536406666 244251442273388782 207803001185831430 101974753526481930) (.w4 90851849228453910 129549951190368574 138839763618571686 341929877725448702)) (.seq (.w4 121813894708659762 129691758179064670 121671284680494474 338690613644167966) (.w4 75410213437246814 18794297999032621 164177910192740306 35818032248717862)))) (.seq (.seq (.seq (.w4 149255272883519550 307159759744083394 90710321557215186 11196084286720330) (.w4 35821790415620614 71603581158294 129410283374585342 138839763565874002)) (.seq (.w4 96758726447532542 152209893613308438 50738018598982938 246505428292146270) (.w4 341925681795762974 120411257305238926 121671280385527994 172899089590887618))) (.seq (.seq (.w4 36240004368237334 303364211059393518 19354426444415542 342203205117347934) (.w4 129410837142906278 72833881584503634 138839694920321542 90848816923612442)) (.seq (.w4 244251442274436994 342628471391061974 183452864458857894 11196153072914718) (.seq (.w4 122100205891947198 121671280385529158 331089539230541210 93944049763387359) (.w4 36240949107034770 85641547047048546 341220585319506350 72836341893118)))))) (.seq (.seq (.seq (.seq (.w4 35825136349678470 90709054422975302 50175468006345238 100138680920775454) (.w4 129549053462521354 96760744946640374 70864458711377150 191617803508718430)) (.seq (.w4 149291888647546266 151082589488352881 75507438566574738 194995911343540326) (.w4 53270773662026350 50461843537856386 11192498187077014 126885280496025782))) (.seq (.seq (.w4 81418602044001910 65094831542441246 64811853532171038 84797504297436142) (.w4 50738435236236170 156580624243823710 121952991615851358 96760736357223806)) (.seq (.w4 338690613391068006 195037078539275614 128567241109347445 35396296694236082) (.w4 130261803371530790 81422991486028138 122516538522931566 84234159266532766)))) (.seq (.seq (.seq (.w4 121813001479062946 129549053462515302 96760744946640374 70864458711377150) (.w4 191617803508718430 331089539230541210 340797307951153471 333196345217454446)) (.seq (.w4 82544699532054882 50738435317499282 246505428292146270 122093479966084710) (.w4 191624546586922370 331089539230541210 92685984951863263 154183517030386010))) (.seq (.seq (.w4 246505428262262086 254488906150514874 155869880146002590 224547300565783910) (.w4 64811930607094290 103658964888912190 130255335200328054 303360671978031370)) (.seq (.w4 122515726774114078 121813894708660570 50174540530911854 122097293927062302) (.seq (.w4 150663155807358338 250590039966721218 43281573209383434 10063724737004442) (.w4 36662117864243210 36247705093473294 190069111287122450 341925681487611862))))))) (.seq (.seq (.seq (.seq (.seq (.w4 342628471337189694 91413789802171266 33286655897308790 122655893128946094) (.w4 183452864485330330 129699003732790662 50174540356980106 122097293927062302)) (.seq (.w4 338690613391068546 208266402444676446 281969462821326649 332776116994639974) (.w4 127021937729799750 73398575229505046 103940439944923402 122656459984670074))) (.seq (.seq (.w4 56648473382555042 244251442267621250 52145930311108402 65093813587085306) (.w4 121952991649272122 100136877004230014 50737567825077770 338690613468664926)) (.seq (.w4 246505428262260062 157104027407028410 33998065614782758 919219850124374) (.w4 89579585445366526 87617691468237458 56516257309066854 121388869103322082)))) (.seq (.seq (.seq (.w4 56648473382685202 155164672279250818 308288335143962162 29486696401667562) (.w4 44272374831449082 129695395968390430 50738018591378826 137855537495872606)) (.seq (.w4 122381702316099550 154185372455733578 122656434214607710 150663155944330566) (.w4 157138123006518466 122100205891944734 150663155944330566 157172303233617278))) (.seq (.seq (.w4 81283697118619101 33293673873221078 71479026977306 35819041863569778) (.w4 11194435058729798 308288601508479310 80433100300817690 183452864472615210)) (.seq (.w4 52153674179349894 121530542904772602 100136885609237382 50175468070708746) (.seq (.w4 122097293927062302 338690613439303042 65136376787307870 89016476434498037) (.w4 224410140737080842 33291367683135734 140390233840749858 52145161518123538)))))) (.seq (.seq (.seq (.seq (.w4 83672171429694342 246506416218506642 152208506338872734 207800286713677626) (.w4 341925681510024202 129691758102390182 121671284680494474 338690613644167966)) (.seq (.w4 47608740880125278 253965150696571794 140386712242559186 122375453142092310) (.w4 154185372455733578 2186209334860638 152208506370198086 339117412935862074))) (.seq (.seq (.w4 121952991538251770 100138436077751678 120411257305245194 312229280216748218) (.w4 80720510947366018 33854325974566218 211121265648046 10485271532209074)) (.seq (.w4 124630796359500066 92534965242497558 42997289256682322 129549951134144274) (.w4 129691788416067062 140386991219871114 100136885609237382 50175468070708746)))) (.seq (.seq (.seq (.w4 122097293927062302 338690613439303042 235493996504091998 7530896898986606) (.w4 352879888793894 43985458017540422 36386982389810406 137855537464543766)) (.seq (.w4 244251442274438550 35821434080006430 129550844595209042 70863518283539958) (.w4 122093479966084710 191624546586922370 140425426881160602 46795492058140721))) (.seq (.seq (.w4 140385646791295902 90847141830403494 129691758102384926 152207660547377950) (.w4 122100205891946298 150663155944330566 140424542119333246 247632333105341149)) (.seq (.w4 19917466543263874 303367127331832754 103939194326290122 50738435174631954) (.seq (.w4 103797855587865694 342628471336275790 244251442274438550 264097640192348446) (.w4 139170146 0 0 0))))))))
def a0 : List (Nat × Nat) := [(2431,85408050778171209389207062385623556125),(503,133605696438336),(462,133605696593984),(53,392117785032322498547880889093315003324167765360893980),(997,73450508475637101943324689),(1061,54962471912638088039432202144467075124180692661736629543954917501465012609038)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 152207660309745813 122100205891946298 150663155944330566 331088654468713854) (.w4 115898337712836759 66506093544546734 29917065129953774 90848816841822358)) (.seq (.w4 71849178920848994 103797606479892070 342628471336275790 244251442274438550) (.w4 121671284796887326 65095733517290910 150663155944330566 10767399303549079))) (.seq (.seq (.w4 32196524638801566 118299821171872753 18654216870401350 47358171274478022) (.w4 224831794930058554 326444136960825578 36382026060333970 39626993918083990)) (.seq (.w4 29907809430869318 142780022388326855 62989283916195174 122097225110718762) (.w4 262828795001376130 100142245743627794 142823470359448926 10488595752622161)))) (.seq (.seq (.seq (.w4 115619624116100158 339111335473381830 190489798987547474 165438685022064174) (.w4 149395710851483486 84233012510394898 129552575496127906 129691788148811254)) (.seq (.w4 137855537495608714 122381702316099550 154185372455733578 122656434214607710) (.w4 191616076959912290 331089539230541210 125892369844179095 120970900193743718))) (.seq (.seq (.w4 39624447206689250 19494059898503546 142781005905339814 190491212156046162) (.w4 168816225828802094 66362774643348722 9924859908393098 149395543287071046)) (.seq (.w4 65095733517294930 137853961196342150 129700051710576606 90849796206562710) (.seq (.w4 56648464778856190 50175468019713678 183452864485333790 129556380779745566) (.w4 338690613438785014 121952742504467806 15942479750696322 156571059275110678)))))) (.seq (.seq (.seq (.seq (.w4 11897022987307538 341925681510023998 121952742542609806 120411257172200834) (.w4 225992041693384890 9085331263789609 191617618826694106 209071493069769274)) (.seq (.w4 27234694770920250 31321004152916766 51868956668264450 51722949285055166) (.w4 11899771728496106 341925681510023998 76914525705932158 246508606734665170))) (.seq (.seq (.w4 340939432544767374 154180690980834918 120411257305238034 312656092780138682) (.w4 336293059676670850 101124581951602826 88176849054141266 145594686497298230)) (.seq (.w4 99010410365650630 89439298786888478 77336875555032442 121813894708660018) (.w4 129549951127454034 90426647405078006 48772993677592998 333197603628190274)))) (.seq (.seq (.seq (.w4 340939432661031190 154180690980834918 338690613571029522 121952742504467806) (.w4 321700818032463234 304601373131870469 327151844700261678 51869274321659222)) (.seq (.w4 339961859310291510 50456311819215798 11896185628853654 121537255938523966) (.w4 90426647405071754 48772993677592998 333197603628190274 121671284796889366))) (.seq (.seq (.w4 92538856723516014 191616858645793302 331089539230541210 153902578973844407) (.w4 305613030215977618 336434552964589010 157274953069431582 225964205938385846)) (.seq (.w4 340939209180645514 90848816952838714 50175566813005290 90431359047113502) (.seq (.w4 35818582078325074 191617816598351458 48769252827925886 129694193394066842) (.w4 248341465545017922 50177714370448158 246507558595926814 92537658223431054))))))) (.seq (.seq (.seq (.seq (.seq (.w4 150663155944326506 120688045430902374 81278242491273594 214554303431484343) (.w4 309839213751501690 327145131647634030 90848816922958738 90426170810500498)) (.seq (.w4 121952987204485458 92539054095271274 183452864479694206 120411257305239838) (.w4 150667004033043854 92401056788588022 58762043099161794 101965940381261170))) (.seq (.seq (.w4 100145084667596402 212586718581293830 96757979077879046 19642245118361602) (.w4 90709058718076310 244251442259495446 51159642596378266 262828795001374202)) (.seq (.w4 11895077512089106 121537255938523966 152211551514070410 122092414983152230) (.w4 120411257305239838 339574479053197498 27238452873726029 101125105971693230)))) (.seq (.seq (.seq (.w4 151787092982695670 145596850914789358 127723151376721134 66641664213718158) (.w4 250871060634731974 309838225937599086 303361999265013074 122656459956750750)) (.seq (.w4 62982798524878242 244251442267620842 50737756554987478 51300899825587294) (.w4 50315191882941870 246506416109067566 29205852785805834 191617816598351458))) (.seq (.seq (.w4 48769252827925886 129694193394066842 23998826705560770 89441278883990402) (.w4 218214418722792806 50315191891464158 11895077400550702 48775974458819390)) (.seq (.w4 339813133141084646 55804598248868322 121813894708660182 264098563465742474) (.seq (.w4 87472070715183458 122375453135539814 246509164816828746 90849791910677902) (.w4 120411257305239838 85402575110474258 135744213114491473 24279856193146482)))))) (.seq (.seq (.seq (.seq (.w4 127725934565067258 62138622800101922 27095052757304966 74804691944147322) (.w4 138841631933139490 156578515368087802 90709058718075370 53270717792848406)) (.seq (.w4 82967268458694530 59463875965946278 262828820771964822 29205852858945042) (.w4 48769261417467490 52004849228385894 103798104831232702 244251442274438550))) (.seq (.seq (.w4 55812848869248414 191618795703305634 121812022167807386 339855954056911710) (.w4 52426705265301057 52006709184242942 50175468070964630 11895077512092446)) (.seq (.w4 122100205891948134 103797610774859134 191618795604085174 339850447880660378) (.w4 96759830030918433 29205689614274270 48769261424935930 121529645262638694)))) (.seq (.seq (.seq (.w4 121813894708660398 86634294585927158 121672263904464270 246505385514308934) (.w4 309385842393157818 225820964723461342 90429683891771546 251182720575537490)) (.seq (.w4 157416811372548713 71708123364134246 316454360981768894 99016436199793070) (.w4 90709058718207382 244251442274436586 129693549108070358 50738250492612382))) (.seq (.seq (.w4 103804332398548062 327149091553872010 121529593676899770 246511879238258058) (.w4 191618795645767054 331089539230541210 154463570363196731 71521980583806)) (.seq (.w4 157417687706051114 86485989172906558 303363730004050502 122378760237025442) (.seq (.w4 86907952501951902 90426170810500498 129549951127454034 92539054095271274) (.w4 121813894708660398 1154369136118 0 0))))))))
def a1 : List (Nat × Nat) := [(228,3204937668414474432641986866700302),(2319,34714276950356836154606504498897485895920569597956),(113,12656010332785494139196890317941965932327605928821151756304390),(1014,40380128050971141594566426595244441644),(921,16309289024),(1674,167631133538276755163922181255906283320268103385989127),(2389,1059748007151513287055413223564),(2285,49330832077827594425476140304553891294336729096320),(2201,8966203110490085777533),(615,1094497863277191182),(2414,8966126521256860704892),(2198,3579442483925032515983645122297415984425967623),(1784,128717282119279094867462657459821895434572602401857550),(2382,73450508439618204756983822),(268,247528968025118245874124798048729785546048057971382244725350707947151045858291459326621319182)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 157282202814841905 90848692602217554 333199725383586078 191617803508718430) (.w4 88880321771021722 251112018178811194 133914200796234310 65514454118240298)) (.seq (.w4 90715479628916026 11895077509989778 136167241693597286 50738250519611974) (.w4 87478783749330014 339820649431894154 154180691008358814 338690613554646402))) (.seq (.seq (.w4 335352354429537630 91836247086400633 146158521061278822 77761433063334318) (.w4 96759765675088726 207942389996660210 31315326098149910 335307648260440066)) (.seq (.w4 339820649431899474 122515718200428682 77337313667648926 50175566818904374) (.w4 90431359047113502 129549749322973522 121952742477866486 103797855519837570)))) (.seq (.seq (.seq (.w4 120411257305237918 157277275654295738 122375453274743890 83671209340767646) (.w4 122097294010942866 154182516327255426 217509790690089815 256670615012449406)) (.seq (.w4 214557107997185345 152216065632181074 134337611357554374 260161306797609210) (.w4 244251442274442178 183452864458852310 262828795001376134 76773788333575698))) (.seq (.seq (.w4 246223188906674974 90848872991891886 93944917126222110 11893209005106490) (.w4 122100205891948134 90709024357813630 150663155944330566 61013799907468482)) (.seq (.w4 121671267633399794 50737567572364682 121812022199260254 164215568589462366) (.seq (.w4 70620186351569 35119356237161090 124773230444878778 309129899615260118) (.w4 10203783872717442 164176720475914990 250020747521493254 246223188906674974)))))) (.seq (.seq (.seq (.seq (.w4 335309933214769582 246504479041457030 92535261661956630 341925681510023998) (.w4 121952742542609806 120411257172200834 93909733851992250 26398649553066034)) (.seq (.w4 90848817066999990 29205852785807646 121530547397398114 129691083838918026) (.w4 338690613415184798 244013724486929758 333205261636148113 90848816841827802))) (.seq (.seq (.w4 246506416218506642 191617816598351458 90427549381102974 120411257172200006) (.w4 243971079737118906 89443117175184151 76923407633163710 51723795304221294)) (.seq (.w4 154185372455732714 29203391842687838 121530547397398114 129691083838918026) (.w4 191617043266472370 244008218310682010 277331014200530897 123643731413500910)))) (.seq (.seq (.seq (.w4 75949158671554 307303877198286066 123638246623352786 159110586713473802) (.w4 76918876604275798 90851896415816118 240168526135755770 309167901773463738)) (.seq (.w4 31323525250091629 307308150805299202 243978419861914378 90853571453061822) (.w4 29205852785807646 191617816598351458 48769252827925886 129694193394066842))) (.seq (.seq (.w4 246223402569533854 340946734158389862 90853571453059134 122100205891948830) (.w4 150663155944330566 129693308632239486 340979195319355974 326163048506136085)) (.seq (.w4 185141186020052510 338827966441259010 152214081462668062 246223403715599322) (.seq (.w4 76352859918639534 90426170810500498 121952987210645842 92539054095271274) (.w4 183452864479694206 341929250707934606 76920482792672642 191618795849976430))))))) (.seq (.seq (.seq (.seq (.seq (.w4 331089539230541210 118435907326745431 224406150678253050 47505746350506002) (.w4 304633154780988730 19774826257124638 90850826886651594 35818582003224862)) (.seq (.w4 191617816598351458 48769252827925886 129694193394066842 246227681285573022) (.w4 37372929866572994 209628577161609222 225009907213864222 95209076250184529))) (.seq (.seq (.w4 305613210526222762 71426266374933938 326443660226661874 36382026077769338) (.w4 70542719517590 248056371149873698 92403457872304378 50174540328405522)) (.seq (.w4 183452864472619806 92535261747940742 341925681510023998 121671280385527182) (.w4 123640548668147050 51866469667244446 338690613642594926 246227681343769950)))) (.seq (.seq (.seq (.w4 224409534312588482 248194540145676158 71354473055358 120687393544806954) (.w4 264096085314701874 77767446114271814 92121982681949626 340939432503090006)) (.seq (.w4 87331384880466378 35819179119413662 90848816925967166 78187128743856458) (.w4 154183517030385790 129689958673747334 191617816598351458 121531419069457818))) (.seq (.seq (.w4 78224963177352586 16959853165088033 212096332631731 332214653075524934) (.w4 70675838993310 31887178420424370 70388080902286 225638502447252502)) (.seq (.w4 207802941084729346 36838400680199190 96758949585425833 248474786643380178) (.seq (.w4 244675145037981166 36803727325734406 84093224210336642 20485364130846854) (.w4 122797201768124790 244251442246124990 183452864485328854 51159642596380038)))))) (.seq (.seq (.seq (.seq (.w4 50315191903651322 117025886712700206 76919585172425986 49753474821982830) (.w4 81420410226806374 341925681734952190 122097293897043326 78182846758325634)) (.seq (.w4 150663155944330566 145598885636318402 100138929946035654 93952441883886614) (.w4 122656455862722250 53270717827582482 154185372455733578 129549221040036702))) (.seq (.seq (.w4 121532668906513910 123640548660678026 150663155944326534 195098467748613734) (.w4 145629741768970282 120544220802388525 71569679439957714 65236471005650258)) (.seq (.w4 93944620725243946 11895077353752534 121952742484807270 137860519617301386) (.seq (.w4 50175468070701958 341925441072732958 154183517030385202 122093445808198982) (.w4 331089539347975558 333203943081150803 96759585194312278 90709054422978382))))) (.seq (.seq (.seq (.w4 244251442274437654 341925681706242334 121671280385527182 103797855520754098) (.w4 150663155944330566 333623070686028994 250161901513677582 116182338016315830)) (.seq (.w4 17915475768053022 218216200878621134 40885204782616870 492591949480466) (.w4 34129878278278666 92118533938551298 246332939059791238 148976672431081058))) (.seq (.seq (.w4 257059975343441346 122375891254313782 83670483428773394 50738018705671570) (.w4 103937394780345438 103795416018782382 157282202762284266 327150921051474058)) (.seq (.w4 341925681487747934 121671280385527182 154180686684294758 150663155944330566) (.seq (.w4 154463204288079042 96766358441237390 71629347825094 3166677358149654) (.w4 81418898509072726 2984426 0 0))))))))
def a2 : List (Nat × Nat) := [(1823,1605781613093293593451942774994329003440087054),(2208,15619747460619396536252505703420346374),(2183,21103462019958711811750469413757902852),(1598,21270224108097483283373592624794558469),(555,16309289087),(940,10465931352383109002665057155383300),(261,9335146999159369883652),(1034,49328178226528372791940086156246444373121763115024),(596,8966126521256659353616),(1166,8966126521255451303951),(1543,2292152469157117802022559522365445),(1664,84565774196358695450562793159337389639154367062990858),(826,601706565358834867695237603333),(22,10536739576162701165905923657449065301229792250078131582868807104962023609747161292973668234293189014345101693231639340072966)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 93944620679761129 157274768400783390 115760129820664914 122656459967366166) (.w4 50175244703042066 183452864485333790 11899840514691358 121530547397398114)) (.seq (.w4 78182846728048010 92116459338667334 150663155944326534 209594429049212518) (.w4 16958946803777614 315924009890420594 23717219705621305 342489692379224318))) (.seq (.seq (.w4 74098556138228562 333202916662515218 264103537211153374 157274982922257486) (.w4 90709058717951058 50174978385447446 90431359047113502 122100205891944786)) (.seq (.w4 103938348263214462 338686284176492718 92398119057952094 146834026162881558) (.w4 259876722197988254 23157190389990266 28218676111542930 88882477882214826)))) (.seq (.seq (.seq (.w4 195141854261742438 333198488380577006 50174540291967510 183452864467245854) (.w4 11895077512088966 122100205891948134 103938348263214462 89161904081406126)) (.seq (.w4 338690613412562374 76958325809155422 89302645928037969 154354834655740354) (.w4 125893520997422909 24280237312020770 67489189851237010 218216218056919866))) (.seq (.seq (.w4 144889246438463550 264104271482390510 28921624982258226 315888013546951010) (.w4 90848816954150294 154185372455733122 341925681487747934 121952742542609806)) (.seq (.w4 338686284079369602 36806811157597534 32584539558225090 33284418452132170) (.seq (.w4 315885934994070470 90848816886121494 129552815854522654 338690613438785014) (.w4 121952742504467806 257867387361889666 65378019064775922 101969350549740707)))))) (.seq (.seq (.seq (.seq (.w4 216954421249639094 103661031005946638 264096158404774254 124911468136563954) (.w4 90848816954019226 183452864485328690 50315191903653254 87327974567255342)) (.seq (.w4 36812111082491322 2043079532286238 116186319274583294 129555508897844462) (.w4 121532668906513910 129691101018787210 32585326428890522 154853043637126078))) (.seq (.seq (.w4 165165074141347846 327147403584406286 209349275469021998 50737842469150034) (.w4 123640548660810846 154179041909737730 333196066031078282 116463813044142142)) (.seq (.w4 125890093706186014 225394701931974134 341925681487747094 121671280385527182) (.w4 338690613445855762 125794234268454238 337280554370009913 340797823113300334)))) (.seq (.seq (.seq (.w4 26532072548010230 96760860944040738 121814916980611334 82546404783229458) (.w4 103934998302623122 36812111078426798 129548924913389854 246505432556709366)) (.seq (.w4 49334337379831182 150663155944328806 101091323085390882 221399142309070) (.w4 150240221638624714 101967473792189170 178812650772302694 20621098005498102))) (.seq (.seq (.w4 32587349329642050 90848816953888150 82967109588032814 84233364840580498) (.w4 11896035231073698 81137505056655794 103939340321366446 246501777736665262)) (.seq (.w4 341925681679633638 121952742542609806 129691100991524226 331089539230541210) (.seq (.w4 103657788095106491 65374154798474610 157275004471281910 82546404783230342) (.w4 90431359130994066 122100205891944786 76776013010636158 78182846758324482))))))) (.seq (.seq (.seq (.seq (.seq (.w4 338688723585406278 184763241889336670 327147008267724289 264096158439248010) (.w4 31323684058633346 90709084373844450 50738018538555926 129689958557619294)) (.seq (.w4 36812111082490290 333198389632373022 217935546443300926 191617816598351458) (.w4 121531419069457818 116224085033291146 327146553128717157 103796477025132330))) (.seq (.seq (.w4 246501777736666342 121537255938525718 303362042101042570 191618795646157846) (.w4 121672156557813146 23292996102628546 92683291886813998 220890655607032706)) (.seq (.w4 74102941406012738 122515718148791218 53271911828360606 50175446558771350) (.w4 50738435150387998 50456711118656606 246505578717185430 129552815854520842)))) (.seq (.seq (.seq (.w4 87331333226833398 36812111082489990 103939340400397710 191617635978774702) (.w4 331089539230541210 250865412807364847 123673430995436922 129129667091829277)) (.seq (.w4 96759808848892426 189366948549167458 277323802887392134 327148945420780342) (.w4 83670955910171154 11899840628721042 121537255938526822 303362132270058890))) (.seq (.seq (.w4 154181631606195222 116181663600806794 150663155944330566 71428717552313538) (.w4 332635087443267546 50174540385815014 11895077512092446 121537255938526822)) (.seq (.w4 81137505022840202 121671284601594286 93944659428315422 120411257305238758) (.seq (.w4 184722395678347450 66641762732678106 157278921481463038 116181663670012774) (.w4 87328734940956806 244251442281122322 11895077512089886 122100205891948134)))))) (.seq (.seq (.seq (.seq (.w4 150663155944330566 36841750689811838 150247437327469393 84233364758921970) (.w4 11896035231073698 121537255938526822 122381487571013002 77337781807287178)) (.seq (.w4 246506416218506642 191617829278125454 331089539230541210 71003856338980071) (.w4 28926181778466026 116186856319029478 103796725994560474 336861356823487810))) (.seq (.seq (.w4 90709050128009838 77337313632913942 244251442273782058 121813894708660018) (.w4 126742129162257818 129689958528392030 121530547397398114 92115407103659402)) (.seq (.w4 103939340362647686 120411257305237678 202496165422106870 58760806956337917) (.w4 89863972311733310 31324268377604870 306881046148876270 122372128759031230)))) (.seq (.seq (.seq (.w4 67627135640604066 246506416218506642 122100205891944786 121671280385529158) (.w4 338688723585401878 84056971520314718 122514245153787434 50738435150384542)) (.seq (.w4 246505428262261854 78182846758324482 150663155944330566 84517110864389314) (.w4 333482123711024006 154185372455733578 103938348263349086 120411257305237678))) (.seq (.seq (.w4 166393075180835002 244534338901575114 103658831772984390 92678228191419486) (.w4 333206404179756866 80719127977857378 90848816911288578 82544991612247342)) (.seq (.w4 84233364840580498 121813001479062946 129689958528392030 121530547397398114) (.seq (.w4 78182846728048010 150663155944330566 76817588263519254 89581530959253305) (.w4 155693323729833366 33284418294457546 303817695367602758 0))))))))
def a3 : List (Nat × Nat) := [(546,601706565321806262212409802768),(1096,85404643209547167958655949605836259333),(1029,46951609926329623308292119181560235915554502819845),(316,85405434292853909430148597490015879173),(1832,1064705511698830072078535073934),(878,20463342370293082659655401098965753822380103557136),(261,16309288975),(545,133606837846189),(576,131782101911017514264240285),(2158,11693407049045879829505039968391365802955532017678)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 49751065236808121 93943873424105915 36805625690792378 28222571623424430) (.w4 121952742682594914 246506489315790438 338690613438385550 260127334753701214)) (.seq (.w4 127581554781782602 101966580281976326 103798104672642118 156580624206209466) (.w4 90709054423109014 244251442274437654 121813894708660570 121537255938530142))) (.seq (.seq (.w4 49753088084741514 154181644448899502 120411257240098118 303827157018415290) (.w4 73817768469531473 236935798727966722 267050266788432222 137857014975498942)) (.seq (.w4 122374413803128818 50175468041342366 50737567572368158 11899840514692190) (.w4 103945069894110822 76781557734115502 191623361328648478 121531419069457818)))) (.seq (.seq (.seq (.w4 331088667353353610 95209651846418603 101121944989927046 261992453178067450) (.w4 73321563359214 28922157585737150 90848816954150294 246509164816828290)) (.seq (.w4 36813287948616018 154180261680448902 191623361328647782 121531419069457818) (.w4 150100257328401802 123358103029846187 150106699735045346 121671267670367570))) (.seq (.seq (.w4 50738018596228490 121812022199260254 78182846933179230 150663155944330566) (.w4 198517843658908866 253967620611575790 33708017898947482 31454830795096350)) (.seq (.w4 11898165511914362 342348387973110835 22166676284712186 166563210487332870) (.seq (.w4 101974762208559778 90426604611240750 341925681597448530 74105028656563222) (.w4 303791852412935506 121671280385526294 262828795001374834 183452864485330450)))))) (.seq (.seq (.seq (.seq (.w4 246505428262261022 122656459943512970 120411257305238406 101929851025428666) (.w4 250867594678310050 20337192003772846 71145967996175010 64812381578004470)) (.seq (.w4 341925681597448530 50456711210928714 126878713615156630 81419207665584470) (.w4 122797201808493026 264096282849904698 50738018591772030 327149091421361246))) (.seq (.seq (.w4 154180691008364986 338690613554646402 166608105891499358 101967215885489885) (.w4 99010405926507694 20057959263837146 53271907467854406 90425814328214930)) (.seq (.w4 341925681597448530 50456711210928714 126878713615156630 157282202812221782) (.w4 121529593879143506 122656459984014730 122095369685371226 103937120018566534)))) (.seq (.seq (.seq (.w4 338690613468661934 250909861416340830 103660708810920261 68753168659318326) (.w4 137153374716627450 244682575367443006 23715140907895634 92395001005022258)) (.seq (.w4 59041002094661014 68335504558983042 11893960638662066 36813287948619366) (.w4 50456711210928714 126878713615156630 84235125628014122 70303437135350026))) (.seq (.seq (.w4 103936896564925054 121952742610110638 121813894708660182 303791852412931490) (.w4 121672263904464270 120411257305242462 308117203543199930 308743490284754974)) (.seq (.w4 783451465388325 224124967765606402 226207168987335894 40885286192219350) (.seq (.w4 154460267657630550 9222478056852814 10062882923422254 40004913470182726) (.w4 139542218321362954 154463003506314570 36381875774101266 191614371716203414))))))) (.seq (.seq (.seq (.seq (.seq (.w4 207802939908260178 70426760779994 10766724949540886 224124731678327074) (.w4 319122879848981062 84374497520978818 88038954842133766 165861846748694478)) (.seq (.w4 90709058717944266 70587304372668746 341925681597448530 76075353493537814) (.w4 126742129162257818 264096158277372454 90855319724953974 122656459984276862))) (.seq (.seq (.w4 121813894708660570 122097294093781258 191617262372720002 78184272656016794) (.w4 207802510557422786 16959853075697710 87189198717293894 213646783093474)) (.seq (.w4 207805775685815174 242427455701847338 32299255756424226 90708839676710362) (.w4 11899771728496762 76075353493540450 126742129162257818 84094525618457126)))) (.seq (.seq (.seq (.w4 27375926202142106 70019617089063614 55812848910409126 121813894708660182) (.w4 78182846925047866 157282202857573790 327144916713278846 154180691008364986)) (.seq (.w4 120411257305238914 331088899308591966 68049317984898523 28642757104438098) (.w4 6267708060934702 51159642596380066 341925681487743498 76075353493537814))) (.seq (.seq (.w4 126742129162257818 264096158277372454 122515705315660150 183452864485330334) (.w4 103944803561311622 165862082842265774 122099042139832902 191617803538598422)) (.seq (.w4 150667004031739290 331085248562269798 103653892559770059 245378385846797158) (.seq (.w4 90426604603771782 220890316330303826 262828795001374834 27377180332592658) (.w4 165867279792671422 74102030735058422 264096282849912062 50738018591772030)))))) (.seq (.seq (.seq (.seq (.w4 157277890709492830 122099042139832902 191617803538598422 150667004031739290) (.w4 160201952957894246 245939746795749378 11895085891522010 76075353493540450)) (.seq (.w4 126742129162257818 84235125628013094 129692548334946570 165867279792409058) (.w4 50738018530174454 333198265094968414 122797201726835594 303791852412935506))) (.seq (.seq (.w4 191621613174589974 121531419069457818 331088667353353610 144048438145486299) (.w4 306180953791987890 11899196181646934 255339867745490246 6267214225802030)) (.seq (.w4 317154951718048930 90712189654073914 129552815854520114 126877635419898902) (.w4 70019617099417942 70581553683176870 35398070430666146 124773041307716486)))) (.seq (.seq (.seq (.w4 264104065302861958 90855319724953974 76072325568859518 126742129162257818) (.w4 154183517030386010 122519506361978254 96759409195421086 120411257305240170)) (.seq (.w4 101930207507714234 93943147735356578 123786148168930218 84516029328723158) (.w4 96757858731631022 92678425782063722 81418898519558486 90709054423115006))) (.seq (.seq (.w4 64817067350099434 121813894708660570 262828795001374834 129552815854521874) (.w4 36805239156057590 303791852412935506 191621613174589974 121531419069457818)) (.seq (.w4 331088667353353610 182328090010887423 70442280554401394 26961659438238202) (.seq (.w4 162910306497004302 122797201767993762 70587304372668290 90427553733346722) (.w4 151751562 0 0 0))))))))
def a4 : List (Nat × Nat) := [(2158,16309289133),(2193,2596428233035621470246940371582993),(229,5753897175491277490425385866533227985165877252),(2367,16309289006),(1157,39789547381832906075307971280443866303559044297308510148722663687532472844272446044635167)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 157282202816025109 31317958860279442 327144873935831042 28922677220549050) (.w4 11897022987314430 122100205891948134 150663155944330566 331088654468713854)) (.seq (.w4 101965012632769047 103655412913087810 49618531275841966 31319062670017926) (.w4 28922136110891010 327149091553879294 78182846649016762 129552815927656786))) (.seq (.seq (.w4 50175274760480246 191618795617065758 121671267501155738 120404660170984842) (.w4 338730054150069086 96759375039105681 133492671015227670 101965811450579846)) (.seq (.w4 133213107300934062 92685972032916038 121675012645652810 154183517030386010) (.w4 150667004033043854 152076113074693314 120402388064603014 244251442274444698)))) (.seq (.seq (.seq (.w4 122094369140314398 191618043157908866 84241821500510062 156576054531130786) (.w4 121671267501150494 246505385312456070 331087769907302586 77053910254128011)) (.seq (.w4 71283780660955862 6828768303841326 233417224072792814 150948247185065342) (.w4 90005865170143974 214558125782535626 70583645138388370 131241743030879794))) (.seq (.seq (.w4 89164721591487386 151506713130502726 117731004575975590 50738435230338398) (.w4 92678808030086558 138699146535279083 133631995540081518 102811722480682366)) (.seq (.w4 104500379209633150 133772513912359042 53833826662157774 155446933199717786) (.seq (.w4 50738435244886602 134203531100358046 286229464817274130 16818793443825577) (.w4 25548782742340302 211116972638734 7255078301533226 89305046717239758)))))) (.seq (.seq (.seq (.seq (.w4 125049048821861826 16959264714329578 14995536864150654 233029689200285650) (.w4 49898683224885953 31174111949425266 229191001963300238 91556859644936938)) (.seq (.w4 14992577649379850 90288173399611346 151506713061822154 117731004575975590) (.w4 50738435230338398 92678808030086558 332356185193748971 227507044072491634))) (.seq (.seq (.w4 1197301625461082 18506981866407038 233421587861805438 166285966108199478) (.w4 246504534867906250 124204422005073306 120405016656023010 117730703812661434)) (.seq (.w4 123217215143086426 331088113312399902 88321237418544843 331088534211860434) (.w4 98169038931664107 121112929372579226 144609364918864014 246504590727123350)))) (.seq (.seq (.seq (.w4 120405016610671514 50175365192945850 331088534211858138 152071269334417443) (.w4 260441845405911194 48063336212530526 122093806394088822 134195533842812290)) (.seq (.w4 80301073085828446 124345653375076682 83496581323885842 100278640948611322) (.w4 338689363603819926 97189300966294467 78043015396004066 48063336229575146))) (.seq (.seq (.w4 76638110173432362 338689363601723110 133772513915504874 133211204671311310) (.w4 94085671989973455 6695096024507558 104078510202622230 98165895053381334)) (.seq (.w4 214557490096178114 50175468031510658 77902265107025626 50738435249476214) (.seq (.w4 90293434733495710 117731004409913130 246504539202456458 286234970966921402) (.w4 77480748445538889 120405016610668578 50175365192945850 331088534211858138))))))) (.seq (.seq (.seq (.seq (.seq (.w4 3730976034822515 125049087494133738 331088534211860434 97465471748965775) (.w4 207096723842472306 280703676012757554 246505436887847682 134195920389875098)) (.seq (.w4 150663155725700370 308536654344294090 94369182560749770 87189199898348438) (.w4 15692803330351978 119277824154082350 91975829379155062 10485984553146714))) (.seq (.seq (.w4 494958618412158 239325625968558082 48626303363914354 246504479046566450) (.w4 125049044526762570 76638110184443370 338689363601723110 124345653375076474)) (.seq (.w4 123217215143086426 277324103502204618 331088113298903502 336860102646340211) (.w4 104356849954127978 265362997502747094 33852006816484138 125470299218054542)))) (.seq (.seq (.seq (.w4 76638110203579658 338689363601723110 83670955872421274 84235181508855186) (.w4 133211793019307426 117731803382743862 239369387452730250 33148246205858881)) (.seq (.w4 15558701782209882 76211602740284266 6272655928134486 77056732048335426) (.w4 127161017416353222 100278636669110838 77902943750918354 28084479922872106))) (.seq (.seq (.w4 238205502678041970 133212926870494922 50174463005493594 133777530406504578) (.w4 124345331303124710 120404647268912402 338689363719162386 123260959424055818)) (.seq (.w4 77899748218836461 122515701021217886 171217490652630430 131067815399592122) (.seq (.w4 150663155772493250 152077256524861727 83670956140987330 246506416218506642) (.w4 123958255981891770 53272813735844785 246506416218506642 249496095594844346)))))) (.seq (.seq (.seq (.seq (.w4 256081160857911401 95599941109487666 27379671364207282 251850704017493346) (.w4 185006551646801622 20062705008053902 81279084370135818 338687104422056162)) (.seq (.w4 50175468033607914 50738198980139806 246505428262261854 48344244309790906) (.w4 124345155228994834 48628584263912930 152212298976920918 31218642039672238))) (.seq (.seq (.w4 136452079551578221 104535490356641834 68752339737970569 203727352111237974) (.w4 157422004175702722 104500456424149186 77056577453099670 135464529166535170)) (.seq (.w4 31176534190917786 122656459984670078 80301073016884642 121675012645652810) (.seq (.w4 122095369685371006 51159642596380038 262828795001374202 125468946330360670) (.w4 341928245688602058 48063336299957778 123220316205815278 145277225072134730))))) (.seq (.seq (.seq (.w4 104078243967731902 338687104448924562 121671284794787218 126742129162257818) (.w4 120968576496900958 78787913157774710 104359727517735857 82552872830570722)) (.seq (.w4 154185372455733578 121671284707629918 77481804943756187 122374435235236030) (.w4 338687104421268894 244251442274437242 121671284707629918 131064190282436122))) (.seq (.seq (.w4 233415527552975426 125049040151447722 117730738081959374 48625719247316470) (.w4 123220316246181206 50175468272159306 150667004063193886 131065547461823886)) (.seq (.w4 125471055134789090 103759631420689682 338688440354148578 154185372455733578) (.seq (.w4 121671284707629918 19636661485994871 217941300469531202 152174487282975550) (.w4 97180071387663810 122656455659687690 246509164816828746 64144823430877370))))))))
def a5 : List (Nat × Nat) := [(2406,1990880),(2429,1094445636474437697),(738,1094445632783392815),(1850,314458835273050535407498035231),(1658,18742986440468096483358),(8,633901471406584182727726669840),(240,153543024918530303646892076),(1628,5192928281402973337187186274304016),(355,34154847907997604110401553),(1403,1153055109162590334),(1095,1990862),(880,9445827436664331305004),(1772,1094507212347605137),(931,1605826531695117404958993071008918569561931780),(742,633898751249775131111283621904),(875,133599320350752),(213,38386088276648805215232017),(221,133598985191496),(559,77380218131464020830855185),(483,1272640746879489443025846935556),(455,2854826174269505668178908570230477473922031627)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 126735059658938293 152069820828848414 119419390398499522 306040495490794798) (.w4 89157243984609758 30611290769788354 133632201698907666 44686229386889386)) (.seq (.w4 76634356399802950 50175468031518106 122094369140316958 117730669337316738) (.w4 42152013890784522 90849834990765362 13159210827451854 31736421735924198))) (.seq (.seq (.w4 33713597049274382 125049422377975810 154181786310215870 33814585714347502) (.w4 197530139552321198 338685717135692546 121675012645652810 154183517030386010)) (.seq (.w4 150667004033043854 29070856657282242 155303820833524230 264096085274722354) (.w4 156580886220050130 121952742487035566 83671209313111390 246506416218506642)))) (.seq (.seq (.seq (.w4 123219384168026298 331087662291026518 204150114388971175 28783807908350122) (.w4 120404625781362878 80301073016883754 84235100007368082 121812022226519458)) (.seq (.w4 262828820771964822 197529662898769426 155349106826350822 70388306223741) (.w4 251569216095066994 248897269810532770 101122838258843698 77478162807327046))) (.seq (.seq (.w4 341784158133624146 122374967827304822 338687533945654686 244251442274437654) (.w4 121671284707629918 92537301647429038 154181945166861806 248904270661458851)) (.seq (.w4 126738134937572846 213537981886042398 80856235355382902 122374302090856602) (.seq (.w4 83678772778175902 246506416218506642 248933145641423034 213573663543725861) (.w4 248898077229256162 126736511317773990 102353742629114142 74523646238205258)))))) (.seq (.seq (.seq (.seq (.w4 98450114509216114 253824907203383050 280703297930856966 122656455735186926) (.w4 80301073016883754 121675012645652810 122095369685371226 78747222726872454)) (.seq (.w4 493549842405302 78355252976230 124063856314881234 124204628220774934) (.w4 57360075504329922 78043015511999942 120403925705493290 338687104454822442))) (.seq (.seq (.w4 50175364927129022 56930017107581726 122094476455773602 331089539347975558) (.w4 236795237327474343 131943759790409978 338687104451022230 244251442274437354)) (.seq (.w4 122094369140314398 131986683732626818 99714316597266313 265229875246598926) (.w4 52434968736238214 80860913434431682 135465650152999426 122515718200559770)))) (.seq (.seq (.seq (.w4 53279475295653278 122097225110718794 51159642596380034 262828795001374202) (.w4 150667004063190546 131944090539854346 330210072932190398 68471934242980590)) (.seq (.w4 59187580717303850 95639217503538014 52004102135548618 94367554788987074) (.w4 19774250763358526 121527712706529774 53279475295653274 121671284794787218))) (.seq (.seq (.w4 53833650564302742 126742129162257818 90428434260365598 131944090510888366) (.w4 152177150162700478 155309846600155698 138981414885363998 227928496488909550)) (.seq (.w4 185567225352751618 77902844895891666 122376471136640810 50175468272160158) (.seq (.w4 50738435203341086 246505428262261854 213572954773328058 228769412382920210) (.w4 185607666793910590 144047823746306061 97185998141722814 338687104424677570))))))) (.seq (.seq (.seq (.seq (.seq (.w4 121675012645652714 122095369685371226 90428434260364678 228346834915100862) (.w4 20484560903406538 155306629629027466 154181786310216214 83499472048426414)) (.seq (.w4 327428569337104538 92117425644049562 83678772780273046 150667004147074450) (.w4 213572924706196878 31424384989072914 89164283569569798 68470594181831111))) (.seq (.seq (.w4 203727352111237974 200490806485392754 152209193747810798 122515692344777962) (.w4 338687104448925090 122097225110717930 51159642596380034 262828795001374202)) (.seq (.w4 124204593857764190 213572095665703538 185607666822745618 197529709931603349) (.w4 144610726587471002 94085761977618626 152070990251493702 76635305587443866)))) (.seq (.seq (.seq (.w4 50175468031518106 122094369140316958 213571541728169346 185602302408592914) (.w4 158401793455891133 120408044563927054 51731362880753170 50175468031509994)) (.seq (.w4 56930017107581726 122094476455773602 331089539347975558 61855957995526479) (.w4 121252104633782406 65939918015763034 260439367257491718 150949054634197822))) (.seq (.seq (.w4 185565558907671158 51731362880752102 244251442273388010 84233278774119810) (.w4 122094476455773602 78747222726872454 185607666823794158 95634222161663593)) (.seq (.w4 97185384269021186 66640787801842134 29070754719016294 152210473525517686) (.seq (.w4 123923385170334326 117450173701751746 53279475252661522 121675012645652810) (.w4 122095369685371226 262828795001376134 150667004063190546 150769775279147198)))))) (.seq (.seq (.seq (.seq (.w4 71708703398101814 157278556561935970 31180949392525826 155306685387443922) (.w4 120404642990327998 76634334896130578 50175468031518106 50738435203341086)) (.seq (.w4 121812022199260254 331088701740096350 211184261499226303 211212410650036802) (.w4 50738435116961981 121812022199260254 150845507195706206 136030395558201965))) (.seq (.seq (.w4 230467603886836610 4012043005396190 33707764510168122 70375187087382) (.w4 31315051113808782 90848842721726882 244251442273388674 211185859234045302)) (.seq (.w4 78747424679071934 84241722703941038 121813001479062946 122094369024056158) (.seq (.w4 322080694055052482 203864224123390802 99012523221128798 20337179242728046) (.w4 53271478064318958 64817067350100266 121952742510632274 84241722774330742))))) (.seq (.seq (.seq (.w4 246505428319405474 150663207451035910 153097306982387998 153056865770347601) (.w4 211185859234045302 78747424679071934 84241722703941038 121813001479062946)) (.seq (.w4 122094369024056158 277332585049203906 146016100112203778 265365205212660254) (.w4 150806663653692022 338687533946833358 183452864485329430 246505428262261022))) (.seq (.seq (.w4 78746385062891706 153097307187384694 70826172292525 311945598886151146) (.w4 90706198173519926 123218430715169302 331089539230534334 28788352099323959)) (.seq (.w4 24280328539276134 151081747754586694 91700891183680146 93947287943718206) (.seq (.w4 82404305620113066 120546063416759878 81278156765072742 166289440788648166) (.w4 335486735339954606 0 0 0))))))))
def a6 : List (Nat × Nat) := [(2333,40503700939031694008385553),(937,77380218131442578944671760),(1649,174242518510430320175673512591856253370379),(1619,5192898544547377402603939345596424),(559,1153055103591653408),(1500,174245343343055106465435165747279791759392),(1071,1153055099632214047),(1087,77380217897251000342020127),(1037,40378464742339540867012735791761039392),(2383,50244885307099903136680509741732234469216190315795709592822143090347802197368837498209176854515827657933086127432255736327330699877007228957)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 59041010684601661 84233721172264834 90427553733346722 341783711406034350) (.w4 121952742510632274 50175365001972414 121671284796889886 153055010103822890)) (.seq (.w4 120411257270372482 250980364546281658 91728378983420342 340516434042489597) (.w4 101967108513139194 280705376580079846 335448428609341958 98026042323307198))) (.seq (.seq (.w4 122516783557579006 91552504393698722 50175365192943746 68331763709451038) (.w4 126742129163044274 90428434260365598 341826278826905006 29065312909988069)) (.seq (.w4 280703912032937422 90287700921092946 122094618047354386 68331725055397274) (.w4 126742129163044274 90428434260365598 182154166462909870 28363472538240286)))) (.seq (.seq (.seq (.w4 214866561010194 150663207451034494 101086108800061726 73961546686471174) (.w4 91276320922080938 46101047514571206 340800937198553710 121952742548116694)) (.seq (.w4 90848816954019226 84233540783637994 123219388520138146 37235496091322558) (.w4 211782719045634 133633198125941630 246509164816828650 78041731282570638))) (.seq (.seq (.w4 338689470935141090 304249369503010142 326584208819822049 305332766310076430) (.w4 117871995179049638 182190736939228086 304208726232994230 78043015454596090)) (.seq (.w4 91552504393698018 80301073016883734 246506416218506642 123219384168026298) (.seq (.w4 37226038480668862 212495683616770 493605562680190 304249369505235846) (.w4 95212022580716817 153900989811197994 96760186805094086 126322120201933030)))))) (.seq (.seq (.seq (.seq (.w4 253686802731307086 198518286872419758 92545165941085242 338687533947096446) (.w4 244251442273389078 183452864472616322 246505428262261022 341784046413483438)) (.seq (.w4 31736318796827998 31314093336887582 43840687548072858 88317444749721622) (.w4 306360431971340478 312376220582880333 197530139552326062 88317376285709058))) (.seq (.seq (.w4 70383807832518 121672229489279878 90856384657426962 154183517030386010) (.w4 150667004033043854 153097306942410158 322223124615078317 121671267501151726)) (.seq (.w4 150667004031733126 154181786426739242 152182243993913838 91832398853120526) (.w4 118715024340485578 229057209719917874 44129361126038326 244959158502497618)))) (.seq (.seq (.seq (.w4 121529516427257178 62982798524878218 246506416218506642 78746385091988878) (.w4 150663155947211550 153061852000225774 31314093337936158 31454835126371598)) (.seq (.w4 57354895596823746 19213534143382990 91553410632843822 262828795001374850) (.w4 89443271841877522 331095277338298538 303360298334985259 253683968085004950))) (.seq (.seq (.w4 82544162880949598 246506416218506642 229089159783321786 264096982889600821) (.w4 95211863971398310 52426301590410682 340805085874031214 338687104421399058)) (.seq (.w4 50175433646606078 78750147513621278 90424779313711598 150801415114263294) (.seq (.w4 100139393955073634 121952742477866482 150663155743657346 103659295623128279) (.w4 80719213830018654 19774216544389742 207379710910075110 229054215956137050))))))) (.seq (.seq (.seq (.seq (.seq (.w4 121531492055065542 53279475252661642 154185372455733546 123219384168029022) (.w4 150663155947211550 99011286363050239 89439277310615982 154185372455732990)) (.seq (.w4 52146952548588382 322258261836237598 135743014837883645 77056298414837362) (.w4 79874647268985126 76213226270820582 122521241570183414 90708985703894430))) (.seq (.seq (.w4 76352151235922474 244251442273388778 84233278783555542 59465306295174562) (.w4 53833650564302742 126742129162257818 121534880930533662 52146965433093514)) (.seq (.w4 331089539433826462 306879525759522375 93943014361080574 79870206175414930) (.w4 76634334896130278 154185372455733482 77620437940902750 27235790230857114)))) (.seq (.seq (.seq (.w4 78747295537498814 88323204411362654 176839816439632062 40462966498068986) (.w4 39627041162724218 77900525776603698 208789026894974490 90709050128009982)) (.seq (.w4 80433804686199318 154185372455733558 90427549381237598 77619780745760174) (.w4 27235790230857114 78747295537498814 150810649241128286 74807194671352378))) (.seq (.seq (.w4 79589426993104438 138561011658327926 162626739862832774 121388778938897990) (.w4 91553483648339350 80293097254226050 74944866702787986 154183517030385378)) (.seq (.w4 100137482710879622 26537076145071602 122093484261051774 96759391944117050) (.seq (.w4 120403324464726802 331089586503361946 91552117858932295 50175365192943746) (.w4 150667004063193886 31282986045476238 208652945349477686 93942421675115094)))))) (.seq (.seq (.seq (.seq (.w4 79870206175414930 76634334896130278 338687134516316394 340805086038397118) (.w4 101971764275906858 100137474006255658 183452864472622578 200628812399186206)) (.seq (.w4 27657869376294498 78747295536454994 122093484261051774 80195288041327966) (.w4 130537042019558725 91416779020108666 70160749730924774 123358270694295594))) (.seq (.seq (.w4 150806341432583638 101121476793142882 26529847721270610 100139393825702674) (.w4 122656442804020722 62982798552534434 121675012645652778 154183517030385622)) (.seq (.w4 150667004033043854 341826278826905006 93663652531606761 62981888097199430) (.w4 64813326614332818 121812022226519458 127582422401751902 150662331043746078)))) (.seq (.seq (.seq (.w4 26536224726426818 89441519408188010 76212152601219682 117164914773001674) (.w4 234687155618779602 39343255500169694 242571083701883110 76634330601691870)) (.seq (.w4 246509164816828538 213572963364048302 150804825197448722 265367077794941478) (.w4 121672264135280806 124063684544106682 78753055178558730 89164240487226087))) (.seq (.seq (.w4 139964611290535702 16959823015773450 116607660071125362 261842099234737410) (.w4 26536084140006018 117729728739475654 124204619596762378 197246464343385282)) (.seq (.w4 89444895230986854 94085873648079078 204569904583872930 82552872830567182) (.seq (.w4 64813326614332818 121812022226519458 78746385118993246 154181786429626294) (.w4 331086253471895742 238802352857061835 0 0))))))))
def a7 : List (Nat × Nat) := [(651,29322804016803906103893590289943327276681868328989),(327,29324086466185037541186617479947552415721002876957),(1802,8965833731750375071791),(2289,601693568778634309626516332588),(949,140753797111965),(2428,1153055100101992480),(1721,633898750585611273613441499167),(49,19914721741749912073285487090786334432681460490251),(1650,386146273457298701244452784522224651820256571261452319),(1696,7626800102681103421567884111306796)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 203862218507356945 161358259942920422 100278507760452170 82552872830569054) (.w4 64813326614332818 121812022226519458 125049087507372894 154181786429626294)) (.seq (.w4 104047476060786878 197245408904418210 61012817260906234 89441699796031138) (.w4 30048083126847470 76211813195778922 43002391758439882 90709050128007274))) (.seq (.seq (.w4 82967079463880834 50737842612012434 125474993617441886 127442402130464226) (.w4 242279798922874410 150669817195732342 213573216791104910 78753055206477330)) (.seq (.w4 232332512926436782 340803247802096201 2325739964928442 68054403240888946) (.w4 232287226687325490 246509164816828714 213572731434109450 150804296984759826)))) (.seq (.seq (.seq (.w4 77906298165201446 150663194427205018 117449220155706766 242281989556211146) (.w4 129973945119384770 161787902696430874 152217994140123918 2325744226733402)) (.seq (.w4 235946921107065458 776133041527414 32017780748517390 232288180189987718) (.w4 127440173217290982 50175433668364838 122094369140316958 117729312158190978))) (.seq (.seq (.w4 124204619596762378 126740625993567718 341791326450290974 242324874626797270) (.w4 46377875058006329 92536975424293454 117449026887421338 42151184968256966)) (.seq (.w4 33713597052159282 159706570165917622 152210465100208829 338689990738776694) (.seq (.w4 122095369685371226 90428434260364678 154181786310216978 73539101347128514) (.w4 190347601243474774 70582987972610850 122094476455773602 88176634446679430)))))) (.seq (.seq (.seq (.seq (.w4 129974078285915330 152215421309887958 204562856319193578 6970321868884266) (.w4 3733303803320246 159666682691911810 117449220155709390 92255826867457482)) (.seq (.w4 77338954372684710 80298131135727234 76635275636180370 183452864492144798) (.w4 246505428262261022 150802978413678778 331095371999416514 236798789261498039))) (.seq (.seq (.w4 76634043070484078 244251442273396122 122094369140314398 94093441366953346) (.w4 147706838593021122 337702453037304054 238343581852835050 92822182518131302)) (.seq (.w4 5700824099129970 214418436149805186 123217958202055114 124063684539779262) (.w4 150802909768650186 50456032513564018 92257291479745942 242287542742752166)))) (.seq (.seq (.seq (.w4 150943325006924010 183452864492152306 121388843347414406 50174703524586906) (.w4 150667004063193886 159711968935087502 47218718192502053 37653503690473486)) (.seq (.w4 92816590499677226 242571083701885422 123219409910306766 124063684539779262) (.w4 126744538790956490 241124745873920286 151508551307297330 92118929022981614))) (.seq (.seq (.w4 260723797208797626 91553410632719078 80293097245837442 84235100007368082) (.w4 121812022226519458 213571541697633118 150661850102435346 133640675836891330)) (.seq (.w4 19775143126738114 166285987583036134 84236611792346922 122094476455773602) (.seq (.w4 93102446539115910 341791326450293478 228178610805083862 241435275199053826) (.w4 215403650126119738 125048846965738770 1485175226868930 97461550524858946))))))) (.seq (.seq (.seq (.seq (.seq (.w4 98171998214235606 242282427567383670 82552872899776214 150667004147074450) (.w4 117588574668393870 126744538790956490 147425496763961630 35262744748034782)) (.seq (.w4 231169306905873026 98174429205694074 97471111010133458 87190436713008378) (.w4 338687104421399902 82544162613692158 150667004147074450 92397921462455694))) (.seq (.seq (.w4 262689363184911122 95774263978039222 328732293880945382 205690835288394449) (.w4 328699742229306634 246509164816828714 213572851692146874 27659621716534770)) (.seq (.w4 328729991685802658 60029080769070881 97321573357656214 121251004856207958) (.w4 340798334319790802 239191343748024582 51731362880756398 244251442273388010)))) (.seq (.seq (.seq (.w4 50737756545551746 246505428262261854 126744538790957242 242282508954702110) (.w4 152217624635705534 58768219127522498 261422871860676578 231169306853186846)) (.seq (.w4 340806082378271362 93100822860731818 116748307154799866 328695133659531694) (.w4 338687104448925926 67625988848027122 246509164816828714 123219384168026298))) (.seq (.seq (.w4 126744538790956494 242282508954702110 97576296080541886 201476003262964906) (.w4 98167368172897734 19070533132946130 53279475252660718 150667004147074450)) (.seq (.w4 123218430684892558 213579203921775082 259278683579026962 334181421863079834) (.seq (.w4 211666760441102 158823211268505602 328695129237688922 123218443545674514) (.w4 124063684539779262 341787508199591370 328734982355750418 96060553548469965)))))) (.seq (.seq (.seq (.seq (.w4 254250186272475842 228488323970961306 261711558004382310 493141737145402) (.w4 31455797162606598 338687104421397370 246509164816827882 123219384168026298)) (.seq (.w4 117589755780729022 242283380922977734 213576738550909418 331095371827580434) (.w4 158401793634505531 212586907696170438 76635236915290774 50175364927129022))) (.seq (.seq (.w4 56930017107581726 121812022226519458 78745384391613278 328694785838878190) (.w4 213576738550916506 331095371827580434 52285727256515387 120404630212512422)) (.seq (.w4 50315191904176682 150667004037635374 331095277338298538 57354222615569047) (.w4 126737782743175574 80292362800007298 55806127359591826 122095369685370450)))) (.seq (.seq (.seq (.w4 78043535285095814 336056042046427422 337140349364670981 261139485775956578) (.w4 82126588750793334 93382194796234998 19774203667096910 249040270685307422)) (.seq (.w4 120404625780441914 80293075801016874 246509164816828714 123219384168026298) (.w4 242283454020652526 117449220155709390 78041340645543370 173222999775716478))) (.seq (.seq (.w4 240457332595037909 236794507093805342 94085491626548138 50175433912420482) (.w4 50738198980139806 246505428262261854 154181786310217914 153866214771329618)) (.seq (.w4 4436106450241678 73961546684896594 262265694859758186 1622048086493790) (.seq (.w4 261561698221497614 27659870792391082 50175687084542546 50738018591513374) (.w4 246505428262261854 162379671908323514 0 0))))))))
def a8 : List (Nat × Nat) := [(1650,5192898540919898971988853371969567),(1822,25579356486922539331394190218935289373522223431711),(1769,38386088290159054341414923),(1721,1153055105806245920),(1174,330780714380845790587133043014825234645021),(2335,77380218284594654498521118),(2213,601692057695525074401027653648),(2387,633898748224423546168828624904),(1230,77380218144948979981615134),(1153,474339359739469939116304729404687756246148452802260690909141780755243232231817227)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 242283453972944821 117449220155709390 78041340645543370 331089646541546906) (.w4 28781510034625031 147427035304627030 102811537766549558 45951750010119266)) (.seq (.w4 70392366695122 259313115122565358 244251442255168490 183452864467242370) (.w4 150667004033043854 242282405964483082 117449220155709390 214977357472796106))) (.seq (.seq (.w4 99150181262495182 213577155154879606 341783393648709138 201891016209048770) (.w4 204141588816533302 140673431150594922 351845873812182 311804942717222918)) (.seq (.w4 100278486265698650 62990361949178410 246509164816828650 124063809098158266) (.w4 20618662750135414 124348131748289834 242284291458406326 331095371757323026)))) (.seq (.seq (.seq (.w4 249179406144012535 239189535483431174 27662933218494958 244251442273388674) (.w4 183452864478121346 150667004033043854 78045455021705406 162350715173021082)) (.seq (.w4 331089646610621938 20336612391289079 340798759393236118 162350715132119746) (.w4 246509164816828714 78746337847742650 341787508199460110 162383271119752722))) (.seq (.seq (.w4 152212547982533965 341784819740382010 87478602479672038 94090250220250447) (.w4 173217369048029110 329818903155247809 242283454140061622 84241722778915446)) (.seq (.w4 152211311121335714 154186484889621998 331088667380357982 93102089988510215) (.seq (.w4 84241722778915446 121812022226519458 197529710054153054 241122744587063582) (.w4 138988524076728882 151508551307301382 171213182643409526 50738435405456510)))))) (.seq (.seq (.seq (.seq (.w4 246505428262261854 125469874017734842 154181786429626294 241128534202981094) (.w4 58759955585925682 330243632518858650 201470325316854730 19213727417042374)) (.seq (.w4 122797193147384350 67625988849731714 90427549495002514 27664947498388910) (.w4 151506713105074882 341784858287868070 84241722774330086 122094476455773602))) (.seq (.seq (.w4 78747222726872454 46936906931086530 27655180750231934 151506713105074882) (.w4 84241722692014710 121812022226519458 78746385118993246 126740625992518926)) (.seq (.w4 277327823087276318 331094972570340626 15702325579907319 74808999692536310) (.w4 102812972533612722 74944866568702658 55809808167799306 246505428319405474)))) (.seq (.seq (.seq (.w4 277331164588739050 150807603975490834 88316499967417718 154181786310222974) (.w4 121671319000393202 215961969142113474 193584572008563074 311804384377110534)) (.seq (.w4 327285220325136782 89301722459341586 71324456656102 117449027030950358) (.w4 151647578244097218 66645465260034758 96054923026434294 71324503703698))) (.seq (.seq (.w4 265368482356339158 120403646703010038 50175433912420482 50458102688324382) (.w4 150667004164375958 117729312158190090 126744538790956298 328697006336971038)) (.seq (.w4 24561574722905282 121251494554179350 144333907290163882 92115166789568338) (.seq (.w4 82544162880948354 246506416218506642 90427549381234874 328697006336970158) (.w4 241545119960600806 96904815366045898 71324412088326 117729312158196182))))))) (.seq (.seq (.seq (.seq (.seq (.w4 126744538790956298 197535095943273190 241615788278747366 227226896348026449) (.w4 58338573183814322 65242221864228266 96054776803427782 37652176545579022)) (.seq (.w4 39343255712105514 231168727033252406 120404660191431362 53270718058399874) (.w4 64813326614332818 121812022226519458 242283346587884382 92536498775068862))) (.seq (.seq (.w4 8660000724948942 124204417739328782 213576510999562430 331089646610621938) (.w4 214843775441342471 249460129551680270 142359639611221462 17100852564007298)) (.seq (.w4 46803201595081078 211121265640382 31455797192359938 117167517570630522) (.w4 338687104421403346 246509164816828714 123219384168026298 213572963364179406)))) (.seq (.seq (.seq (.w4 328697006336970258 152213621842577990 124063684573987062 78753055178558730) (.w4 305190676000447187 27664904716097962 152213621842582226 123218430653038838)) (.seq (.w4 124063684539779262 126744538790956490 328697006336971038 152217994006528247) (.w4 232290095720899762 246509164816828714 123219384168026298 213579199680551654))) (.seq (.seq (.w4 27664947501534738 329723181245858038 138947688814811561 77902823478725174) (.w4 92117288345474542 50738435405456538 246505428262261854 213571541728170170)) (.seq (.w4 328697109308581362 340798784370746562 243415508558482090 236516000089184958) (.seq (.w4 242289617107887258 117589961945978806 126736511616486674 154185372455733546) (.w4 121671284707629918 96161293335071242 95915061619134558 70998046344058)))))) (.seq (.seq (.seq (.seq (.w4 217934077457013510 244251442255174210 121671284707629918 125471063723674122) (.w4 124345361380085002 154181786310217186 338687392189973310 6091396731701438)) (.seq (.w4 197249321604547610 203864464642607742 147424118988938162 53271478042036934) (.w4 64813326614332818 121812022226519458 338687392239917918 331089646568278206))) (.seq (.seq (.w4 249458780938735711 76634231785719250 244251442246133146 122094369140314398) (.w4 229755363898789250 42995304871429426 203861110367126698 50737842472290922)) (.seq (.w4 121812022199260254 92538482884156254 99678454938665790 50174836786403506) (.seq (.w4 50737842497854238 246505428262261854 65658743530131642 80717580626011330) (.w4 197243776854068018 244251442255171798 122094369140314398 65657798645845378))))) (.seq (.seq (.seq (.w4 100422986233184431 43001073062314158 243405488261497722 62981153670891406) (.w4 150667004147074450 117730669366414734 214417431326297570 124204417739328782)) (.seq (.w4 78752960653755198 65655372048697606 59185513735496898 99714681669489726) (.w4 100420825952488206 76211813184375574 122378674446993838 76634330628033954))) (.seq (.seq (.w4 244251442267621250 50315191946120590 123218430801157422 213572954773327118) (.w4 77619127942319634 88877057624057242 3734248696645450 304767033220989818)) (.seq (.w4 29206621608282546 67872658743692554 68474352270122354 197246444022990822) (.seq (.w4 65656913885728982 304767033210111174 122374954863626674 50174978444823962) (.w4 68331763709451038 34440626 0 0))))))))
def a9 : List (Nat × Nat) := [(2387,77380218289114202413187080),(1230,40380168610828916706951948668691144720),(987,594249001958305085867195490315),(36,1739632371161282040577968282058717527250542603),(1071,2596462903820493456771401616957451),(559,140753796341792),(1047,2709868602903209274543124447472202973811302428),(310,1094507212347515025),(262,37938517552517820991822376502784197041034642864332497733805345464377749584080442816235040323280297988)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 50456032434783661 154181786356090262 123218430711896926 29205724035091730) (.w4 43701393483958670 41025945331410114 236791436433758150 93662969674927538)) (.seq (.w4 70587849970485858 122094476455773602 123220269047156102 125189790611344878) (.w4 24420816908520938 14256206870809178 261003923679025070 14848769455624406))) (.seq (.seq (.w4 13441458826183030 70375187087370 42996619140596942 94226593892472774) (.w4 125471063723674122 117592715020275150 29206819251752390 80715957322090986)) (.seq (.w4 243408215581465694 36950125688983182 86063454610195674 76635236867575174) (.w4 50175433671910810 122094369140316958 125471063682256258 124345361380085002)))) (.seq (.seq (.seq (.w4 154181786310217186 54927305190998846 57774871553318446 256498240861833666) (.w4 99151422481173938 20621102212513954 131104398548994542 121529692583430030)) (.seq (.w4 55241386291432854 183452864472615222 50315191882943878 117449263105514798) (.w4 125049053122989326 88313665155173226 77197327831996342 92396920707942818))) (.seq (.seq (.w4 154185372455733670 121671284707629918 331095277268045230 127021117425621767) (.w4 243407257974941138 91554235243628702 183452864722307202 80996754617863558)) (.seq (.w4 150667004147074450 92396985130487182 213571833698386118 121671319070641682) (.seq (.w4 89448239953061058 180781197262259682 58055796708546226 102811606522595486) (.w4 338687104422054594 53272856807540130 246509164816827978 213572851692146874)))))) (.seq (.seq (.seq (.seq (.w4 331087765440499218 205410257807514375 76635236987504486 244251442246133146) (.w4 50315191946120590 246506416109067566 334857498129404090 89440303972159018)) (.seq (.w4 148975259565886222 256498077677587238 121387855428787586 77336978625203550) (.w4 70587304372668650 183452864458852434 31321613907725710 117735372526125058))) (.seq (.seq (.w4 260442150427626762 6971004793592742 154181786310216142 123218490728320386) (.w4 338687134474897930 93207734519926970 166424809493570246 93526587285900830)) (.seq (.w4 93383951399586038 121810664978188918 76358108355562002 150667004147074450) (.w4 14566727438765454 277332521555919738 243408112592424210 147427164291276010)))) (.seq (.seq (.seq (.w4 126740625959092422 92395052424302878 78752960657821102 337139588023821506) (.w4 52010153506703206 97041335136358614 31321519385153474 249042933765570562)) (.seq (.w4 6971004793593546 120404634369459006 262828795001382298 123218430711896926) (.w4 213572722839062718 331087761145531922 162764565436203207 169379180129226098))) (.seq (.seq (.w4 76634356397837694 50175364927129022 50458102688324382 246505578717185430) (.w4 52286646318862522 331095277248123166 77277442248679 206110530622260298)) (.seq (.w4 338687559751244534 124204422033508886 27518884228175798 143625370815398714) (.seq (.w4 89440686118080742 265507540376555494 90848718104233566 244251442246125698) (.w4 56930648406429058 121812022226519458 78041340467551070 331095277338299042))))))) (.seq (.seq (.seq (.seq (.seq (.w4 20336612391297495 117588892408288406 43001321242201546 28365671362002946) (.w4 255513439241967158 243408417486609310 52567932476394854 304774248957939942)) (.seq (.w4 121951995129039018 82544991565581662 64813326614332818 122095369685371006) (.w4 213573736571276678 338687392243191314 100671790679918782 123218430712813030))) (.seq (.seq (.w4 102214933506360186 141936898869367990 13018890030359830 117589755780726914) (.w4 101684117692646003 231588856612981614 4996591026111106 249038780268871682)) (.seq (.w4 154181786310220550 28781681899242099 200063160879743602 80293097304294998) (.w4 86066572666406706 166424002185201854 255511622607641902 249039630727579458)))) (.seq (.seq (.seq (.w4 121810750863382454 127019304906722654 76634025644199458 50175244933859486) (.w4 121671284796889886 150668782084622866 42960791864938782 28365671516405762)) (.seq (.w4 22028417053428438 86064798914252206 50174836803700926 166425793093114654) (.w4 249039630727579458 121809887772346498 150667004164376822 304770898850421510))) (.seq (.seq (.w4 100803899578978590 166422752167265030 52145234523134130 262837595413745030) (.w4 246509164816828158 304770744146399418 249039630727584518 331089646610618294)) (.seq (.w4 231584969500295795 99854126492615410 151368286231268114 251853916709653866) (.seq (.w4 100418579554043350 152210074020416210 120404625929214726 77336978646960682) (.w4 121675012645652714 183452864459901054 213576661327875470 78745251250900498)))))) (.seq (.seq (.seq (.seq (.w4 150669817407015070 200061196944647362 94226593918685358 50737842425236054) (.w4 121812022199260254 86064734513470302 151408457082152346 235104824136239825)) (.seq (.w4 207379418684264678 231583539265345250 53279475266552614 150667004147074450) (.w4 213572898936393102 22034717822881298 152210357605011663 43701719662137902))) (.seq (.seq (.w4 93803917676053966 338687104427952918 121675012645651946 154183517030385790) (.w4 150667004033043854 331085613802129598 52285559752657171 262828795001375274)) (.seq (.w4 121387825462840850 120403259969702046 246509164816828650 78042650405966010) (.seq (.w4 147467807650287902 93520643001880341 147425394753342054 133350468944857062) (.w4 154181786251631454 140492897792364774 310115057775477258 19070387115334390))))) (.seq (.seq (.seq (.w4 148972330174453658 70584495539553082 121812022226519458 123218430711896926) (.w4 154181786310217162 52567184072484034 78040678971147814 81705522997037654)) (.seq (.w4 183452864459903182 246505428262261022 78752960653758650 151408457029329366) (.w4 93382297829314253 90143170918549778 126738706256040142 151399025544466718))) (.seq (.seq (.w4 93520063199649049 181200381718108598 205411185443146346 120404625750430430) (.w4 80293097244001770 126740625993567718 80715275415129626 76360423343851650)) (.seq (.w4 122097294010942866 150661072654241154 318847047376146718 76213234818419286) (.seq (.w4 22030036213500150 120403547944323230 338687104422054418 244251442267620842) (.w4 8663 0 0 0))))))))
def a10 : List (Nat × Nat) := [(1822,4929222287283594839221455922528272),(49,4928940008240398662037188162871324),(1017,1094471477145821329),(1729,37781625380350640242434059),(1047,73448110313353975624351760),(395,1520417428175433061287776684079900324392691813962951671824),(2165,12907210933979724220460459209508300961191193625909449302720540)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 150667004203438365 78746385091988878 78041306211983831 6975806516693698) (.w4 338687104422054466 244251442277452010 122094369140314398 92538658921713026)) (.seq (.w4 26257744368140487 102809480514703122 186690964856050502 147424140577671938) (.w4 94084606695769538 91553483648208266 68329865272952298 126742129163044274))) (.seq (.seq (.w4 104079163056917934 137855430081579390 195839958188363158 121389040844607882) (.w4 120403259969702042 246509164816828650 78042650405966010 195881503644520734)) (.seq (.w4 149955796206160745 249040644405919850 50738018695583166 126740625990292574) (.w4 104219067340491554 50175468070699206 150667004063193886 331088684533222798)))) (.seq (.seq (.seq (.w4 87468969757676991 124345155228994834 14818280369753570 201189919727748238) (.w4 99152290092352254 143345270273152186 94084782688372162 29210976812471446)) (.seq (.w4 137855546065753534 104219067284261246 126737782722727318 53270718058399874) (.w4 244251442274436682 122094369140314398 6970334710271362 152215541586892223))) (.seq (.seq (.w4 58055796682726522 50175468098357882 122097293927062302 150669817195466114) (.w4 26112942845821758 151792169481604934 31317125602019574 89439303204277034)) (.seq (.w4 131104570520305666 29208726189311886 117449263105509118 126740625993305550) (.seq (.w4 152069259282287510 154185372455733578 121671284707629918 20624833635001754) (.w4 22594012777879090 70383781216638 42010851131196630 167691841990890982)))))) (.seq (.seq (.seq (.seq (.w4 87475949099222486 122095369685370450 124346168953998726 154180300170663862) (.w4 199962890573260186 54405130401418077 99435680623825734 51863098285164006)) (.seq (.w4 199920482033013214 78040678976786826 104359216463813098 195840855838755530) (.w4 122515705315524806 76634356397837730 80293097240864154 122097225110718794))) (.seq (.seq (.w4 51300899767520642 154181786356090286 78746385118993246 26534717056853186) (.w4 334465666976648022 52288888302408358 157979568042741566 77337618638767702)) (.seq (.w4 50175364989651074 152209971034004254 338689840322385110 183452864485330334) (.w4 246505428262261022 137334708287377594 777146455760153 161358590567584798)))) (.seq (.seq (.seq (.w4 152211783484513030 98166139911868810 120404664466083194 80293097244002434) (.w4 123219384281793938 125330553870290414 104218487509555126 78745221139466598)) (.seq (.w4 183452864485331574 246505428262261022 331089539433826462 231584969489420095) (.w4 102105857424819054 90285360149498730 122656459946529490 126740625991600650))) (.seq (.seq (.w4 104077956158654630 338689840304294258 154183517030386010 150667004033043854) (.w4 23999887632082114 53411485390408174 159393316755277330 240875082559849922)) (.seq (.w4 161360175664792374 104077741441092046 84656195643706258 6971730573857398) (.seq (.w4 120404625806923702 53279475252661778 50175364949542474 84233089848515358) (.w4 122094476455773602 90428434260364678 7011794029579694 51869875554423177))))))) (.seq (.seq (.seq (.seq (.seq (.w4 76635236867049074 50175364949542474 50737567619947294 121812022199260254) (.w4 150669817195469662 46936907050886338 93942872918663698 277329351964167998)) (.seq (.w4 31177113998789070 303362282618948286 150663155742215566 91549948899689274) (.w4 78747329956095386 200948053017824474 71199855026621 91133199538522938))) (.seq (.seq (.w4 253683504058278654 121392214863578710 77336978646960658 246509164816828650) (.w4 96759391947787694 120410179170143106 338687559726990138 264096300076567062)) (.seq (.w4 121531418963808610 200941674996764042 95211996872643645 122373988484448938) (.w4 50174978442595746 150667004063193886 164283185306340750 182330946077919154)))) (.seq (.seq (.seq (.w4 56650586535954026 244251442259494542 121671284796887326 331089539433826462) (.w4 214001579802398995 93946227290079790 29063242734700118 240874983806799550)) (.seq (.w4 121952742509976914 122099029030407042 78752960686919966 6971103548213950) (.w4 245241620358603970 92535854535999490 212593809582496571 90427510641463510))) (.seq (.seq (.w4 264101247762369966 121952742504468834 303897256246316418 98029336532943622) (.w4 80014083315669818 90709015841415994 80293097244002434 123223193917785490)) (.seq (.w4 264101247762368670 37228787372331362 103662993530486786 121671284849838478) (.seq (.w4 132790418137877182 154180691210078762 200938161629235390 152355815234142465) (.w4 78044003327610930 32582156817992230 322219435219812638 121952742509970234)))))) (.seq (.seq (.seq (.seq (.w4 91553788505820590 86064137462811158 121672263933567406 150663155702244762) (.w4 126035296983941318 776132953572574 115898277320654850 331088474169475902)) (.seq (.w4 222472376210197723 30757487103118110 62982798467599578 246506416218506642) (.w4 123218430684892558 103660511050926702 120403324637612430 73959282227253434))) (.seq (.seq (.w4 78040678953846230 338688440222550754 154183517030385234 150667004033043854) (.w4 26535142403056834 162062351046214890 90850646580333918 92537718354415902)) (.seq (.w4 336432972583965183 166425166055408510 100136314325370690 121813095823901426) (.seq (.w4 126742129186769426 92538658921716574 78752960653757314 154180398977191262) (.w4 231307621028439234 336432968061097922 90424779042784126 222407476134349382))))) (.seq (.seq (.seq (.w4 244251442255169346 122094369140314398 55385451419766146 101967301830837846) (.w4 231304817360307006 240879687015400206 152212539466128722 77619351297008582)) (.seq (.w4 31177406062469550 121952738182365382 90848842694069598 80293097506670722) (.w4 56932027266434450 122094476455773602 123220269047156102 262510814137747646))) (.seq (.seq (.w4 76634356358385830 244251442277452010 183452864472616322 246505428262261022) (.w4 331089539433826462 322254503824363687 327013035441726773 33567138880622886)) (.seq (.w4 31736305772069922 240875013979964282 85500212558235970 129549749536885638) (.seq (.w4 121952742450335910 91552504395795862 244251442274437654 121671284796887326) (.w4 92115089277520394 7205971495070 0 0))))))))
def a11 : List (Nat × Nat) := [(1420,23021360546310478771759718134434206628763666726929),(1146,77077986906243945070075936),(975,73450434711195853914251292),(1711,73449143331003956518723641),(1092,1094478075692032153),(822,3579443850039977332497766556629636751439306763),(1580,1059749518972924636841429541021),(1643,174245675893442967938223436786411742953482),(1740,8966203090149121040541),(49,1094436286464524316),(1065,5152333750729250551367606008520832),(2289,21270183513556531550956441131125415968),(1677,1489754049437984547722826972097276514313627765595089141788)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 150669817235315253 236122533708106238 77900461180782933 338688508905198338) (.w4 154183517030386010 150667004033043854 46945239228589250 21049873282696058)) (.seq (.w4 95211777784610954 90856384625968754 96757235959927070 208679402204892510) (.w4 99009654209710905 71324495975962 91411865814893142 101970677792843218))) (.seq (.seq (.w4 86766802680744390 61013465768070022 100138676610598894 74101111779954854) (.w4 122656455689309566 76634334896131490 86907952480454122 70583563636901266)) (.seq (.w4 122094476455773602 123218430801153414 77616937514633406 150669817235311294) (.w4 101936332131076606 23157688474208138 103656065966084690 240875297381880894)))) (.seq (.seq (.seq (.w4 30753892152576506 309270632837484510 121529610848766138 120404668761050518) (.w4 80433538411472282 122097225110718774 51159642596380034 262828795001374202)) (.seq (.w4 150667004063190546 92115089277520394 39618489968951858 67908948876436674) (.w4 165015411813189286 103656065966082194 240875297381880894 30753892152576506))) (.seq (.seq (.w4 122515718200561630 67634699105668514 244251442273781998 51300899825454478) (.w4 50315191882941870 246506416109067566 78746385062891706 331085828285073978)) (.seq (.w4 277326822348198975 71397674656342 122093724835447674 150663202986855806) (.seq (.w4 19777377501383190 331086150416271942 71709450508997695 57077063958071874) (.w4 122374070180844606 56649177757978014 50175566818904298 122097293927062302)))))) (.seq (.seq (.seq (.seq (.w4 92116446456647042 123396190993451166 56930055964660389 121812022226519458) (.w4 150664706184649566 339011529130059162 306879117710533709 31745836304105486)) (.seq (.w4 129549740940395386 103797061129807266 123361633450002802 122096976097641010) (.w4 90709032947486078 154180691210078762 6969316803022254 236126918962776766))) (.seq (.seq (.w4 91131142529287121 242990177921338886 256220475710604358 91552504425421642) (.w4 155025154564105626 157277199234698118 50175468070701758 187677394351364894)) (.seq (.w4 156575100916667138 154183517030386010 150663220282985862 121671280385527182) (.w4 154504681787294622 21043160245406317 99015615692610778 34552391389485978)))) (.seq (.seq (.seq (.w4 37226055693173898 633342332437122 312648332529041422 31455797192229774) (.w4 101965021270442874 129554031345469506 85081539125513090 121952742523603110)) (.seq (.w4 76634334896131482 50738435139642778 78746385092121694 52148017728520390) (.w4 100138929981948658 83672171391422838 246506416218506642 102671740932525454))) (.seq (.seq (.w4 331089539230538294 256363602341040303 93945063179092566 57778994780114742) (.w4 81138247993068178 231304804602287918 44264588122065042 26533601518748454)) (.seq (.w4 100138929933847430 77623929731223926 122374967827303102 90708985703763354) (.seq (.w4 338687104421399082 53272856807540130 82967204034054018 244251442277452106) (.w4 122094369140314398 78746385062890882 236132425005206074 46373288049187129))))))) (.seq (.seq (.seq (.seq (.seq (.w4 85083910071327106 122515696726247998 117589755986514106 7109938369596870) (.w4 228351280111228854 94227938288894219 58064608861981382 74102816755092074)) (.seq (.w4 22313254900535526 9361690909149350 86907025019963854 150667004147074450) (.w4 92115089276079502 136447814722325958 125330523798575478 126740625993305582))) (.seq (.seq (.w4 42291935230759198 34135809693123906 27516938518594158 237776001638274586) (.w4 47393561919298102 95774702074530517 52148769498235179 93804613405181526)) (.seq (.w4 91976052619676438 10490670363119470 122656459956881574 56657174973189470) (.w4 84235100007368082 121812022226519458 213571949775625054 331085781165608466)))) (.seq (.seq (.seq (.w4 96055129014173995 67628110627670702 246506416218506642 67522523151405242) (.w4 76634356358389029 244251442277452010 121671284796887326 262585566976870558)) (.seq (.w4 262548763162249937 77199548406499198 89862331581139362 195979703481729806) (.w4 136445963661017962 122378502685786126 67634699105668506 50175566818248942))) (.seq (.seq (.w4 122094369140316958 78746385062890882 117590000490711610 213572963364048330) (.w4 92398866359982646 97462482677307767 50174540559223382 150667004063193886)) (.seq (.w4 340625888120999310 50174540559222386 150667004063193886 335695540543098254) (.seq (.w4 47361027514369734 244251442255168970 122094369140314398 52429088075517314) (.w4 335736504808179138 50174540559222914 150667004063193886 335774566867602830)))))) (.seq (.seq (.seq (.seq (.w4 93241594714072529 50174540559230278 150667004063193886 96028398261964174) (.w4 335733807639758534 70582601361457926 154183517030385202 150667004033043854)) (.seq (.w4 187817117354271938 67345630578415202 122797193153676934 95919803206010754) (.w4 340656870968724094 92958736845572778 244251442246395290 122094369140314398))) (.seq (.seq (.w4 160654103371943298 231591523618458294 31315059674251278 94511375993476446) (.w4 92960042691135098 53271912059308706 150667004147074450 124062855615024526)) (.seq (.w4 126740625992650186 19778262433730846 6967130610664022 23897393669540334) (.seq (.w4 40887103112546361 70383992249614 124062868415775622 126740625992650186) (.w4 261849223684526366 265362778640288362 93663674060318154 121671284742754518))))) (.seq (.seq (.seq (.w4 51159642596386202 90428434260368686 117589755744423342 126740625992519110) (.w4 335735010192331038 152210323127075406 236094135384867378 137119248225992902)) (.seq (.w4 89866635215701638 47361010422317934 50174978444823958 150667004063193886) (.w4 123218430684892558 236089866187121990 19778262143276482 6973504341869142))) (.seq (.seq (.w4 51863364467729735 335736504845928050 53279475252658854 246506416218506642) (.w4 236090849828999354 152208235773231686 331085154170372658 187681453273416359)) (.seq (.w4 20759421771776678 122518982345818674 183452864485330334 246505428262261022) (.seq (.w4 92116446456647866 331087761221812422 20478488124103031 187678549832567466) (.w4 53279475295522202 23893901875021202 0 0))))))))
def a12 : List (Nat × Nat) := [(526,133603213566078),(1677,1094414296231968796),(1865,628949711249807490583960461440),(1392,73448700613669576446820368),(336,1094470928329580689),(1432,181850265967718866606851982389660921279931618796208144),(1334,53340202389725976447762465662410653712),(1629,8965680605514552311836),(169,1718796576486180452860277636849848376080946543735918182431719944323083)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 183452864485327525 150667004033043854 126740625992387130 96441093274538270) (.w4 28253942019328058 23863102742927937 121668419913323734 84235254512946586)) (.seq (.w4 122094476455773602 6971103665655174 28263154911484470 91977173593164449) (.w4 138979156688571062 84232248063367766 121812022226519458 92116446512749406))) (.seq (.seq (.w4 126741313270513862 28263154911482142 91977173540473173 122656460000133946) (.w4 183452864485336474 150667004033043854 154181786310216250 84056194299267590)) (.seq (.w4 122517208513579274 50738435405450654 121812022199260254 335774566894607198) (.w4 195977577488655449 92544920927018278 28218594553963846 90426656127912454)))) (.seq (.seq (.seq (.w4 124060308671892910 154181786331191222 20480107326773623 195979939751332162) (.w4 83672180005210862 122097294010942866 213572924678671746 29203894413233682)) (.seq (.w4 28257648865249438 93804639259005321 28220248114267734 76635236867049630) (.w4 50175364949550490 50737601979685662 121812022199260254 92115445785369438))) (.seq (.seq (.w4 331085819703134790 78044059188626211 96337733576623710 29203890065181266) (.w4 76635236867048242 50175364949550490 50737601979685662 121812022199260254)) (.seq (.w4 28263154838215518 312939853519720157 57355635442911914 91553410601912490) (.seq (.w4 53270718058399874 121675012645652714 183452864459900466 150667004033043854) (.w4 126740625993697850 331089646579156434 90430817931269355 201184241780561687)))))) (.seq (.seq (.seq (.seq (.w4 96478299409815138 153194746811453314 83671368448411898 122097294010942866) (.w4 89304454060117378 97041335161652002 188380050962188670 150666480024094874)) (.seq (.w4 154181786417178010 83357527372405302 158832247934356018 77481736366391878) (.w4 338688508905065162 246509164816828746 92116399241498810 328411790417006022))) (.seq (.seq (.w4 236094135508864530 208754629605261510 58055796690849770 86767541418529362) (.w4 89863637326958466 20483650517804122 120404660170987878 82967204008888450)) (.seq (.w4 244251442277452106 90427549381237598 213572924678670526 126744130596440646) (.seq (.w4 6973710694813982 338690514613112238 153758743837511866 262547526264492426) (.w4 195977620486162602 121396110336266658 76635236868230550 50175468031510678))))) (.seq (.seq (.seq (.w4 121671284796889886 28220690442029578 229336442529719414 77620485078325814) (.w4 207944237122917610 51863364516484547 244251442246133146 122094369140314398)) (.seq (.w4 137855218501520770 83672180005210746 246506416218506642 57107949013110970) (.w4 237781967318745989 207941380674619886 154181786417173738 229338942089137582))) (.seq (.seq (.w4 148274037247874283 125048846965736022 329120365474386039 236511090869214582) (.w4 150663194397313658 92115089247380890 126740626014935414 123215883875848478)) (.seq (.w4 91837508864156866 83390537520055542 90150120393744870 187542730071277570) (.seq (.w4 29072335258059878 265366283249451570 122656455647889766 83671209544059434) (.w4 150667004147074450 78746385091988878 117449026779155002 124345361386114318))))))) (.seq (.seq (.seq (.seq (.seq (.w4 126741313270517218 98415004314439966 29072335370921082 92115445729659462) (.w4 19778322368632758 194857991432085991 209915493744970566 90425565042249114)) (.seq (.w4 125330553869503942 493871876479410 77903020923886182 76633922566294906) (.w4 244251442271292766 121671284796887326 85078996645512818 236090102675346178))) (.seq (.seq (.w4 338689363604340934 194893235780913342 181344692713098817 121812941197088162) (.w4 76352134034294914 246509164816828670 92115445758365070 154181786310217846)) (.seq (.w4 77620485078325814 97180818720228978 232432559994900402 318701711222936995) (.w4 181064003850802390 51867711016601042 141373772800132722 213576137366510030)))) (.seq (.seq (.seq (.w4 122656459877194294 76635430112791902 80292465880671642 55806127359591826) (.w4 154183517030386010 150667004033043854 213534168190094766 100559969918854534)) (.seq (.w4 126738706138598278 312511545556570398 31736318877967442 90290303613343086) (.w4 318424294793744966 127162559243555654 76212079549156890 181060395957820998))) (.seq (.seq (.w4 122374967827172734 120404668761181594 76634334896130578 76352151219545498) (.w4 50738435164801174 50315191903655006 123218430689615150 181341853702619334)) (.seq (.w4 53279535386266170 121675081545876882 122093488582758686 29212564805756098) (.seq (.w4 121530547383635554 246504479074356610 154180257187564074 6970266232885434) (.w4 213577120999711579 154181786137076570 327538319504378314 98449659317125702)))))) (.seq (.seq (.seq (.seq (.w4 78045936038906666 120828985893131954 120403732414925230 338687104454822442) (.w4 121813894708660350 87468561728473610 244251442246133202 154181631606201182)) (.seq (.w4 148797032375587002 134761644865685214 249459210414917086 338687104412488882) (.w4 50737756545550634 87471074283033694 50174540561057234 121671284796889886))) (.seq (.seq (.w4 186452091749601566 204431288639490789 100281978216324470 76074301422766994) (.w4 76635430112798162 121813894708667802 154185372455732714 121671284707629918)) (.seq (.w4 6969196585355786 330530088560469186 100278456391766506 150663194397319598) (.seq (.w4 6969196614192658 148831781633692675 305615139125661430 249459210534063838) (.w4 76635236921837830 50175433646613914 76492802866879262 122095369685370594))))) (.seq (.seq (.seq (.w4 262828795001376134 89302534353522194 331089646541408694 1619664603618083) (.w4 322362108724478738 264065712340405010 327154009191942202 121952746772303246)) (.seq (.w4 154180691034970974 171209424787118543 64249637912645822 150666939711559606) (.w4 87472109400296978 327679151482012434 45538093209295618 70375221304590))) (.seq (.seq (.w4 27657607287997310 141409786144296390 114352703284251817 115337874360044742) (.w4 114634423148416202 261422960996748462 230183371340581514 113754574294287122)) (.seq (.w4 113508269830376614 38495227191430706 113086027301460738 112100834816232582) (.seq (.w4 111537867682286702 110552675198241882 109848966280842302 109427153247210542) (.w4 108723032013343778 101157902 0 0))))))))
def a13 : List (Nat × Nat) := [(169,73446855736554044181176367),(2385,133603414892670),(200,330783540106022885039381891070868804829200),(155,1094471478219612305),(405,8965824764137498312720),(1053,38689795520627301022834699),(2169,41875610881510400000251519236135460911),(49,133595025113116),(1677,5111768913387321960940888727617565),(2262,40378789337646087705007445297340874768),(1324,1094507212347539601),(540,623995230160728857609176096800),(1280,4929219797803063895289984239280160),(1736,40379803500229833700237998980187299872),(456,425889156615326730895313051659),(1629,601693871563878892892879945757),(1651,40379803500229833700269535173567586336),(1004,436964432404810160369237050186044109201419),(771,120647165148150578278007579038435719185882743362718399430281245826375083681393294407643685004010323994)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 108160064879528969 107597097745583102 106471172068412398 105908196344138702) (.w4 117448816434023838 121811884721376634 112664068248243286 125048627919130058)) (.seq (.w4 128144930174208130 244251442271423034 122094369140314398 112987127099493762) (.w4 112942038554446557 60589389314722842 89018409331657210 90287009460067138))) (.seq (.seq (.w4 74108533342803274 76493279551623938 88180186228394506 121813894708659762) (.w4 65237944116380434 50176589258623106 121671284796889886 105485970993777210)) (.seq (.w4 105205672837717302 122937389484280746 52428509113552146 213573453014173126) (.w4 90849808983723538 216774115424538910 261421153825132162 6828656636657666)))) (.seq (.seq (.seq (.w4 150802866863801322 104781884237486506 124345391534247006 117449022593240522) (.w4 50175566859012630 150667004063193886 123218430684892558 92112898755201214)) (.seq (.w4 74381865063058527 101966116575053706 111397675639317450 122797197472631354) (.w4 51159642596379046 6968908822546954 50456032513564018 200484420024993174))) (.seq (.seq (.w4 338687104385615678 244251442244947294 122094369140314398 67874054608063874) (.w4 80717062097929910 95218739980736198 121953086244064866 91552504395926938)) (.seq (.w4 68330569665939990 6968908755436978 53835798053592434 126742129162257818) (.seq (.w4 200482178091910778 338687104385615678 244251442244947294 122094369140314398) (.w4 305163889541188994 29213016910529846 124066639393655306 327323797808286990)))))) (.seq (.seq (.seq (.seq (.w4 61011614763255817 245659749144266418 265370522331846342 111403551264805354) (.w4 52004492949263938 122372090302499302 126736876482530722 67625988858513538)) (.seq (.w4 90426355337725970 52427383817702830 57352929612990658 88182372347744454) (.w4 244251442246385862 122094369140314398 60451060248579458 305615139053832074))) (.seq (.seq (.w4 133918637404784274 81283512416148394 76635309882542994 50175433646613914) (.w4 76492802866879262 122095369685370594 51159642596380038 150667004037635374)) (.seq (.w4 102391227964000746 68893647555896514 59182181943412802 50175566855343514) (.w4 68331763709451038 126742129163044274 331089539347976478 90283990298298247)))) (.seq (.seq (.seq (.w4 237776001638269802 67768135056818866 322362341898914362 79449479804029678) (.w4 78885142540524914 338688440184801394 262828795001374202 150667004063190546)) (.seq (.w4 6968908822546954 328135970710463682 150663155725568634 6970266061049362) (.w4 171209531995752659 121388778938901606 58627499810164062 244251442271291542))) (.seq (.seq (.w4 121671284707629918 6969196585355786 58657053526792118 41589313057658897) (.w4 35254949138996486 231872066635111694 93103576133077410 122656459957143170)) (.seq (.w4 244251442277452310 183452864485330306 150667004033043854 27657727591254538) (.seq (.w4 117589755741931730 328133248819727814 6971210928297910 204387807699996078) (.w4 122514365347464794 338687104422055326 154183517030386010 150667004033043854))))))) (.seq (.seq (.seq (.seq (.seq (.w4 335872873492358338 85078674375772790 150805443669468486 141372596212140630) (.w4 338689363688498286 90428541523003926 92112898802781614 310363136194054354)) (.seq (.w4 29208919694710834 260161306799966790 121671267501149794 90850646580333962) (.w4 6967349749420318 101092315222835798 73960606235037322 22174214007495150))) (.seq (.seq (.w4 220583361053730 31462140872163330 120404642990326650 123217825065798162) (.w4 21040467135760954 249462925695846862 183452864485330334 122519506361979166)) (.seq (.w4 331088667380354434 340524740546299167 198792636541373266 86767567159370382) (.w4 21047867513447526 79447156192250478 120404664466082362 121675012645652902)))) (.seq (.seq (.seq (.w4 122095369685371226 51159642596380038 246506416109067566 78746385062891706) (.w4 58662452253491398 28788614035606353 30616539161364998 82544991565581706)) (.seq (.w4 64813326614332818 103653909760248330 52569126318573966 76501160994475366) (.w4 121812022226519458 150664186496752478 251997951829189826 312648336824406430))) (.seq (.seq (.w4 239641718251920026 201053893816159841 121530547167632026 123218439275089282) (.w4 86064137379185426 150663155702244762 67907485307938255 101966103517401670)) (.seq (.w4 23295110286215934 201189159572277754 122376093024330346 60872638172564890) (.seq (.w4 122097225110718338 51159642596380034 246506416109067566 27658676789907642) (.w4 310019606412460230 309984585424904821 121530547199607614 150662249504378242)))))) (.seq (.seq (.seq (.seq (.w4 92535111220268462 118719030637208770 115903448431663114 30898937502048950) (.w4 167691829105984150 88315155551290970 86064137689834090 303362523066337862)) (.seq (.w4 120404634316246718 90856384657426962 154183517030385234 150667004033043854) (.w4 88174439603571210 331086730280632518 93386914965785823 327707449977279986))) (.seq (.seq (.w4 45528833266229918 31454830795103502 50737842469143418 123223193803756638) (.w4 213572933253663178 154180398885834258 124066639374385938 58622088327138762)) (.seq (.w4 117589897545321858 197711090785651978 93661676842976109 200800971839048310) (.seq (.w4 23295157668350737 50737842413315238 246505428262261854 213572898907295930) (.w4 154180398885834258 216569914123813650 64390504093256465 64812368635560754))))) (.seq (.seq (.seq (.w4 122094476455773602 89302534353522054 248756651422885058 64397474970012454) (.w4 214979243137241310 197671929392602410 183452864467239698 76068825286512006)) (.seq (.w4 213572954773458414 115902246087757330 122094369024050818 78752960653755862) (.w4 216569914260916486 216527505796434837 327849725108097694 338687460891755990))) (.seq (.seq (.w4 154183517030385234 123218430801153414 161363628631066814 150663194338200798) (.w4 233384042448358798 50175468044625058 150667004063193886 31564005755653518)) (.seq (.w4 23293375054020618 90426819183056358 90293171592334766 43282999083207390) (.seq (.w4 80720747226401202 89445973149944554 262693082885065426 76635236867578630) (.w4 222791918 0 0 0))))))))
def a14 : List (Nat × Nat) := [(2325,11693429366127124173386033909697957905771752718347),(540,76171292744229595868831776),(564,76171292401927984494682144),(2329,5111768931522980250705837377659008),(1772,4929058860458287865858021218582545),(327,53340202389720233607212786420019306513),(416,76171292744229593721348128),(1702,29324142098268806905769663071528220354076194611225),(2419,4929222273682404456675994522624032),(2202,330783540714559546938112146308952546869265),(823,76171292744229590969884704),(1404,53340385099801574611894297796379418656),(1426,53174150470672211061138986677137834000),(457,40380128036115862229955509417570459692),(1538,41875611089512133923418098871510245408),(1420,623995230160728857059957153824),(843,23021360543585727006550032746143885446648726380552),(1699,2477256263010558379504405267373044278791202280101183809879631603451434089584030510882998390937786175667109894)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 244251442273393293 183452864467242370 150667004033043854 125049053116698094) (.w4 6967349752698806 81278302874831246 327257145477239070 88175796785194162)) (.seq (.w4 154181786310213830 329966340837385395 89298149072905394 125048842670770290) (.w4 265365239548680118 121669347645002218 340342055207637178 51159642596378686))) (.seq (.seq (.w4 246506416109067566 164559575236808890 330243606719432326 99151826236670770) (.w4 122374306377959842 90426488473587106 161363628633558446 199922212910730462)) (.seq (.w4 53550827002203438 246506416218506642 69492847988379834 216528308955454557) (.w4 20620161686117290 121956462050478574 82544991565581662 64813326614332818)))) (.seq (.seq (.seq (.w4 122095369685371006 213573736571276678 338687147404496094 27659621709055446) (.w4 30583237283741894 200059089406855662 197672410289999206 92819000018541482)) (.seq (.w4 121949877865613938 82544991565581662 64813326614332818 122095369685371006) (.w4 90428434260364678 76068825130274222 52575787812193922 331088564347015454))) (.seq (.seq (.w4 89445213064568107 89726254360496906 80433813316898186 121675012645652778) (.w4 120684876691474226 50738198915783594 246505428262261854 150669817266768042)) (.seq (.w4 248756578460869826 238479796520685498 42996631984996366 120685520880211430) (.seq (.w4 86063454570087098 262689401887853214 265364157147846194 125049083270992362) (.w4 76070401417874926 64813481321106818 122094476455773602 78747222726872454)))))) (.seq (.seq (.seq (.seq (.w4 100524073869705414 213571563394895806 126737782705163154 244251442246125698) (.w4 187681538956529010 121671297530662302 78745014933068714 76501160994474550)) (.seq (.w4 122094476455773602 76072291325119878 164981310960505018 181064600647833390) (.w4 76635236868099478 82967204008895898 150667004147074450 154179522776862094))) (.seq (.seq (.w4 21041133123048751 90708985677024082 6969196585357498 30901853938164467) (.w4 493459530121350 261567638024690958 213579152602107826 124204628193644010)) (.seq (.w4 117730493268954566 90850646580339442 123218430715170322 101235045274157842) (.seq (.w4 140108952172695178 238479882367339370 261141469846766898 214420124298575874) (.w4 124348088705811250 117449022593240522 314768650596322134 90849757682930990))))) (.seq (.seq (.seq (.w4 50315191882942422 121107394134089006 88174731793860806 265362271682102834) (.w4 249178371215002166 78322746696730070 122658448755984498 121813894708660570)) (.seq (.w4 50175566825196954 150667004063193886 78746385091988878 331085154011382546) (.w4 95357626356768063 150663194397319598 93494483414618398 213579152381910278))) (.seq (.seq (.w4 6970266061049362 21041661139393799 314767370695936658 165020230655739810) (.w4 74241711803929106 27662954674980342 265508876102731394 122373941391721942)) (.seq (.w4 126737782722727322 80433100288362626 244251442277452086 56930648406429058) (.seq (.w4 154183517030386010 90431359016963470 91268473881431470 78325010145021282) (.w4 78744946238228686 93908879341069722 249496980356537266 213579152435907157))))))) (.seq (.seq (.seq (.seq (.seq (.w4 123220376309799858 329965558293823686 98168227200568802 121671284849838706) (.w4 329998931075862714 6976575530010833 63691179513316994 52429518382630666)) (.seq (.w4 53279475252660662 76494538147825042 121812022226519458 53833650564302742) (.w4 126742129162257818 331089539347976478 171209424787116411 121108287515862126))) (.seq (.seq (.w4 76071032743071930 157451854266828990 94230266198435145 94085890828339818) (.w4 90850646607989358 6970266061049362 249461723056743755 126734952453706754)) (.seq (.w4 90427549495002514 120964083924405678 63967127689825650 50738198942650926) (.w4 246505428262261854 120546363984382130 85086061962922098 78752960713921282)))) (.seq (.seq (.seq (.w4 331089745582426170 157417305331503483 30614718210806139 236087980904751962) (.w4 208789099907975098 308575041460701678 191759155113037802 122376050127341010)) (.seq (.w4 126736880777498010 82967204008888450 121675012645652902 154183517030385790) (.w4 90431359016963470 121108287375740334 79026519998533818 58627499812128882))) (.seq (.seq (.w4 330524857293055170 340489256648379742 330529290795950698 86063785268546910) (.w4 338689840478095550 154183517030386010 150663194513182086 237891627805379982)) (.seq (.w4 103801020953199422 249183821375284402 79026910922478770 120544048999499394) (.seq (.w4 83678772778174578 76494538147825042 154183517030386010 150667004033043854) (.w4 76113900745197758 103796777744799669 154181786251627870 336442507417651379)))))) (.seq (.seq (.seq (.seq (.w4 70375409912706 120405239906763646 6967349749418514 265361421278054798) (.w4 50738435405451894 246505428292146270 331088667380354434 259312380875935671)) (.seq (.w4 8380853620375998 37226494030717410 70375199146506 29064982171550590) (.w4 6685505605378527 265504134459230642 57211427707233646 92819103109155062))) (.seq (.seq (.w4 158828395351706202 212590399471294034 5139759518523870 124204628276090830) (.w4 94227332713614790 265361421336513134 122515696767404430 55812750083820962)) (.seq (.w4 183452864485328466 51300899825585550 154181786356090286 123218430711896926) (.seq (.w4 27659561551071422 192990600878948550 213573452896076338 150663155716393586) (.w4 123220376309795350 6971150753664950 329824820679641202 103653909734139039))))) (.seq (.seq (.seq (.w4 101974663411336694 198794693830710018 211608312195515238 90434172247412062) (.w4 19633723659980206 126734321006617758 249603494556700958 29063174109730314)) (.seq (.w4 249634079895651090 131528539660816821 249607455426026926 211666756109210) (.w4 31315051369922562 329827561908541310 27659235231203886 90709024357943474))) (.seq (.seq (.w4 90856384657428666 88175796842073618 331087262927487174 92113289862351027) (.w4 198519768806892207 166283969177652098 327013087156047550 634454747716602)) (.seq (.w4 31877043260162062 121668514342699910 90856384657426962 154183517030386010) (.seq (.w4 123223193803754894 87470670584416446 120404088852121778 336478254202556602) (.w4 201084834920598161 0 0 0))))))))
def a15 : List (Nat × Nat) := [(1355,338961617621939824298941030567670860357772),(2236,40380168595976053496722181083460010010),(2344,601711400471691406816521494557),(540,1135040708504723488),(2167,16120663969162012227502745147501968872971921375104649253707782),(2343,4944056200367628853265),(556,1135040706424348704),(2219,97021019953568942112907311),(2390,97025595277501437116399648),(1428,164566526602317243830268427625609031016873402395662326794249797664)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 86062561306938241 99018080983649054 207379418561708574 90848842922922402) (.w4 50174540559222914 122097293927062302 152209996805246338 103794741696071794)) (.seq (.w4 336468363026697566 103654798726597265 101967301837399466 28922110214742682) (.w4 336435721161999146 120404088972182290 126744444243085842 6968908822548766))) (.seq (.seq (.w4 95606207229268198 126740625965652678 237779166216163614 31736305772076322) (.w4 126740625961452410 84241722778915446 122094476455773602 331089539347975558)) (.seq (.w4 102396729859938055 122095369685370450 77902797796740486 132831108689503642) (.w4 98167514254609153 311664948350485158 68331797978350262 126742129163044274)))) (.seq (.seq (.seq (.w4 166281898717020970 77903373211732534 122522319479182082 122095369685371226) (.w4 122657319093734790 311708456389118470 166284527232289677 84241722646532866)) (.seq (.w4 122094476455773602 331089539347975558 52004140764663487 98448942174635614) (.w4 30611247703853918 127725599440446106 171209531927892690 29063161103188486))) (.seq (.seq (.w4 120404664466082310 50183250508844562 50738435203341086 121812022199260254) (.w4 123218430711896926 76073257469675710 331095208548174262 241726757380588343)) (.seq (.w4 158829000880358038 493549763364018 104357451279833522 92539973176724370) (.seq (.w4 183452864485336474 246505428262261022 6968908822548666 117589755741933798) (.w4 125330553869503942 18270793051612506 52009625393105705 66784325721327054)))))) (.seq (.seq (.seq (.seq (.w4 95634157817628282 92254173111454114 83670062787790978 154185372455733670) (.w4 78746385062894430 78323081662763238 18233602929796442 143802254751501698)) (.seq (.w4 66079255300088533 329117685579056582 165017885714350642 143766529153370258) (.w4 120404660170983930 53279475252660758 244251442273781998 152209996805249886))) (.seq (.seq (.w4 213571528809973874 28926259111732570 150663194300587382 493548784553358) (.w4 90424439932650346 118994373327882071 6833488519830230 43846696419926970)) (.seq (.w4 33707764523533474 70375187350026 30752096865158030 117589755753204234) (.w4 330206271694507494 337139571880035074 100558522495473246 89439260130609930)))) (.seq (.seq (.seq (.w4 104218736596812650 18233603036743510 50174540559222914 122094369140316958) (.w4 78746385062890882 78322733841318086 154181786424645558 22453046437184310)) (.seq (.w4 92262732998319394 125330553863343370 32017802263986462 31314093550273774) (.w4 202032223030152654 211361898635934 88174795999871870 204987064860508946))) (.seq (.seq (.w4 338687104430312198 154185372455732714 121671284707629918 314765541044685467) (.w4 89579546718570894 215682930365632130 120264957891646846 7815326583950578)) (.seq (.w4 6831933915992970 311804384381436906 261702749026452642 211516419015714) (.seq (.w4 30892834353512450 338687104421398358 246509164816827882 90427549381234874) (.w4 152210284526636462 124063684503341170 336439483642088906 27655799221194258))))))) (.seq (.seq (.seq (.seq (.seq (.w4 143306891343364614 78040532926795486 50174540559222914 150667004063193886) (.w4 41766519104933262 98169442698597913 265366905882739874 85078167654043394)) (.seq (.w4 122515718200953230 80434247311887710 121675012645652790 122095369685371150) (.w4 123220269047156102 76073257545304254 126744375582197938 18226348730028318))) (.seq (.seq (.w4 331085884184920262 19777931593949855 337991400297169682 66783002776240554) (.w4 265505642102852078 98307517224257118 104080447389761682 50174540559222914)) (.seq (.w4 56930017107581726 122095369685371226 88176634446679430 141380322625915318) (.w4 126740625903780358 6968827245176154 331089646577192366 57354896881256299)))) (.seq (.seq (.seq (.w4 89443718361581006 214413720559751586 56930017309691266 121812022226519458) (.w4 88175796838800222 117447824252670182 124345361386114318 154181786424645558)) (.seq (.w4 6967061897610038 100249586804787050 60871693183165406 121671284794787218) (.w4 262828820771964570 150667004063190546 165341468448329958 338547088451376833))) (.seq (.seq (.w4 51444596580882182 128144393082178306 24427263730717302 141372845037781674) (.w4 18226348731867806 78330679587963702 126736880736211174 80433100555618434)) (.seq (.w4 84235100007368082 122094476455773602 123220269047156102 313459893751316678) (.seq (.w4 41731660255297714 88741481545304834 2744791209415150 329115825726881794) (.w4 13478339782577610 23292464565127793 123218443485119158 89302061984713282)))))) (.seq (.seq (.seq (.seq (.w4 50738353565535626 313500278060160094 154181786310214458 78744946243476854) (.w4 122094369024058778 312895560818426054 52285727272275678 30754141328050346)) (.seq (.w4 51723365692416718 244251442271290858 85500715025892914 265361421403622894) (.w4 126734321172024706 121951617165889282 338687168832145798 154183517030385934))) (.seq (.seq (.w4 150667004033043854 260578596118439106 78325079009984690 19211249216195362) (.w4 329822429305438770 50175468070308330 183452864482843422 77476200170065286)) (.seq (.w4 76071196126022022 150663194599033022 117589755780730254 126740625992519110) (.seq (.w4 139938314435236126 89158004401571126 226663946394995562 203579687046548310) (.w4 244251442246125698 183452864464619314 123218430801153414 265361425805150598))))) (.seq (.seq (.seq (.w4 338687168832145766 117449160056966530 213569351296552430 152212298841787922) (.w4 100241082769548446 195135553457553978 51723365692408558 246509164816827882)) (.seq (.w4 85783212265509050 89449009761945714 329822949111432658 226663946412137083) (.w4 76634571223669110 244251442246133146 50737756545551746 246505428262261854))) (.seq (.seq (.w4 152212298841788602 229758293239375042 33708056781456522 31315059674251278) (.w4 124345361386114314 229761077473873871 33707764523538778 94898473966963978)) (.seq (.w4 85501784515613102 159282055795771506 228353586434481173 228635087137348078) (.seq (.w4 142360829459635474 340659353373444610 20765778256924930 53271911965983302) (.w4 246509164816828746 117589755743243694 222137798 0))))))))
def a16 : List (Nat × Nat) := [(469,316946804904978866474353811488),(296,1094505562677436561),(1004,2810068140358201575892028326115858437864923147),(540,138554773086240),(2227,2576046777649619112506041263431691),(2343,1094414845987905568),(187,40380128021258465031406838419516817439),(1011,6511282395002455388879215980429343),(1448,1272679131897854953698521235487),(1694,2119557352469783480308717602398339221320817029295929332311703465526713660908068952309868464914443)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 329822949083519609 265361425581935086 338687168832145766 6266544256257410) (.w4 154181786310213830 201895303951719035 41589240009786042 98586612929986722)) (.seq (.w4 20477938253237030 92394373820909034 125189584446622078 84661697433767402) (.w4 329822949016668350 76638840349986530 154185372455733370 77479700452547422))) (.seq (.seq (.w4 150662249461654938 68470594181830251 203727352111237974 99155773305331058) (.w4 134058618882425402 121528421292248606 76634330630262170 244251442267620842)) (.seq (.w4 51300899825454478 50315191882941870 6969196700179758 76071230378936474) (.w4 126740626192271550 88322839340585246 201187092758111426 80857949899130882)))) (.seq (.seq (.seq (.w4 94224373504215646 29213038477118066 244251442274437654 77476200055249758) (.w4 84661697486195078 121677894595315826 117449263109574842 154181786310217186)) (.seq (.w4 212066345067627 72135588522953314 152915543940467202 20480180123273466) (.w4 244251442274435670 85500388561853278 78744946243476854 122094369024058778))) (.seq (.seq (.w4 126740625992518926 31460967249056030 249880276105101318 139685094750226434) (.w4 20339627306848506 83669079012477838 6974028536284562 265363143566493850)) (.seq (.w4 338687168832145766 117589897545321858 154181786310217162 57354896881254999) (.seq (.w4 55812750084999338 154183517030385234 150667004033043854 28368680989598914) (.w4 97885811600591574 153198968875061318 97463680731252166 20343690289676878)))))) (.seq (.seq (.seq (.seq (.w4 89448683290691026 83670062531020930 246506416218506642 6969196585355786) (.w4 84661697478724162 121677894595315826 329822949081551034 265225592954856555)) (.seq (.w4 200486700544363138 121529542131910086 62990361949179230 122097225110717930) (.w4 50315191882943874 246506416109067566 331085123896938682 24559424171835563))) (.seq (.seq (.w4 27373490905743586 5946402704525834 98305378372618046 338687087236550062) (.w4 327992300871944382 4724771257517522 228346783191990514 154181786310214602)) (.seq (.w4 198794744218878150 139684764037751950 167698267348078302 57355635680285126) (.w4 120404625703635114 77336875544545410 244251442274437354 183452864459900466)))) (.seq (.seq (.seq (.w4 6969196700175750 84661697486456986 121677894595315826 213572967656263866) (.w4 154179518450044434 493550031540454 331088701905246822 29213025676067011)) (.seq (.w4 6970265923815886 84661697486457410 121677894595315826 213572924706590906) (.w4 6870962122198546 166709673256223469 90708985637963582 244251442267621506))) (.seq (.seq (.w4 77479700452547422 52435050391472242 6835833582850334 119134286265488963) (.w4 152779848685525434 27373491093442978 29203220146490146 123218443541744146)) (.seq (.w4 85782318805092810 78744946243476854 122094369024058778 124204619596762378) (.seq (.w4 329823009215420342 102075982690722922 167689553061680658 57355635680283426) (.w4 6831886457571498 53272813800064466 244251442271291542 183452864459902338))))))) (.seq (.seq (.seq (.seq (.seq (.w4 123223193803754894 85784096987218118 213579474491345010 329822949111434770) (.w4 7916693407999082 4714965922548990 3729558788964354 329965275766392278)) (.seq (.w4 6970266005080974 84661697486195078 121677894595315826 125471063722627258) (.w4 126740625993305354 327998782009708830 241717943301275842 158823666528093350))) (.seq (.seq (.w4 329264805170577422 328418185639958886 90424671640954014 85782318805093806) (.w4 76071196126022014 150663194599033022 124204422028135822 213572963364179426)) (.seq (.w4 6835777750109714 261707671138509983 492583499137754 328418185599060574) (.w4 244251442274437654 92394373820914526 84661697486456986 121677894595315826)))) (.seq (.seq (.seq (.w4 124204619600957626 154181786310217166 249854249589089386 152911399305412614) (.w4 328413800356189870 246509164816828746 265363152148693190 338687168832145766)) (.seq (.w4 125471196893220226 213572954773327118 6835777750109714 88322770786624631) (.w4 327988925223871646 154181786226857910 84661697486454982 121677894595315826))) (.seq (.seq (.w4 310652831781032122 31324315558936578 157281820697502386 154180257187562250) (.w4 132504558002178570 90708105207293034 76071196126020414 150663194599033022)) (.seq (.w4 216081112731022 101126025068354534 90144562608153818 80858353672194918) (.seq (.w4 90846940173372190 154185372455733578 77476200022612830 122093484226321782) (.w4 90708105207287478 150663155934366594 78752960644450686 6688645082940223)))))) (.seq (.seq (.seq (.seq (.w4 90711859122872870 90856384657428666 31877060521955614 249746370941527234) (.w4 251997020693928958 36100593847567258 633329449763538 212727580539813894)) (.seq (.w4 31315051113939842 101124530577805974 90144562608145190 80858353672194918) (.w4 83670062556973854 246506416218506642 77476200022609326 122093484226321782))) (.seq (.seq (.w4 90708105207287478 338687087236549506 327989607909099710 124875477413072222) (.w4 640862838004730 31883932536078338 29207734055011194 92398204836055526)) (.seq (.w4 90715647169071218 6967341118066874 225858494046867830 24420035196422909) (.w4 198792636552251898 133071940315978002 51300899826503066 154181786356090286)))) (.seq (.seq (.seq (.w4 103656920501787486 120401812584991102 76071432225489478 78745393156655658) (.w4 157282202749698826 121531419262785110 331088667353353610 150520743195482387)) (.seq (.w4 101967997569672490 91129183764940262 20346787091127674 225816167005488734) (.w4 98026042386219786 327992760420336446 85782082655034742 88174357970487450))) (.seq (.seq (.w4 121389844023673030 90848842694069598 77336875811801218 121675012645652714) (.w4 183452864459900466 246505428262261022 123260959421960378 341645452196645713)) (.seq (.w4 65513668141320850 303364232570931902 186409064801706706 120404664466081846) (.seq (.w4 84233124179544594 246505428319405474 264097657225021962 121952742504468854) (.w4 88315589407739266 154179514389039274 292136130 0))))))))
def a17 : List (Nat × Nat) := [(144,73448737511660780516392990),(56,239478372992034839720656672023512088660108243223273476),(875,16307986464),(2228,40378850187356219458400745961833332781)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 312658309888672629 33567138772618578 15129282146146610 339670883805364650) (.w4 90706180997579634 90426608985115178 154179514155862590 93951844953562154)) (.seq (.w4 95181469392899422 148972270044250454 253682434532910506 70583718320344722) (.w4 121813001479062946 120403788293413726 150664281156291046 122093484261051774))) (.seq (.seq (.w4 91128573047973058 43847886123765030 15130416327885782 70388072251818) (.w4 31315063998981558 90709956269906838 154180691210078762 240872509830924862)) (.seq (.w4 120404681542142654 121531419103796562 331088667353353610 99019249322460043) (.w4 21890119297862126 240873184179066034 11048238670875282 90848817131884130)))) (.seq (.seq (.seq (.w4 50174540559222914 88461034210138910 264097571330788782 121952742504468854) (.w4 313671492636708226 341924899976581349 145427445683522122 85078249249508722)) (.seq (.w4 76634356358255222 80292783708251546 84235100007368082 122094476455773602) (.w4 90428434260364678 103979923547818450 96761436333477473 121952742412455282))) (.seq (.seq (.w4 80301073016884574 246506416218506642 123219384168026298 77617062072979471) (.w4 121531655254642274 76634356397837706 244251442271298970 122094369140314398)) (.seq (.w4 158438987842260354 95218486512520801 121531234421246094 338687104454823306) (.seq (.w4 246506416218506642 93946033834364302 227612117335608670 333768220149220582) (.w4 304485558235628850 103942733338313830 91552504423318046 93952708171598358)))))) (.seq (.seq (.seq (.seq (.w4 85501191750355430 144610395940130142 154182516369466778 178250399609097602) (.w4 89861056119769746 76635236868099478 82967204008895898 150667004147074450)) (.seq (.w4 123218370555350414 250970296978179538 89159958418493710 313743734965732430) (.w4 78044059116047730 9782133852801874 103936896455872782 85500380247952262))) (.seq (.seq (.w4 264097060276865422 121952742510633682 76635430112791058 244251442271298970) (.w4 183452864459902338 246505428262261022 93952708214983122 313678781222817118)) (.seq (.w4 78040533184881365 28502332996127570 76635430036636474 183452864459908506) (.w4 340659735619636614 120403788293409234 246509164816827882 150664186534366606)))) (.seq (.seq (.seq (.w4 11333320390976706 121952742452830934 50183250508844562 122097293927062302) (.w4 120403788293410178 250733092353970362 50458064033222030 154181786356090262)) (.seq (.w4 331089539166837598 493605863465391 91552504311128750 340659735889644054) (.w4 204993409706297810 50174540315168354 122097293927062302 93952609364413826))) (.seq (.seq (.w4 164980546288291166 89864049722984594 122515718116284254 50175446797323614) (.w4 150667004063193886 341924487589072270 77480653052412450 208794043362904966)) (.seq (.w4 204987173581556282 156578515436113506 100145118981591270 76635284111827666) (.seq (.w4 83670891450672538 246506416218506642 123218370555350414 313673275046562414) (.w4 26954396686813981 129550488065344262 96759391967053378 93951844895752422))))))) (.seq (.seq (.seq (.seq (.seq (.w4 338688440185851286 244251442274436682 122094369140314398 93981218175520130) (.w4 156157892258235653 101967121395942634 52570569659587958 155027121716270294)) (.seq (.w4 102674919117358234 52148425705327418 122515718215767070 83670165636189598) (.w4 183452864485328466 3599240660323718 77619106398800530 80294918329273218))) (.seq (.seq (.w4 122097294010942866 88458216653262210 96757377670385366 338688526058455386) (.w4 103698448596667742 55382458722092621 157278204374618342 78043015461020754)) (.seq (.w4 11611214395280062 121952746772302446 56931086756547934 122094476455773602) (.w4 88458109423390086 56755260452048302 78040541514893366 50737602181794254)))) (.seq (.seq (.seq (.w4 121812022199260254 56832864974347102 218242363101745 262126413222838374) (.w4 98448851705070746 90144549643684258 125189786284919206 74101111647571434)) (.seq (.w4 80011618011122250 244251442271291614 77620437940902750 150664186492422698) (.w4 123218370494932378 261710699134354587 70375221298234 262133040357246154))) (.seq (.seq (.w4 124204619571858830 26955053805014478 213569183791120486 310295682706115182) (.w4 51867289985293697 50737567559386602 80011953040462942 77620429384387114)) (.seq (.w4 338688440142989462 154185372455733482 121671284707629918 91833755131290818) (.seq (.w4 233415742286668890 83672180005210862 122097294010942866 93948791205596546) (.w4 338687134545153554 153758683732086970 243552397652992626 3588851267994382)))))) (.seq (.seq (.seq (.seq (.w4 77197512682572374 79870966477687370 76634356397837690 244251442271291542) (.w4 117589884633815902 126736975353548234 150669817195467038 88455244541397050)) (.seq (.w4 38783169248202158 93948791205595878 153723514318163474 77056202671097830) (.w4 202319607857744270 91551203133295330 50175365192943746 122094369140316958))) (.seq (.seq (.w4 124204422001134978 213569183679711670 94650666173663854 97461533287055710) (.w4 233837525314341603 71145779014732526 122371355658095234 244251442274438558)) (.seq (.w4 121671284796887326 150669817195466158 91841202410851026 21888598688336366) (.seq (.w4 127018574772114610 50175244709201050 121671284796889886 126736975353548230) (.w4 150669817195467038 123218370494924858 14708392559936667 24001924395107186))))) (.seq (.seq (.seq (.w4 327428942879329086 71147836332378674 265784411253313050 306037806715963578) (.w4 51863364502884330 120404660170985666 56648464756312194 50175446556805242)) (.seq (.w4 50737567619947294 246505428262261854 213572924709734922 88176741709318766) (.w4 74102885696997534 331088701682157134 91833399567750171 94090971992361594))) (.seq (.seq (.w4 244251442274440218 124063809098160990 154181786198808502 92539496671545502) (.w4 123215969566132282 227503247585350683 117454739115153806 92538689017810190)) (.seq (.w4 227503247585347771 117589755885459678 224021721146265030 149111878080994197) (.seq (.w4 13018735245591710 338687559743638034 27517045973650698 93241212528919003) (.w4 14853639923239542 31736310067037454 46377784888066942 145987970))))))))
def a18 : List (Nat × Nat) := [(1091,2810068140358201570939965937519440829545381933),(667,16308043841),(403,8965959889171166519453),(2204,4928942484120809238155671516823569),(2174,73450434684175355728863377),(505,1094477525936218265),(294,73449143412096793062154270),(1286,4929219801429952030061724749373471),(558,172884213855170648864206722830769513144351),(1591,21104030011616604153316773748671889439),(118,5753923044262546290025313612475408810120568860),(1113,1250894889115818075511914892787627709729108117919255597703973378686809092678957911722886710027123729538559256116781637648)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 33707914847392101 223984183031955458 214415734702409914 94367318517941006) (.w4 92117326916420826 338687104421401626 244251442274437418 121671284707629918)) (.seq (.w4 124063684539779594 126736975353548234 74101111642198302 41447488831422794) (.w4 129941412787982566 82552872830568846 150667004147074450 154180398950190478))) (.seq (.seq (.w4 43137433940168303 129973946220877114 152069710261590238 93241418653960166) (.w4 30470291165348462 90856384740788718 154185372455733578 121671284707629918)) (.seq (.w4 74101154626473446 41447488831422794 328522008857350374 98589649414852874) (.w4 71145628692974062 52430403116929002 93382216324810178 11611188543296538)))) (.seq (.seq (.seq (.w4 90848310119826586 50174540559222914 150667004063193886 123218370555350414) (.w4 72516256958450286 53412627877005626 306041779642764826 12737122883014970)) (.seq (.w4 89441356278333454 21888817726557034 150942539005367474 126736902252333674) (.w4 56648464756312194 244251442267621394 183452864458853762 246505428262261022))) (.seq (.seq (.w4 125471231195023882 338687134483679854 331086206365536442 103099678760404463) (.w4 261706000471228854 70392462246030 197244902083336626 102950183588135730)) (.seq (.w4 92677992118684490 137013672301761182 97885820179254998 53410231168991582) (.seq (.w4 91553479353240342 83670887190701466 56932027266434450 122095369685371226) (.w4 88458109423390086 124345361386114478 154181786198808502 53455165152104678)))))) (.seq (.seq (.seq (.seq (.w4 223709180678966165 31033765121827290 31314106206847454 25691560221409762) (.w4 1483913563013122 90846849960837554 3592673770015242 50175468098358702)) (.seq (.w4 265367511494761246 50738435405451894 246505428292146270 117589897545321858) (.w4 93946063895203270 46937263620072642 99713320284789174 88038336363825958))) (.seq (.seq (.w4 251852499335847830 56930648427139742 88461532330132906 41451058026190774) (.w4 83673077654159690 152210074227377554 338689840478094118 154183517030386010)) (.seq (.w4 150663194513182086 50921890372849038 77577862583937 26254621846077482) (.w4 50175468047505898 122094369140316958 126736975353548162 123215780587573534)))) (.seq (.seq (.seq (.w4 92677187827761958 133631849510801810 166289440841468074 76634356397837690) (.w4 244251442271291542 183452864485330306 246505428262261022 338687134516316626)) (.seq (.w4 331086571437756602 197243592117491331 265363650389678530 187675045048289426) (.w4 98166779811663670 122518170602507042 80301073030778270 56932027266434450))) (.seq (.seq (.w4 122095369685371226 88458109423390086 154181786198808502 12314884615639270) (.w4 99542776921787822 94789449358184722 228346796235621066 202310154567091146)) (.seq (.w4 228629534050163302 124063684539777830 126736975353548234 87469978991530270) (.seq (.w4 202736112231186534 15270062761608615 84656427572464366 50881827052131542) (.w4 122656459881518722 183452864485336474 150667004033043854 126736975353548206))))))) (.seq (.seq (.seq (.seq (.seq (.w4 331086571437756702 187814889258129027 93668024870699762 90285368955177594) (.w4 85081539128527434 171213182883530918 84241722733694362 122094476455773602)) (.seq (.w4 88458109423390086 53414521925471662 253505672172344962 237782276556391130) (.w4 26254621850927106 124063684643324710 206146720095341834 155165900582491689))) (.seq (.seq (.w4 12737122883019898 89441356278333454 51863364354641678 28360088006756958) (.w4 91553410605451330 50174540291967106 50737567619947294 246505428262261854)) (.seq (.w4 125471231195023882 154181786198808502 150669817195465162 202733981954543846) (.w4 186409862486402242 137151771743455838 99150507775298042 143343960209166910)))) (.seq (.seq (.seq (.w4 51863364507861614 76635309882413250 67626164943136154 150667004147074450) (.w4 26250301208071566 71324387967782 202734622051998146 213572898905460966)) (.seq (.w4 53414582085552750 52568292081378498 93664357091973218 94231748014184410) (.w4 89439285969489518 47641055215027058 25966085929632950 7251612233433822))) (.seq (.seq (.w4 158967994622743914 81278779345541690 45392214506410210 31315175677035718) (.w4 232005751713366498 90708135212423522 50175468272159274 90425814214056734)) (.seq (.w4 124204619596762378 88175861239582158 50737756523794566 246505428262261854) (.seq (.w4 199636593260433594 88458156627265602 93948791139798446 53455165257092626) (.w4 166287070115727985 74381392695330982 122656460012459650 183452864485336474)))))) (.seq (.seq (.seq (.seq (.w4 246505428262261022 331088701682159802 228207269768894083 203014559491621746) (.w4 101266157033947902 80013451990206610 87331505030889750 14998122569861862)) (.seq (.w4 91553453562724894 76352134034294914 244251442271946986 90427549381237598) (.w4 213572727139142098 77619415768567314 150661064168638954 93952609456556618))) (.seq (.seq (.w4 127299560155423451 53271478001665498 154185372455733370 77620437940902750) (.w4 26991011202934170 121388525446304137 338687104422055262 244251442271291542)) (.seq (.w4 122094369140314398 81983505101852034 76635455915623906 244251442267620842) (.w4 121671284796887326 150661064295254174 90147384323377435 188801060916102694)))) (.seq (.seq (.seq (.w4 173601360654572930 152067678730523018 121390690107204314 91553410634026390) (.w4 59041105139009666 80293097258944386 121675012645652810 154183517030385202)) (.seq (.w4 90431359016963470 88174903460039122 331089539433826462 55666506482361051) (.w4 148980937284847786 48069027043281514 152071930759683446 313922194146656798))) (.seq (.seq (.w4 76634356397837690 50175468031510678 74944866588629790 122095369685371226) (.w4 123218370526252422 338687134489057206 246507897837915794 331089646610616506)) (.seq (.w4 265362018511659739 236798114952713866 80301073016883734 150667004147074450) (.seq (.w4 123218370555350414 154181786198808502 331094521366255234 9787902208547463) (.w4 92400356607204726 217829129977921898 0 0))))))))
def a19 : List (Nat × Nat) := [(923,9187573055919704318064),(1464,21103786583077304958449289585563402251),(1418,73448700676721625060966416),(1440,1094469277987643438),(191,636374631328278355810291089424),(388,8966117539897136029833),(582,636374631328562084236888252432),(2230,8965892325277929316368),(1697,8965892325280076800016),(1547,2422210059899592021342144461553959778076220939324818934841467109656975949539780733003728340977736793110741003)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 157981749836978221 92679529588398694 238906492883898406 121395663716811314) (.w4 76634356397837702 77337579933468138 244251442271946986 90427549381237598)) (.seq (.w4 93948791204809170 77619415768567314 202735077272921498 71578067444443) (.w4 92400356770258294 50175365192943746 150667004063193886 123218370555350414))) (.seq (.seq (.w4 203051878324833554 100560966477613845 91552796528416434 183452864472615042) (.w4 88456271061257614 89301941490751414 3592673711430494 78042530233781934)) (.seq (.w4 133633073744777502 313915322300175150 203059115322707374 310960264390836753) (.w4 99855999133750710 116885522941677842 29069659520306422 166284411493095374)))) (.seq (.seq (.seq (.w4 77197577011138786 94790776606362186 12318565513762794 202741931911217254) (.w4 338687559685441694 50175468031510090 50738435203341086 246505428262261854)) (.seq (.w4 117730669335482554 124204619596762378 154181786198808502 186832057891136706) (.w4 265504280490214902 78040533109113410 48064826625165958 11048139807850838))) (.seq (.seq (.w4 53271478041643818 123218370495055410 83673077728217710 166289440880133522) (.w4 183452864485336474 121675081431847198 313960256172921018 261711558209376165)) (.seq (.w4 90849774652163130 124204619596762378 154181786310217166 230740188249752635) (.seq (.w4 205697393591916942 124204619596762378 221064249517998906 88323079965708145) (.w4 45394585371347638 13018735245591710 235103136086294886 338687559716635406)))))) (.seq (.seq (.seq (.seq (.w4 183452864458852434 150667004033043854 154181786310216202 132223757303748226) (.w4 12641293508217454 99432674361019229 86068698875235222 227927280894412238)) (.seq (.w4 94364823108389614 53271477963918026 123218370495055410 152069667412839918) (.w4 265367988256442698 50738435405451894 246505428292146270 132226596334275970))) (.seq (.seq (.w4 12641293577954010 1199234336230125 12598833488790870 93946034013408942) (.w4 50175468098360962 338689840478100254 154183517030386010 150663194513182086)) (.seq (.w4 97153632643911054 48344794078708058 152069667338783306 265367988256442698) (.w4 50738435405451894 246505428292146270 331088667380354434 97179607311877471)))) (.seq (.seq (.seq (.w4 2470019673722286 197244902042566734 158264423196854886 93100681150662102) (.w4 91550073341411670 50175364948888086 213572933235841822 166289440770689646)) (.seq (.w4 183452864485336474 121675081431847198 152213282454180026 2789669420337618) (.w4 96335521623114609 158264423397919430 94507605038929526 12314575417449226))) (.seq (.seq (.w4 2751598726283366 80293075801670414 124204422002968146 265364401999517622) (.w4 183452864485331574 186409683147230598 123218370734395622 244251442274439394)) (.seq (.w4 122094369140314398 331091128571727234 96053707503076703 92122266194871646) (.seq (.w4 313956339163793874 170369986039579525 98589653663549934 167839709117095286) (.w4 52427096146515762 199643353605278342 338687104451022234 121675012645651946))))))) (.seq (.seq (.seq (.seq (.seq (.w4 183452864485328466 246505428262261022 93946102522908858 12174039713650306) (.w4 199681415629439318 133915399101024481 91553410592349174 51731362880753170)) (.seq (.w4 244251442271290858 56930648406429058 121812022226519458 125470170396040030) (.w4 123216042580052590 208970089889727954 24423973824954769 145176158906157774))) (.seq (.seq (.w4 208927805881256090 14567470358790530 231442801964419638 48634842017768590) (.w4 53279475252660758 246509164816828650 88457224544260282 124345361386114542)) (.seq (.w4 11057472949259754 64249388705710422 20481172261246902 329295243564881450) (.w4 197530792324434669 338688508905198338 154183517030386010 150667004033043854)))) (.seq (.seq (.seq (.w4 197246447373624514 78040541551071902 93100681150140446 48634850518305402) (.w4 76633523081124306 244251442271298970 183452864459902338 150667004033043854)) (.seq (.w4 126736975353547218 12174130086482206 331091033881772374 23011457695786127) (.w4 89441699749373330 178249150997662282 78044664944853570 94086006794028498))) (.seq (.seq (.w4 122514708955997326 53279475252661662 56932027266434450 122095369685371226) (.w4 90428434260364678 93948791206906322 313921154820541970 12033426776588602)) (.seq (.w4 123468055452913070 17384260235887766 213569596284806542 313919673031264878) (.seq (.w4 199640772353917158 100282819973259971 88600212565205698 334466551805715750) (.w4 157987556711532902 41732361202372354 92678365596028966 336012349047643514)))))) (.seq (.seq (.seq (.seq (.w4 120404642990196906 53279475252660778 77337296459859598 244251442271422698) (.w4 81559111868157314 121812022226519458 262828820771964570 88456271088130910)) (.seq (.w4 126736975353548270 11057472949260574 199640772353917274 84658221780280514) (.w4 123502370945173670 98306374760337234 242704163183460358 19775577780456174))) (.seq (.seq (.w4 76634558239935106 244251442271298970 183452864485330306 150667004033043854) (.w4 93948791205726674 11057472904039954 199640772353917270 84658823045817538)) (.seq (.w4 77477226627797106 64254070193192966 94085843514229162 152209103413250654) (.w4 91550107701024298 50175365192943746 122094369140316958 213572929002605954)))) (.seq (.seq (.seq (.w4 202737057230555758 167691600558138074 12318406557633186 90712529187569994) (.w4 56938649949900306 122094476455773602 88458109423390086 199642314219916718)) (.seq (.w4 23998676347102402 28220810644228074 96336320541693666 139684918656570854) (.w4 152210559403362686 327435810525217870 83671209544059434 150667004147074450))) (.seq (.seq (.w4 124062855615024526 228773492576294838 96053960806570418 313921154862877378) (.w4 90290083683601006 73931528407734 40469370217768262 27519077419782374)) (.seq (.w4 171209738097597022 338689363575904614 154181786198808502 202738444477205162) (.seq (.w4 77478535542055642 122374048627231434 50175468272160158 150667004063193886) (.w4 92924511296490894 79872559876214822 155482117669720294 0))))))))
def a20 : List (Nat × Nat) := [(1440,133602206785601),(270,10425760213826363556375433708953645),(1570,2329671614797381913674323747469780280802751399513955737611),(670,9298253473630636703809),(2230,133606837420097),(1652,1094470925175193630),(1418,133602206031901),(1625,141303553032257),(601,77380218275579761615282204),(1104,7741210748417850806289195319369577086706688837075345170627621763631715677737891242012)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 327430991670350145 96898385863444838 202741932086332074 53279475252660778) (.w4 244251442271291250 183452864485330306 150667004033043854 124063856311470602)) (.seq (.w4 154181786198808502 91976189035521218 156012129515932362 338689990738774182) (.w4 122095369685371226 213573736571276678 202737057230555758 83497139881183802))) (.seq (.seq (.w4 122374211872033018 50175468272160158 150667004063193886 138952666490408334) (.w4 234509933542704230 71505006762478 328276365740934270 199640772556429890)) (.seq (.w4 90850672310952666 246509164816827882 88457224544260282 124204619596762542) (.w4 126736975353548238 328315480060268830 44685164206036713 261701486510938606)))) (.seq (.seq (.seq (.w4 641416890221602 41171442683281410 146721754557121662 340662308267425894) (.w4 53271911858113946 84235100007368082 121812022226519458 123218370582354782)) (.seq (.w4 124345361386114318 126736975353548258 92678447326892318 265329828807386226) (.w4 15693241561717026 241020935512853194 40462042934608842 152208197249997414))) (.seq (.seq (.w4 92122704226095178 338689363602902414 124345361386113558 93948791206776290) (.w4 328311563004874258 261710673264187681 87333880115798499 18511268260157834)) (.seq (.w4 38211604625687390 33149994292415798 123218370491648130 71753954301570) (.seq (.w4 117592714930627042 83673077629912406 126740626104321426 117449220161867214) (.w4 265361747706841710 338694783828562550 154183517030386010 150663194513182086)))))) (.seq (.seq (.seq (.seq (.w4 37899885871173006 30330099135745286 192881769362554894 39764656422459878) (.w4 89301696690588178 305189245688284146 48065440918209338 50175468098357962)) (.seq (.w4 96902835483646750 50738435405456498 121675081431848030 126740625990553786) (.w4 117449220161867214 331089646577191534 92958698287956979 46380048335831598))) (.seq (.seq (.w4 45107745934871862 202736112302098954 71753909863290 48068395683095010) (.w4 50175468098357962 96902835483646750 50738435405456498 121675081431848030)) (.seq (.w4 126740625990553786 90849632999116238 353284896788766 37647293206823978) (.w4 117589961862617410 95878499803400814 213860932269572494 30329850036423342)))) (.seq (.seq (.seq (.w4 13018662235081218 53553387004821506 125471063723673474 126740625993567694) (.w4 214415030429485542 50175468098357962 117589961945062174 265361421292211466)) (.seq (.w4 338694783828562550 154183517030386010 150663194513182086 82235192590273934) (.w4 52710495212734130 52010153622832998 89020028579940946 76635236781072866))) (.seq (.seq (.w4 50175433646606078 262828795001379614 93948791204809170 265366721269534226) (.w4 338694783828562550 154183517030386010 150663194513182086 42969433339137422)) (.seq (.w4 64394468474945538 200061284035398322 97041420995206046 236511975791591754) (.seq (.w4 340657571040134978 97187334154424550 96902401599670518 76635236867581042) (.w4 82544991543829914 121675012645652810 183452864485328690 150667004033043854))))))) (.seq (.seq (.seq (.seq (.seq (.w4 93948791204809170 202735072981224978 23301702198863042 248756472247685242) (.w4 81280729499896522 90848842695381218 64812166820464770 124204619596762378)) (.seq (.w4 96335689103385714 52565827798373022 265362271923669162 236509703605130454) (.w4 53275326325269970 123218538173236626 50738435231780254 246505428292146270))) (.seq (.seq (.w4 122094369024052634 40749358277043394 163749212395864074 80012227917191930) (.w4 197246551381709254 304910725652093362 52570569601387186 95774744969024726)) (.seq (.w4 236509703519273310 122656460012463570 53279475252660778 121675012645652714) (.w4 50738435143043198 121812022199260254 123218370582354782 328276378576686538)))) (.seq (.seq (.seq (.w4 90146623256896706 97189262547159194 19779709561933938 338687559693567334) (.w4 246509164816828746 117730622122168506 126736975353548046 91837398135279902)) (.seq (.w4 48669291672577138 88596042221947557 90143282603959690 125471231175624178) (.w4 328276378605915622 304908655591099054 152069821933225302 244251442274436454))) (.seq (.seq (.w4 122094369140314398 30226242830404994 53699110747315577 316167723310186498) (.w4 50737601918337906 117729668639167582 117589961945061326 77338954407677194)) (.seq (.w4 86061895490145630 95774242459945182 48071157347066570 50175468098357962) (.seq (.w4 121671284796889886 126736975353547334 76634356400458194 48635138205880606) (.w4 87193893380924610 95914619410260630 170224928070369974 91552173649234630)))))) (.seq (.seq (.seq (.seq (.w4 123218370516813954 328272994243774950 313354940621064682 97180702724653882) (.w4 50175468002021602 122094369140316958 93948791176236418 316212287944723986)) (.seq (.w4 89160065825449325 77374971287170 210480131557103594 96196094162314598) (.w4 50457205084980058 117589764505798038 126736975353548234 89307954458203778))) (.seq (.seq (.w4 48064663613408058 83669920880069322 246506416218506642 121114944681872782) (.w4 316212056013218586 336013637530360385 316169729050349970 91559299009022122)) (.seq (.w4 123218370516813954 126736975353548270 48071157347060294 83669920880069322) (.w4 246506416218506642 338688478840033466 71559815734466 150662249634530386)))) (.seq (.seq (.seq (.w4 124063684573989398 89160065879576010 94471227776243330 52008757656355138) (.w4 19213504276531878 338687104420086318 154185372455732714 121671284707629918)) (.seq (.w4 304913955509702062 92113899493034579 304917786578330314 58760827640580690) (.w4 71005003095282834 170224936434600622 237213481309899462 49187754413328754))) (.seq (.seq (.w4 241017190110925010 166286103553313482 92967129229363366 338688508905202138) (.w4 244251442259494386 183452864485330306 150667004033043854 154181786198808502)) (.seq (.w4 98701470137915010 99328349389918950 153477304169335601 185318843100894354) (.seq (.w4 93530358207023829 183452864472615730 77903021074222470 120403259969703290) (.w4 244251442249271530 121671284796887326 337463648615077506 0))))))))
def a21 : List (Nat × Nat) := [(1440,16308863041),(2230,9445827435566967259164),(1418,38388006967729798114566155),(470,601711705581005045001067003969),(2166,133601132290076),(705,41210996940575273166021220001131135016),(1316,29233333604035834330413774894761559395795623862313),(2397,347128393718024309236428163616509570482209)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 123218370756284601 73819932176655554 170228136212365958 99296704292651782) (.w4 14572053309625490 500567730487298 53271911965328482 124345361386113546)) (.seq (.w4 89161066578646966 92685362107322998 157983360534513886 120403259969703290) (.w4 244251442249271530 88455880294600066 91977122012401070 84235125865121958))) (.seq (.seq (.w4 122094476455773602 122657319093734790 170225081357804738 93943478312569742) (.w4 166283895963848526 79871353174427794 121390904976017962 80294411522607254)) (.seq (.w4 121675012645652042 123218370514327170 77901006723680774 50738435204130202) (.w4 121812022199260254 331088684560227166 94089417001567331 53269742803681826)))) (.seq (.seq (.seq (.w4 50738435244889730 77903021018911838 76633922566294906 50175365192944990) (.w4 150667004063193886 123218370555350414 127729476616824002 28501907726338902)) (.seq (.w4 101265817718685974 122656459967761294 93946033803429458 338689990709676198) (.w4 154183517030386010 150667004033043854 215402631221191874 253820539164229986))) (.seq (.seq (.w4 42292175987746002 492583641219434 231448522741451590 39479955842079334) (.w4 124063688809972270 125330553869635018 89161066578646966 122655274573696846)) (.seq (.w4 183452864485331574 92685362107321734 181202198549825758 121391308606738826) (.seq (.w4 80294411522607254 154185372455732810 202736065088789342 150669817407146142) (.w4 19678168022976978 123222768499361365 232610070823766502 93945127641483893)))))) (.seq (.seq (.seq (.seq (.w4 97606643028886627 93946033757815114 231584969500298047 93522936580087066) (.w4 93948791206776294 3594530214317586 56508852717816638 74108533408074246)) (.seq (.w4 19637524676813926 157980186554733598 77903274605349086 91553410632717058) (.w4 80293097244002434 183452864485328434 123218370526252422 122375453360851102))) (.seq (.seq (.w4 154185372455733578 122656434214607710 150665668468737482 71323318985922) (.w4 102952593241346786 93948791174271718 42965314300743186 100704740470620162)) (.seq (.w4 213574333436594994 48066557528050286 26529847725036263 52567185076196070) (.w4 50737601960675498 19634346470347870 181199625789966774 154185372455732810)))) (.seq (.seq (.seq (.w4 202736065088789342 150669817407146142 170267280563177938 91832411813779129) (.w4 127018579051354586 80013443360819750 90710506079717590 80293067197844010)) (.seq (.w4 246506416218506642 77619424328224142 202741657071068570 214415030326857914) (.w4 117586770784488902 3589160375356682 61014246509743534 154183517030385622))) (.seq (.seq (.w4 150667004033043854 52570568419288258 148973618668570794 170224747414094630) (.w4 183452864459908506 246505428262261022 304913955504591034 331088701610590766)) (.seq (.w4 94648342625424103 338687104448925050 244251442271291542 122094369140314398) (.seq (.w4 27236957182856578 100876354389085038 25688880150151697 214414373292808734) (.w4 117449022593371590 116780498041897786 102811812660318609 338687104422054622))))))) (.seq (.seq (.seq (.seq (.seq (.w4 154185372455733482 121671284707629918 97287867358185938 101263086226575626) (.w4 71429156662086358 71324483128114 215405746160736598 170226637199971882)) (.seq (.w4 3589181857403934 56649177754173770 246509164816828714 123218370555350414) (.w4 93948791199567122 338687134545153554 150665668468737482 12359818532029782))) (.seq (.seq (.w4 232856421550463501 124204619686939206 164986627931049230 209915145954461198) (.w4 76212152627432050 86063763829362202 122373597693675746 91552504393698714)) (.seq (.w4 80293067176085634 244251442273781998 121671284796887326 77619591833389522) (.w4 202741657071068570 12315129423794362 86767472860629543 91412089056335694)))) (.seq (.seq (.seq (.w4 86907024775908702 126742129162257818 122375453132917258 48064676328573258) (.w4 56370245485396526 52153575346735086 50174643606984322 150667004063193886)) (.seq (.w4 123218370555350414 46937263457805506 93106312024236730 256498717621815926) (.w4 125189588718000946 19634346444393962 88455691276190046 56653026011975086))) (.seq (.seq (.w4 246506416218506642 304910137309597070 312834356292691354 262129793365640389) (.w4 94085865059060310 86914944705040578 93946098262149642 122655274573696846)) (.seq (.w4 12315129423792710 123218370508558786 50174643511821770 122097293927062302) (.seq (.w4 338694070846033282 59888836219605178 61011833713397546 19774250763356762) (.w4 127441689142954610 77056203753064846 71425995558031810 76634356399803798)))))) (.seq (.seq (.seq (.seq (.w4 82967199713920766 121813894708660018 181199892115687910 154185372455732810) (.w4 202736065088789342 150669817407146142 71469563737737682 336719086108346981)) (.seq (.w4 93522923769104114 52989990143199858 127441689211900218 79589491481446798) (.w4 76634356370180238 64812063737578986 121813894708659762 52147107141195702))) (.seq (.seq (.w4 181199892085409110 154185372455732810 202736065088789342 150669817407146142) (.w4 56551389972072914 195698125524376757 56511824759166798 53271478035481438)) (.seq (.w4 90426488487479534 83672171429694062 48064676262907294 56652368844882478) (.seq (.w4 246506416218506642 77622911841668494 88458109509247450 250690831969095086) (.w4 209912611962849850 76635236790767810 50315191913743850 93945033111706926))))) (.seq (.seq (.seq (.w4 122655274573696846 19634346443081162 50174643491766622 122097293927062302) (.w4 304910137385094530 123218370582357402 265748768507365358 39479217063399222)) (.seq (.w4 80292465916315630 55806127359591826 122094476455773602 123218370671611270) (.w4 304909360122628254 71469563763299970 152209039051524713 202735107224437542))) (.seq (.seq (.w4 92782395028611546 78043075580723522 39479045326704170 126737782721544542) (.w4 77336875544545410 154185372455733482 88457224544263006 77619591835487662)) (.seq (.w4 202741657071068570 78041940560416954 121389002283876674 80293097262615902) (.seq (.w4 338687134516316626 122377433309318990 154185372455733578 121671284707629918) (.w4 104181272585112990 305369810599616998 0 0))))))))
def a22 : List (Nat × Nat) := [(139,133599119024156),(1058,73449254146606081189847098),(722,8966108499711994609688),(829,28913285083848659113697148920920121355),(1781,11034227574054919494862131290054796),(87,133599051915292),(80,133600863854620),(2169,223801275922523141520390590205795107071013350899491698689968775233)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 141799425548034533 338687104448925890 262828795001374186 93946033803431442) (.w4 50175468070702926 122097293927062302 304909359921433986 12315129519347330)) (.seq (.w4 31285314112782658 23996689020552502 137574079611994854 137013131173234834) (.seq (.w4 11610952402669270 181202615271884374 52143838595055938 122380551243894606) (.w4 56657174987083166 244251442274437354 121671284707629918 213572898905459210)))) (.seq (.seq (.w4 89161904127806062 53694475606529666 99433765222028478 78044106334867686) (.seq (.w4 98456269121328834 53279475252660858 55806127359591826 154183517030385234) (.w4 150667004033043854 92675883124722130 89157570475265702 123224976112031362))) (.seq (.w4 251430504815764674 173606815180197650 160090514487584038 127301282475344698) (.seq (.w4 166709810718510618 121952738386445766 90708985703894426 53271478036793898) (.w4 76352134041372302 50315191907584150 51159642596378266 88456271065849134))))) (.seq (.seq (.seq (.w4 138701555992559846 183452864458854650 139684158445522310 128144036580886682) (.w4 131944275188582782 202735072848972398 338688526254932282 154185372455733486)) (.seq (.w4 121671284707629918 52570568399889602 148131139405679206 23995748244849866) (.seq (.w4 93804411542117310 128144337240001138 139684566632433666 85784260199125242) (.w4 83678772753926298 56932027266434450 121812022226519458 117588871048141662)))) (.seq (.seq (.w4 154181786310217162 12176659756288586 304908105865562598 101651678878567854) (.seq (.w4 150663507905284250 12033392491701658 313743073636458970 101685667955805554) (.w4 338687104454823262 246506416218506642 88457224544260282 304908135752859962))) (.seq (.w4 186832040617151918 92685843201198934 336013483211819574 78044106334867442) (.seq (.w4 50737601937607190 213572967656002654 8092742817483374 152211272418664922) (.w4 250727595831272914 50174540315170498 101686548449663774 50460576587916698)))))) (.seq (.seq (.seq (.seq (.w4 246505578717185430 331089646632897906 169520557525471951 91979187898615974) (.w4 49188355797095170 98167368283656046 204988797030175438 120404664466089426)) (.seq (.w4 50174540559222914 50738435203341086 50458106983289950 88461034311320982) (.seq (.w4 154181786198808502 304908015492732546 121107711966514606 116711732593889466) (.w4 6685505605405166 137714495151085314 90285373033749878 53699454579313074)))) (.seq (.seq (.w4 244251442264213246 61996600986766722 121812022226519458 117448133503687518) (.seq (.w4 213572929003392270 88178223473035886 101686861954613478 78043535168310638) (.w4 11048264508312150 338689470978531802 186804185820367338 93522081881063970))) (.seq (.w4 94087840744021250 91551203106166314 244251442271291522 88457224544263006) (.seq (.w4 124204619596762378 8096273285978038 120966656622399142 93100230246731122) (.w4 89308272343843130 304908140352440934 173152649299299758 138979770927615726))))) (.seq (.seq (.seq (.w4 339252940663097970 183452864485336474 150667004033043854 154181786198808502) (.seq (.w4 12178961822584486 331088701883744570 61015166608123307 131381308026456118) (.w4 130677109515953506 216808976352479170 41870800981396058 187814193460613866))) (.seq (.w4 94083889500461502 93663605306365902 167696403466492842 339252360862434774) (.seq (.w4 120546827856185514 122656459984669218 82966435210012058 64813326614332818) (.w4 50738435143043198 246505428262261854 117589755753468090 125330549574536646)))) (.seq (.seq (.w4 154181786198808502 8092742817486466 123224976112943450 12078343631736486) (.seq (.w4 43138902776814525 65375043868364678 167698722748828262 122516628795229654) (.w4 84233124155297182 90427553733346722 93948791205727502 131944215167962642))) (.seq (.w4 80011618007321162 93104078479493290 244251442271289658 91553449288080222) (.seq (.w4 12037653088242506 304908140351918366 195243809441910190 197246448431598002) (.w4 211520714114250 93809161717750302 50737601918340966 213572933296264286))))))) (.seq (.seq (.seq (.seq (.seq (.w4 94223995496631826 88455893065205906 80291074348357290 122097294010942866) (.w4 76634665608613250 338689470874980538 89301696889291098 131945185757304782)) (.seq (.w4 29065158345428238 265470321482601686 55806127182128558 122095369685370450) (.seq (.w4 88458109423390086 123224976112028106 338689470936451914 197350782958373374) (.w4 71504806615390 53694210291991750 117451977442266982 93946063901363470)))) (.seq (.seq (.w4 80011618007322278 93104078479493290 244251442271289658 91553449288080222) (.seq (.w4 12037653088242506 304908140351918366 134442362480561582 94088296052230710) (.w4 187676316361888374 91552577486129738 50175365192943746 50738435203341086))) (.seq (.w4 246505428262261854 126736975353548986 304908140046782750 12036158491135406) (.seq (.w4 331092961220338882 128327509037980975 61122185630128437 331088670518256834) (.w4 263013285519461779 61541331488542221 106900229595047106 180118904800971743))))) (.seq (.seq (.seq (.w4 331192306182981269 107181704613825498 107069310897392615 263217542207317189) (.seq (.w4 331090105225553090 167311793348711115 61257867941971665 331092982665553090) (.w4 263716972961897795 263781183859527257 331092995739067586 128890458991926607))) (.seq (.w4 264203379144724041 331093008624362690 264561397892816219 264770478036557153) (.seq (.w4 331089048665040066 264983610358271731 138247488890019181 331089143036486850) (.w4 138460608208998219 265896408008170877 331093060165543106 135786595927760267)))) (.seq (.seq (.w4 266318637653106061 331093073050838210 266672460220112279 266881604786396573) (.seq (.w4 331091990719603906 143949370259970471 267303830136364457 331093103116526786) (.w4 146482645052726707 267581615736164413 331093111706723522 142119782909648315))) (.seq (.w4 268007539052977597 331093124592018626 268361310081949127 147251110436999273) (.seq (.w4 331093133069493442 268642785058921935 268851989752913365 331093150362608834) (.w4 157600906643152351 269274215102881249 331093163247903938 158586069062557163)))))) (.seq (.seq (.seq (.seq (.w4 269696440452849133 331091471031182530 269909422455297987 270118665802817017) (.w4 331093189018494146 270472372409245187 158090486905641429 331093197504095426)) (.seq (.w4 270753847386217995 270963116502752785 331093214789084354 271316797340163611) (.seq (.w4 271526083636043297 331090010744005826 271739009805619827 271945070580666981) (.w4 331093244854772930 272301959759568439 272367231506125365 331093257740068034)))) (.seq (.seq (.w4 164356306090499651 164424893652344389 331089971989554370 272864909713510991) (.seq (.w4 167098914521030221 331093274821895362 169000643210550867 169629006740656825) (.w4 331090100843422914 168578430745088711 167517927235457705 331093279117255874))) (.seq (.w4 234021362891267671 273352668802519861 331090148184663234 273568597155943155) (.seq (.w4 273777952169205345 331090234084402370 234443575356724035 274059435735850601) (.w4 331091501100016834 274272284598376415 274337753911595757 331093317871445186))))) (.seq (.seq (.seq (.w4 274694497063837307 170898882541198977 331090160974144706 171533918003303167) (.seq (.w4 173288271632208653 331093330662237378 275116709529296519 215229370306992097) (.w4 331090182490268866 215444014411059987 275326111785754253 331092106691585218))) (.seq (.w4 275538921994754579 275604447141368609 331093356527330498 275961134460214943) (.seq (.w4 276170562485690021 331093373707723970 172237605445738159 234934491282480817) (.w4 331090285587834050 276664821902644083 276874271402303161 331092123872896194)))) (.seq (.seq (.w4 174911617726978595 177651271210177421 331090324189193410 184059554478592919) (.seq (.w4 277155754968948417 331093403773412546 174630142750006987 176528463679790797) (.w4 331090332778079426 178007842473677727 215509646987826053 331090375764059330))) (.seq (.w4 175615305169408967 175258699548398445 331093412268451010 277790721810538195) (.seq (.w4 175684051634560729 331090367137031362 278072196787508159 278137842190848913) (.w4 331092136758977730 180541117266434607 0 0))))))))
def a23 : List (Nat × Nat) := [(2166,16307986460),(937,16308469825),(722,16308699201),(85,16309264449),(661,16308633665),(1867,25905152134),(911,70457643527910659653528307328812630056),(1613,73148646198864826875035748),(434,128759233702949702855639082),(868,2170868077004898532),(1868,621570416527327236),(899,15496291941598654406692),(437,128757462761474331698610218),(759,11797883),(1279,15570087926191990562950),(421,127550160255335989672722470),(758,11781497),(761,11830655),(760,11814269),(757,11765111),(1870,16012863827157353652274),(1202,1891637199902146725),(1188,15717679895379468181642),(436,128759233702949702923018282),(435,128759233648905407815565354),(1872,2459098453156511949),(1873,19997360575669274886358),(918,73148646198864833989411016),(1874,8929278100446696358093),(1875,1039991742920170675309756326037),(915,2441079656197873802),(914,15496386543580517703845),(1877,1089999767315521674),(1878,19997360575668469547146),(1879,1341988059611829374242557837322),(1880,73667950198788),(1881,1342004383172950056422430335164),(956,1900632854419062951),(1882,1954695291669495987),(1883,1089999767315538125),(982,1891637199365275813),(978,15717679895379602399370),(983,15570087921793944051846),(1887,145692754719039280975134934),(1889,958238738720942713541995389070),(1890,20144934528258951299286),(964,72783792555212904398663354443040473222),(1891,958238739311234019200354082922),(1892,73147649962072320517709962),(1893,1089999767315537993),(1894,1089999767986626698),(1895,282590730362953),(1896,1089990970954121289),(1641,1089996468847763529),(1022,4795234653868644818838820218405598007898718254),(1898,282590730379337),(1899,282581602615306),(1900,2423069656137547981),(1040,599233709661100721140900888710),(1039,8486488675487908446342),(1901,40213568962722240776045660854572597278),(1902,1141443586267351777781824438288),(1009,7849926415062214918437168026271856),(1903,1089990970819862666),(1904,2423069655063756938),(1905,9391340020687860953465581531611212),(1906,116972502285270777446391953),(1050,5132048865548747979355232729653324),(1046,10993650383608026070520082868838476),(1907,321263112362498808728685211344329187049548),(1908,7527046286980775231622),(1909,1332099048916508247918856478854),(1910,16344873715079688331402),(1911,10912555408724035566954021053882502),(1119,89727595799063725605182942331754651688),(1912,673482905652448238365187383310),(1913,5517171963104856027236059467333638),(1914,19849786610978795634767),(1126,8929291613445407088840),(1915,40213771774421345298480597594615627780),(1916,135803108450308),(1520,671137796),(1917,1954695291401044147),(1918,4908912645418443396892180213260293),(1919,35561027558858298028910098790677004292),(1920,1954695291669479603),(1921,1342002568640423413369212739718),(1653,8670956116225003962447),(1123,1059805432677475988283270987914),(1922,116972502285270777446391950),(1923,9335183037858303287434),(1924,1193515047138070715604156596438),(1925,6066115790668395716300862699190168209037951006),(1926,8043618174189144457350),(1927,76473487247114805276156042),(1928,42540184482971304184975831780465655942),(1929,40214035507681279882824692831865618544),(1180,264998544556233),(1930,157773748616198614791536726),(1177,17783809838017935081647),(1932,14278869912819313885398),(1933,163818894430291754464436412),(1934,2475657696761984592702188955272394012105097226),(1165,11155924517833330988755715726868556),(1935,11155837851149584386159678671863818),(1936,563541831298917948223531296365565414785028),(1167,230908985933989),(1937,34563984768515300132246186391837392912),(1168,1337045066306801467441208828049),(1171,74607911335424611264793053848054972470),(1938,121203742568352486790348879),(1939,7849896704499316619867564381806745),(1187,82421912486564553008072113372666396784),(1940,46590739803844082612963368882573830697542525370494),(1200,32348389577),(1198,15717679888782398414986),(1205,1900614711537623174),(1201,15496291948746352402585),(1197,127550160340913728441753734),(1194,46590962833074139341287614672532081064196733001887),(1190,84748061484141124905521907105634197694),(1941,46590739803844082612963368882573817182344187461758),(1662,927847086958313502),(1229,783679116015812625),(1942,927837190414786698),(1212,8080601757971630866566),(1943,15705120906),(1944,133056612221129),(1945,599235825428845483584075849866),(1232,1900619109986787462),(1665,9372026966063419621449),(1946,73148314112420664046772362),(1947,133054800175177),(1527,15944059559942),(1948,10080956807329151771668731569479756),(1211,68917036814251968680427566),(1949,77077322967617015594958878),(1950,633898448428168576816265642118),(1951,42540468478801157880240686288011247754),(1952,5172613679013616788050192520265870),(1214,596244828612247170312384443178187079467062),(1215,601690011178176564455657913335646428151866),(1218,2522156544990716080),(1219,633902075796044828804942004398),(1231,77380144691300088048394380),(1953,4908853217344717564869227354054735),(1954,2854824818790839202462373234119619591667794054),(1528,6125718541823929102567196630040580),(1529,6125718536684223481773946520584196),(1220,67707446875822438698713134),(1530,25839664226308),(1955,2698703265025535929578889393428724266778574982),(1956,626470505960996887912634204294),(1668,8265073695704304132160),(1957,73147428547100240340312202),(1224,958238739311355618040768495789),(1958,8301940144116111327366),(1959,1089999767315538058),(1960,133055538339978),(1961,1089990970081099910),(1962,8670897568330336518278),(1963,1058459175552630861),(1223,1062225702611336582626744598704),(1964,64306597209522337610653967480086134904),(1669,2920983929731963059059240705597454),(1244,123155906297886),(1965,47500297502030813530559049840439713647458210922500),(1966,1342002568751112885010724790406),(1967,4908922542590937734121315766452268),(1672,7637875390003085312030),(1242,1008911876090306624),(1251,5531254565024590631920955523919736650566303856),(1262,91056864307682830165599261456526827564),(1253,5192893616364225650513555576168582),(1307,67707446875791097382633488),(1968,348491517697169828325485339143807645753478),(1969,42540204777761819386774554770595168352),(1970,25840603750404),(1240,1332090583557732041713049976862),(1971,5192896089524110442173694582276192),(1254,1190975697974300788562377179248),(1255,70730241044694782876721287),(1264,2319552480870791601118696351890076024928518160),(1249,77379554476568266530701408),(1531,1940352686417090557790136228186239165249183748),(1265,585355792708574807893633674974178510487686),(1247,20661506416563946266793),(1243,783713752779849758),(1245,95663954591774),(1972,6420178585566483398790),(1973,5192923329947888944600891801436298),(1974,5192928281102918967426133248786566),(1248,1058459175552131078),(1263,5192876283390286876228717013893216),(1975,5192896092244304171735056209125514),(1252,8600786562558962331276368443129896),(1976,563541831298925380095007377298417122328580),(1675,61659386111308658534129674),(1282,633902377326455900917344886922)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 278278712823190541 331093438134199490 278635146741456619 179906202055024369) (.seq (.w4 331093450927482050 279057359206915831 279123103393584109 331093463904789698) (.w4 279479571672375043 179199469481432029 331093472401663170 178430054939139851))) (.seq (.seq (.w4 179343282166374157 331090388615275714 279901784137831379 279967635697898577) (.w4 331093489675379906 280323996603293467 280389891112637561 331093502560675010)) (.seq (.w4 181667017174327079 181876587021541161 331093511058859202 182652179593731887) (.w4 187224620168978225 331090538946471106 187437254202266719 281095171987282501)))) (.seq (.seq (.w4 331090607753372866 183918816990106783 281234393352180929 331090496084354242) (.seq (.w4 281449896511181879 236761282607387781 331090508927837378 281590633999668291) (.w4 281656476968227913 331090650703570114 281872108976641223 237042740404229237))) (.seq (.seq (.w4 331091535425283266 282153583953614847 282363200951885653 331093562692052162) (.w4 216288439341981535 282785426301853537 331091544057816258 190955691414427655)) (.seq (.w4 283066909868498793 331093584167544002 283420221349994355 283629877001789305) (.w4 331092205483566274 194474128626588271 199184652389389705 331090938389570754))))) (.seq (.seq (.seq (.w4 283842433815451091 283908736343414261 331093609938134210 284264646280912779) (.seq (.w4 284330961693382145 331093627118396610 284827596234858395 194120877357473697) (.w4 331093639919281346 285249808700317607 193417202800598957 331090878254654658))) (.seq (.seq (.w4 198133303327233435 285600261968306097 331090955649918146 197007403419342307) (.w4 196229139364124017 331091028581131458 194333391138100775 196794915406028729)) (.seq (.w4 331093665691575490 286094233631236031 199748293832546317 331093678579229890) (.w4 286516446096695243 286582628363081093 331093691545003202 194755603603562455)))) (.seq (.seq (.w4 196369894032348545 331092261236876482 240073074896181923 287007679801532377) (.seq (.w4 331090839687111874 287220133539124599 287429905151500261 331093717315593410) (.w4 198414778304208879 287852130501468145 331093730200888514 199399940723613691))) (.seq (.seq (.w4 288274355851436029 331093743086183618 288627508423991303 196654268111986701) (.w4 331090904027473090 207140502590363059 205799597809931921 331091131669259458)) (.seq (.w4 206296077659444871 288978064768049169 331091355085022402 289190458377934679) (.w4 289257143153006425 331093773151872194 210658939802525731 289681773684662309)))))) (.seq (.seq (.seq (.seq (.w4 331093786037167298 290034883308855343 211713222315679797 331091299178489026) (.seq (.w4 290316358285825827 290526224384598077 331093811807757506 290879308239773767) (.w4 291089191517888589 331093828988150978 291442258193719383 291652158651179101))) (.seq (.seq (.w4 331093846168544450 292005208147664999 292215125784469613 331093863348937922) (.w4 292568158101610615 292778092917760125 331093880529331394 293131108055556231)) (.seq (.w4 293341060051050637 331093897709724866 293694058009501847 293904027184341149) (.w4 331093914890118338 294257007963447463 294466994317631661 331091423809610946)))) (.seq (.seq (.w4 294679220428904343 294745918083766117 331093940660708546 295101432894365887) (.seq (.w4 211291164469436613 331093953467884738 209251564917661899 295449523921164057) (.w4 331091273486673090 295664382848309003 210868969184239829 331093970647360706))) (.seq (.seq (.w4 296086595313770715 211994881975984353 331091277703914690 296368070290741007) (.w4 296578121067471081 331093996496987330 296931020244689139 297141088200761593)) (.seq (.w4 331094013677380802 297493970198634755 297704055334052105 331094030857774274) (.w4 298056920152580371 212276417082237209 331091415143130306 298338395129550735))))) (.seq (.seq (.seq (.w4 298405359068977245 331094052333266114 218118026692305191 298829989600633129) (.seq (.w4 331091574137529538 222340151346894883 217903528614631529 331091612716868802) (.w4 221917938881435719 299111473167278385 331091672922039490 218540239157762175))) (.seq (.seq (.w4 299249762524272713 331094078103856322 217132864272900415 221142921798295873) (.w4 331094086621045954 222762363812356423 221984928661837941 331091741569688770)) (.seq (.w4 223043838789327039 299812845621680325 331094095284249794 219243926600196431) (.w4 220439251536388433 331094103800259778 300449457456849239 300659632783827293)))) (.seq (.seq (.seq (.w4 331094121054840002 301012407410794855 217622079407724673 331094129567442114) (.w4 301293882387767663 301504083483763061 331091655744398530 301716094853224559)) (.seq (.w4 219735615634219393 331091754452493506 301997569830197451 302207792400376201) (.w4 331094168300922050 302560519784145299 302627466539767885 331094181186217154))) (.seq (.seq (.w4 220229089019601311 222128187295998369 331094189701178562 223466051254788519) (.w4 259562563902184217 331092815346508994 258791160864873639 256889041249705185)) (.seq (.w4 331092480336569538 259072635841846127 259140750869077133 331092823936050370) (.w4 258509685887900847 259985180094176401 331092755217360066 257665260956982383))))))) (.seq (.seq (.seq (.seq (.seq (.w4 257451978318224597 331092583416308930 252880186348444623 246755869073677469) (.seq (.w4 331092841104385218 250346911555689663 303473046816103553 331094194071905474) (.w4 314523206305489323 317830100284416809 331094614992069826 317619431052190515))) (.seq (.seq (.w4 314170861162668781 331094649348400322 314945418770948947 315437511442768633) (.w4 331094584925070530 315367631236408087 315719025074184989 331094636464940226)) (.seq (.w4 317478693563704135 316844976520635213 331094653645857986 318604593471595351) (.w4 319378289965736817 331094692302922946 319730493379486587 319941257099027329)))) (.seq (.seq (.w4 331094709483316418 320293443333432203 320504224232317841 331094726663709890) (.seq (.w4 320856393287377819 321067191365608353 331094743844103362 321419343241323435) (.w4 321911633475609521 331094782499595458 322685980637701071 322896834548802517))) (.seq (.seq (.w4 331094799680382146 323248930591646687 323459801682093029 331094816860775618) (.w4 323811880545592303 324022768815383541 331094834041169090 324374830499537919)) (.seq (.w4 324585735948674053 331094851221562562 324937780453483535 325148703081964565) (.w4 331094868401956034 325500730407429151 325711670215255077 331094885582349506))))) (.seq (.seq (.seq (.w4 331130229942166575 98167368119949149 312932805421894218 318705494841690334) (.seq (.w4 91554961247242406 55804864459901462 121813894708659794 88174903544188398) (.w4 304908140044026170 340659735582412454 204991803388529106 244251442246125698))) (.seq (.seq (.w4 338687868954283406 262828795001376094 93099435767041554 12213682440310970) (.w4 199642365744712421 250724207105869142 340656677745397990 92397264230353494)) (.seq (.w4 202741657032789670 123218370529531830 76634356397836810 121813894708667802) (.w4 122097225110717930 262828795001376130 150667004063190546 136306265388255755)))) (.seq (.seq (.w4 246509164816827882 52287690036940986 91552431430373662 313739667696854426) (.seq (.w4 265510821722920238 204429214210401614 126737782694544722 86907024752707714) (.w4 55806127359591826 122095369685370450 125472068860841350 78041761315493614))) (.seq (.seq (.w4 20339717569447374 91552431430374578 86950919323716106 101828711772264881) (.w4 167832283195968250 157984060600816586 86908558080020934 186407424042535798)) (.seq (.w4 52285727286437330 120404625779525802 77336875567745578 121675012645652714) (.w4 154183517030385234 150667004033043854 56973834334836462 45394894511211777)))))) (.seq (.seq (.seq (.seq (.w4 214414416096462162 156861970349752322 179795064189946598 235387609119396954) (.seq (.w4 50738637038752630 50174540357243998 122094369140316958 124063684539780482) (.w4 90430139331710410 56933019294442906 27937467634059939 90430139331710338))) (.seq (.seq (.w4 38777883296605594 96337046465193091 51159642596380058 246506416109067566) (.w4 183594996775620794 130676886174639458 42999853386369734 75930668928402590)) (.seq (.w4 150667004147074450 206538781887630734 154181786426739210 69738060613452959) (.w4 188940892103707318 203859684294329502 94513317386191694 20205864859408210)))) (.seq (.seq (.w4 75931583914902606 262828795001374202 136305857400474182 246509164816827882) (.seq (.w4 58480139524575418 231161541552965454 338687525435938742 38811285282819602) (.w4 90145408889456589 122653054184657702 183452864472616354 150667004033043854))) (.seq (.seq (.w4 338687525435938742 239502952267451922 99577096707319177 164314026372961538) (.w4 239467729263071434 160658785807302670 70620037448902 38776109389912442)) (.seq (.w4 76638616926748874 82966813172237810 95775728642755858 267054931158959570) (.w4 50737567559651106 179794802219619422 154185372455732714 121671284707629918))))) (.seq (.seq (.seq (.w4 117589961945061326 338687525435936010 151227643277510287 134897116753105742) (.seq (.w4 70508338283786 82965846782450042 150667004147074450 214417156362800526) (.w4 117449022593371590 206538781864558770 154181786426739210 205692776315916027))) (.seq (.seq (.w4 34128855974609506 230183130803930186 96900820922863354 90430139331708558) (.w4 89300859168165394 87188882102619938 50174540559225846 150667004063193886)) (.seq (.w4 70264993987235214 101545244230485978 122653054151105810 183452864472616354) (.w4 150667004033043854 124204619596762378 338687525435938742 100559901248392722)))) (.seq (.seq (.seq (.w4 12883100243757939 213431147790404446 104357464099066546 178248644036989894) (.w4 82967088109391242 59463480828954418 125475491767846322 89301761145638346)) (.seq (.w4 267051392105907666 183452864458851922 42995747307326854 213571911286980610) (.w4 37365809613442578 136307223369292270 50174540413078314 154181631722068766))) (.seq (.seq (.w4 206535852720328890 200165034516351498 103093309123135406 95635734136428182) (.w4 77496250074150 100560116159552126 267050996969441994 136306042200328014)) (.seq (.w4 90849723192249750 53270717792848002 121675012645652354 122095369685370418) (.w4 117590769512942982 338687525435938742 126979602 0))))))))
def a24 : List (Nat × Nat) := [(1283,8722490925214373125295588166975626),(1977,5172613682942625692789437363511434),(1978,631422568681720275489063919755),(1979,631425893522872120898647187595),(1980,64306597224379733849872846563659178159),(1278,5192920853161042087041785981665392),(1981,73148055772430842153140369),(1982,2459098452082720906),(1275,20661506416563946266799),(1983,10304097980428649995727553242177674),(1984,42540427871882921264451037815167303776),(1985,2843682613134533527550465204547593910520692766),(1271,10080956807933614681476046290796683),(1273,20144772382177677623430),(1986,631425893522912663191031988358),(1267,4908922549542999062164781604675723),(1987,7849918988026478914879787784970393),(1274,4616534682000735831847168379826711879529578500),(1268,4746596416093351393910580934189194),(1988,73148314053876068786512010),(1300,4888650044669214881873247167692939),(1989,992901059820928856539830272140),(1990,4806140022499113136061270985551216323935166494),(1991,9408970014153007128714),(1310,38884361236980827858751389887093678219),(1992,5517171973079674630677467569963014),(1993,5192896092244304171735059229048928),(1290,11115339888561977633550340466024586),(1994,77379886463920598810706046),(1292,1361807191860108139130634231978),(1995,1213254387404022355829573656714),(1297,5192893616364004231037324203475078),(1996,585324555465248660895489741902076848455814),(1330,1053967671023468617),(1303,2459094054707257482),(1331,165631286688719159449190538),(1681,162609452020758475309137999),(1997,599234314271570966397924753548),(1319,596244828794892854890891919443238816235654),(1306,1039938548671344005495439810725),(1328,82422115877636825175327121956998086828),(1998,626470808192505835865304023180),(1293,958238737983005385602073206924),(1999,1138981309629801472413622435978),(1313,675191670616818599724734721220150708805770),(1682,62569475104825586351439888),(1296,626470808561472242536886280331),(2000,5132048865549301462749386349584518),(1298,348489357762556092484299581460382464991370),(2001,2477112851666075786),(1329,10061268614082845296040458998907056),(2002,40213305236932867869365710064977002575),(1309,8560147467252418851808366438719622),(1684,794697),(1535,1225019233973674001),(2004,125131423257963433938788425),(2005,77077322963120015319359561),(2006,77380587440194850219466825),(2007,5192928281103546183747336850890890),(1536,82212268724868379295588369),(2008,9938979940707056774244895514771562),(2009,84411170655673919428458231292786458748),(1537,10035537722991217713169),(1356,5664733686396137782780995106547368532968333450),(2010,71118606701987350258335831992069922954),(2011,64306576937011417536835341202430066812),(2012,9445872490258160386121),(2013,4908922541986474752248709687378058),(2014,4787230565383758891187236695924911),(2015,329427396440119204175281730377649124114571),(1691,1272630773462901619758475763741),(1381,1144052852273938505),(1378,1342000151231551060831991341195),(1415,73148646189849937750589607),(1396,8634062625327195357329),(2016,2423069656137547983),(1405,264998544556265),(2017,5172640919739774314830034128945322),(2018,1085478022860349578),(2019,1148557009375273098),(1408,1190975698453920641926475128944),(2020,1144037464546984009),(2022,60751437237389137578942476),(2023,234140190578286168851847919403691319312389),(2024,106111328395280),(1379,10913075348074228611153224753586315),(2025,163818894430291754799980732),(2026,5132068672892235239182490953400444),(2027,344405969359507311639148129191825350557872),(1374,5152331263969171667966375366352960),(1382,162609894584952868682956872),(1407,1228113899595584039184948920494),(2028,691533865022329776619068340882175092818127),(2029,2654063658350351309433622336041473064864956426),(1400,1156307331728464513186248605836),(1399,7849876893227632161579351082877068),(1372,11155944325176855223148559784820906),(1394,73448649951920802255503363582675206298),(1417,23386724915534555091412343411010478591120805593184),(1380,1144019866924687424),(2030,702640716170477645),(1398,42041906513858690788818000325960089724),(2031,1272675508035031207007505530964),(2032,5192893607296396442576013678051473),(1539,82210534757951996029968395),(1419,748661420876176801824316373306925600833612),(2034,70729576394384198949019662),(2035,4077120881246731138779173500338188),(1377,9371851292142847238160),(2036,4219246325458364705169372034957446),(2037,42041906568334702310417438876617490556),(1383,1351888860248932236383910674484),(1376,70729576831302641231626317),(1395,4442345413433079203615089668268048),(1704,927847634566717456),(1705,106111328395280),(2038,162618307137983787637391450),(2039,90724719634862494357782782846650384523),(1373,656135858109813340856654891193983552536716),(2040,84748062006554541972897411343895093407),(2041,633902378064244593024113565834),(2042,10912525697255771028707207868956811),(2043,1058466322378178637),(1409,9472511753598012954835238480224395),(2044,2441233588765139050),(2045,2423069654191267979),(2046,631422568939943167323606098079),(1416,11155924513903842437134357833547915),(2047,5192928284426948093164554010730549),(2048,295782117892175),(2049,298002147066057),(2050,138002199699594),(2051,19849836172022153601229),(1397,10993685041394657973809805325058202),(1388,1891637199902179493),(1471,783697262051991582),(1444,1139543212782379081),(1462,76473450326598463022948509),(1441,15496291948746352550053),(1465,596757828512407113141014831181),(2052,76473450434692552607629385),(2053,77078356142928725292433542),(1493,7849889271721847231569931044700256),(2054,4908922542591565040521108985618571),(1494,7849891752437407670318869872197774),(2055,2698718239776194581339530386445693421395984518),(2056,1139021506191996779741899759761),(1496,10061125064115108891194282529366185),(2057,8985726497586126487788950864085126),(2058,77078356142937523667673258),(2059,168654560734170388792221830),(2060,10324365531427136735769470321664170),(2061,7416383845733388894346),(1504,71285023887650870362980658841860309104),(1480,958242668357194388276245823661),(2062,633898449018464387176045338762),(2063,89395755330209467101727961704834613402),(2064,1332096629847163199325853565067),(2065,73148904349686428431917194),(2066,599223733993636272627694788638),(2067,2698718234458410323350756938461865246455808004),(2068,4908848264375376344820014786945034),(2069,1089981621413847195),(2070,599223734657782110776338817054),(2071,22107821762189220213618896577735863862298505756682),(2072,11318173876633496776116625592074286),(2073,84747736965587466478795111302880813194),(2074,40213710927222155793435338528267518086),(2075,11318173875726802411405653711044654),(2076,4908922547125036810032771922739335),(2077,19997360563569881751707),(2078,631424985979790538352448757898),(2079,2687539281297605270876939981815027456199458832),(2080,168654044072204040781570182),(2081,73148719882245689322905738),(2082,2854824818790879809375773150448036038130622576),(2083,5192923329343426034792476628705418),(2084,9408979026302547370122),(2085,10304095504548571519550843164000394),(2086,10912555409933035178063939736281222),(2087,2423069656137629834),(2088,89399913224187585976161610576298074188),(2089,8377234391250874873536734353776650),(2090,42374051221337418318781001212825272459),(2091,8417799210458178191858384248070154),(2092,42540468478796321106974503704282087558),(1509,18632179889533883924648),(2093,1064745104535944793847732969518),(1497,90060105654308753200425157616102113419),(2094,64306576937016254273298119726451876015),(2095,25613689481013952208317500297408976156279963047596603405844604),(2096,694253461222109857763802408859506314395774),(2097,23386869886714391840575207636451142459820076105848),(1501,8985716578347784062674493624352902),(2098,329427562857297430080036780957027248717958),(1486,1193502352937263810850384584840),(1478,17783800830818814632166),(2099,11156498990014448415265400332460042),(1474,11115953913472473899145290275201068),(2100,71118829823348270492302185489386053770),(2101,16344720569050642653318),(1498,20661443366169162932397),(2102,10993665239492406885463897517957260),(2103,4908855693224537935264187889623174),(2104,1228109667875568517417008242826),(1506,40214035517586614028559030684553928780),(1475,6066496952450760700482818402484074491787452550),(2105,84411109786159769102861007119931777162),(2106,8701752955790999243089037753409612),(2107,9335183037858303139978),(2108,2166341933496270993),(2109,20292341815771879579786),(2110,17230195801537876426890),(2111,9107401142121819408276439851737118),(2112,329427895265673759890211115635907560038410),(2113,564908942454879147415262650476385480572938),(2114,15311734417872083058826),(2115,8133845485378074825572884283473996),(2116,525436188419395421807741000642646766600238),(2117,133054531707035),(2118,1089981623292895387),(1508,9472519183354348556874141956120688),(1507,91389597323893792234492406619941486638),(2119,73147428470532448531390603),(1559,5172640919739958777763872055451823),(2120,212217489399951),(2121,77380144691309433695903878),(1549,5132048865548083810983693591593100),(2122,1094416072678406056936660615325),(2123,8965322755047401694643977932980362),(1544,4908922542591564896387776887488651),(1579,4908922542591564918914571922669707),(1562,9736106315884596826235211656732702),(1548,17043571204100),(1553,335272682126718096646320463148321114664225767708278918),(1576,321802019528346234789551723125387802629355936895058054),(2124,155355897071548801538408453),(2125,155355896967925320997568591),(1567,631422568939974689220315046033),(1552,14278928470060635660489),(1554,18853721000340604461257),(2126,1148555909930754235),(2127,77077913236396431627075718),(1542,5172613684151920483314888376443014),(2128,11318215981101942314421522258772014),(1571,17783809838018069389540),(2129,5172613683849984194331359036530827),(1582,5172640919739700446777948868288657),(1565,84748345999903074095143083423127052463),(1577,1376662472589823172451122151600),(1583,8681911251330950526169725260857484),(1584,958236925442749622158368243852),(1585,1337046577464075986277500256396),(2130,110513469382827),(2131,110513469366443),(1557,5132048853458309047455443108110475),(2132,68958611193980977030433678670364237834),(1566,9777186130542795015634411903639694),(2133,599233708812446889516140281996),(2134,8377234395181248972444873977331851),(2135,76473487328186747542151325),(2136,4908939883121991186201725942374575),(2137,1139548710676013243),(2138,1148557010046697673),(1568,577189015780671360678557336264895315902598),(1546,9736190508201230039627143581007945),(2139,77380440023869347481624582),(2140,77077913344496566579314822),(2141,8113563072449360628854499344261258),(2142,10080956807328635186271820742484044),(1563,79758182984309989920884487763364937758),(2143,599234918144126407210855424135),(2144,11034264724950889181491392371294285),(1561,128161633049492902211035302),(1586,16750697589348008263757),(2145,8397516805993605128595956003217558),(2146,1341993501069316755078553698438),(2147,15828243260732043526282),(2148,76473487400234994791456925),(2149,5132048858596760280642281817604235),(1555,5132048853458345940943590527213707),(2150,8722426558678083966292531696771118),(2151,42041744289238742103428624840318468154),(1564,8133845486889896151344382983135374),(2152,4908922542591564896389426154930315),(1578,42540468506037047707290703556473381034),(2153,64306576937016254273266589581257957551),(1587,39050251047784332319042139377969463342),(1734,212357300988679690965294561953452222816273),(1844,5172613683245484345999900756271263),(1833,2441091202613657801),(1838,5172613677804322029049389813850254),(1848,21269230148696387831227314310513664017),(1825,2423069653922037839),(1755,1053967671023468682),(1840,21595853899937209699794940045157064752932246609562179329179692),(1827,42041744289238741992712125004173754426),(1841,176913235148285622043720089810528853946790221075912109661058613292),(1835,162609931717176332010102918),(1836,22107821764914138091787986209962369420614695551004),(1828,4705989500879455981687548318720136),(1847,7416068555272606040070),(1819,5517171963104855968688714555654150),(1830,11155956704576878934874561355006118),(1845,19923388919899984568486),(1829,8620655504120420131881154944254118),(1779,673482905652448245512214405137),(1796,82210534748957992122843153),(1831,1386569921949836871003857608863),(1753,74660098639302697917415558),(1839,40213345672983338138786560998836895751),(1778,673482905652448238365321601036),(1824,282587977867275),(2156,927828394321764490),(2154,9107435814417664359536327292100795),(2234,348489357762531334287902992164711344210054),(2250,10993665241004486474661274122813579),(2258,1846861671798325992898370160688857228216115909229945447157180757229694),(2252,497703885506636057663780241542),(2256,628941247182280868030816198686),(2235,84748061484139915942736739587035979914),(2232,251449898189727510970169237851676723577622821926420484),(2260,24207214065570591976310441588237797900540653435812811273011338),(2237,694218402793138879030838521672122468745342),(2238,4908939871938099036056415859187756),(2241,82422115877641358757831141258660544684),(2245,15311887580943424495751),(2240,84577324127909632743806257979155235024),(2247,8377234400017616212095604066672670),(2243,359949038916700230871108927160578338816610880984236062),(2257,675201973269638010944152785752140780241041),(2255,10993685048346276593506851912630330),(2259,6066366239819758674718036687170795065461309578),(2251,2423074604476604603),(2261,5531254565024854303244895969211113874440683665),(2263,14909443829005503577116918137584849848200879145440897145232377803340562544),(2268,2636211139153414687824898117098978010764117577215530549278),(2269,360713954544148909349966967540404256284938887020806278),(2270,3310561564480673837025342368685232018110125664749317398662),(2271,675200310679955504831835973034548131127466),(2272,2843668997187112437278941114356037873983676420),(2273,563549807153729920209180286489729675542607),(2274,4616601382994175613441610347075950939902918735),(2275,347125901699580039480883341307128728043599),(2276,328070587612518284271222354458452350296110),(2277,89400359902666134989542238884550008974),(2278,49148456893961105187660241084848018575672407605327),(2279,198305296721112877439198231561912928150629490842299780734156668982),(2280,10912567792658121600745162822377562),(2281,623994928446003497937495777484),(2282,20144984072253167345869),(2283,104496968536934558533959352815636103733230640648672257045978288127716649943050),(2284,5375113921552095188724469416805380442939457632),(2287,5665015442022967425187510170292330444574425160),(2291,42540427911504860465551655717265072186),(2292,13252215800404548039783092652553546684452889212752066475024419384189206552),(2293,40047780601109489445852896148918992975),(2294,40047780601109489335158906612048035919),(2295,577189015780656503886744165238972462710824),(2296,7849926416270292174328450348154959),(2297,42207147255357556156356531501038043215),(2298,2854830263308527425501612022312765624427167788),(2299,11450794586027865979793497409806084624532143147073076933558276),(2300,9445651810022490497028),(2301,343040851497862706209166407176129813626926),(2302,84743457354876966195719677872904200330),(2303,381671338019991053092438456588111346958145118231969816),(2304,381671338019991053425090268891509896270495480740790318),(2305,2843689418781871961169272988615060517402394682),(2306,129666223431744134097215624),(2307,2609486672936493126362415295580007271491797016),(2308,97096521026458844284097107212039349011087356640619131380844314634),(2309,23112604132411692265735430080173270705864454914094),(2310,2843685335393468909907409012197426941995991098),(2311,166236746019980867492487344),(2312,38884340952095645179085216716920782888),(2313,21376970576559745608111889895347446124339961987088),(2314,96272965131646810262646826286616121484411004937831978497118240784),(2315,735075381186349264122364903323471526846474),(2352,23386814119876478580166707335397096165560002609204),(642,1990721),(404,133601334272127),(680,133600394600478),(2336,41875610807233090432120037621111169050),(968,23021360655208812365849972604544938536472867495952)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 95773598221537057 96585262277002706 260866969940984430 35961587319376454) (.w4 90430139331707082 95776566080513434 76211744541154551 91832274299718158)) (.seq (.w4 237782233691914254 21322964481412534 35257453318569986 47360155638896042) (.w4 260859986558125510 231167868039790794 120405081059953534 53270717814344210))) (.seq (.seq (.w4 121675012645652602 122095369685371006 117450032024587654 213572929003392270) (.w4 126744444186990318 52427439658305974 71018429255966 29494530601457394)) (.seq (.w4 144754461841099230 120403972910679870 53270717801629826 150667004147074450) (.w4 90430139246120334 95774684848268698 92398866290772458 135324580861413502)))) (.seq (.seq (.seq (.w4 53279475295522198 154185372455733578 121671284707629918 71286665796749890) (.w4 10913363966626614 124204619596762378 126744444295124918 90145120898060574)) (.seq (.w4 119139822348572311 12880561986013162 20202381742244298 203438940834040570) (.w4 37508947976192726 8234377996605838 73175541946862 6270100432817018))) (.seq (.seq (.w4 96620548590609542 87188456844498218 76634334925098390 244251442274436586) (.w4 117730622122171230 124204422028135918 90430139331710414 52427439658307090)) (.seq (.w4 150661845749928222 76495242355746202 90147878267029935 228628949652280974) (.seq (.w4 56649968091201970 55806127359591826 121812022226519458 117589755811404638) (.w4 206538781889990086 154181786426739210 204672228805117522 71708479846418994)))))) (.seq (.seq (.seq (.seq (.w4 83672180005208686 246506416218506642 90430139246120334 338689363561744962) (.w4 70159525648695919 50738018592558494 121812022199260254 90039554947226462)) (.seq (.w4 103374414660704213 178248459310140154 71286439196427898 21892829223523990) (.w4 7107253923156282 39343255707911210 76631813702750894 244251442271290858))) (.seq (.seq (.w4 183452864458853762 125474993617440142 213572933298490638 87472216715106030) (.w4 52427439658305106 338689363561746718 87189208485660478 44685164194335151)) (.seq (.w4 37233052374342126 65234486585000894 124063684515007886 206538781890121162) (.w4 154181786426739210 144751657203208210 201714340657956990 100982302636966574)))) (.seq (.seq (.seq (.w4 147143653350508154 137715517202961834 89438847885969734 137854837445169794) (.w4 328551668785153478 329120837875469082 122656455671880414 76634334895344990)) (.seq (.w4 76351713126057726 121675012645652810 122095369685370594 213573736571276678) (.w4 126744444186990318 29909540297969950 90743418413584614 122373610584475973))) (.seq (.seq (.w4 50175468272160158 150667004063193886 140776880834940302 10915099197637630) (.w4 157839878567297202 127582418081091178 99436625471411906 187957718293089066)) (.seq (.w4 189507969606943166 328551668731151486 241999320566797986 76634334896131454) (.seq (.w4 244251442267620842 121671284707629918 213572963364179426 56931138124320274) (.w4 90430139242454730 95774195282281298 125090778699073150 43558688585613733))))))) (.seq (.seq (.seq (.seq (.seq (.w4 88599387869872506 61723690181266262 138418345809612618 95354263351004046) (.w4 66359334531694902 62982364762278690 244251442273781226 183452864464620930)) (.seq (.w4 51300629242645902 125474993748772270 277324958199909866 76495469956107538) (.w4 121108300338628222 150661850049085618 206538781863513570 154181786426739210))) (.seq (.seq (.w4 102819174226759023 120966592322145938 122656434173189542 50737567572364706) (.w4 246505428262261854 90430139331711162 56933019294442906 125048026581373158)) (.seq (.w4 267059823137426799 70583597883395458 154183517030385202 150667004033043854) (.w4 75228072506074619 150942539076146182 181344258898601466 122797201737062938)))) (.seq (.seq (.seq (.w4 50175386423461354 50738018591513374 246505428262261854 90430139331711162) (.w4 56933019294442906 120966639419068646 224795426219428754 37226493960591710)) (.seq (.w4 168393716929725374 54399181842221910 80014560113003266 127580141780276142) (.w4 100281050414908870 121530001730767102 122797197472632186 53271478037450078))) (.seq (.seq (.w4 50175446556674198 50458102688324382 51300899767518614 154181786356090286) (.w4 117589755811404638 87471108721675750 95774195282281298 125055594326984318)) (.seq (.w4 89439191408741743 52987713841856514 135462635022129634 137855430127061698) (.seq (.w4 166848422195562890 125048950014153478 152216056973821566 76635305587443838) (.w4 50175468031509994 122094369140316958 206538781883960706 154181786426739210)))))) (.seq (.seq (.seq (.seq (.w4 16503805987326390 91833962127755758 135323302100274730 122656455672795782) (.w4 83670887155697794 150667004147074450 58479095847128462 126740625878354406)) (.seq (.w4 206536870604116254 102775169315834378 16960484620969466 14995657245392898) (.w4 150667004033305062 56933019294439350 76493653297662658 206535857159866858))) (.seq (.seq (.w4 233169756873361930 104075705639570069 33849391071044758 277324133701847842) (.w4 244251442274437430 121671284707629918 96897951940152594 95774195226841282)) (.seq (.w4 338687525435938742 64495912341147154 183598425199415430 127443660580524962) (.w4 104218547595183438 65799193345199474 152209193700889590 122515718200429250)))) (.seq (.seq (.seq (.w4 75930213662657886 80293097240855998 244251442273781998 50737756545551746) (.w4 121812022199260254 90430139273124702 58478760812677558 148831862179472794)) (.seq (.w4 162768302080329386 79591664725988694 177403299988441310 181767953092907026) (.w4 122374950676006354 126736902252334490 53270717813688450 50175446556674198))) (.seq (.seq (.w4 61996841566280478 122094476455773602 206536862153510278 338686550367472138) (.w4 97186582344533731 338687525435938742 97217145381785106 145314521410243269)) (.seq (.w4 77481079149366826 120404664465951434 50175468031510658 50458102688324382) (.seq (.w4 150667004164375958 126736867972814774 58479349218349342 74629020032247194) (.w4 75797408949536650 265222715400590434 179017046 0))))))))
def a25 : List (Nat × Nat) := [(1445,483248153753634309249858253169432836956185),(639,1094478076094832794),(979,1139544312226783356),(543,1094506660578197631),(571,8966198589846014910576),(440,77380218442230541021282350),(690,40379215302918851383108553084846874671),(1365,3147082313146528559300533287765624496856001345272429497310265078520725029363670292405987183349272386344001333796059143824017427420652809728783785995)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 79732402274636305 313918861261604314 183175087458813382 89298849132513766) (.seq (.w4 80432945666000610 122374950647432830 120404668761181594 51723344176810538) (.w4 82967199736333802 121675012645652810 122095369685370962 51159642596380038))) (.seq (.w4 262828795001374202 126740626017164126 56931138062192926 76493653297662626) (.seq (.w4 53877609591019246 215827146782480705 328973928422768874 80856588403671350) (.w4 83530050917435954 103517119304240906 48204052203899770 150942599182224058)))) (.seq (.seq (.w4 122656455646972490 244251442274437654 121671284707629918 206538781889989902) (.seq (.w4 154181786426739210 332356222755768994 74335147464634 38637377819446010) (.w4 10914489228132790 6265629397421330 126740411327381550 152070015206359834))) (.seq (.w4 154185372455733578 121671284707629918 102499415004358042 29913891088041926) (.seq (.w4 82828657026467754 95069953719735474 122515718183656114 70582382407781790) (.w4 92538766410582098 83673077635812002 183313630384555410 150949106046797950))))) (.seq (.seq (.seq (.w4 121677894606198510 183452864458851922 246505428262261022 44834709487456442) (.seq (.w4 173881920829849818 89720726583052190 13018735239693510 337701808778576106) (.w4 70019041498040398 14995717288168290 186411448455988050 122797201735878266))) (.seq (.w4 117729196145051666 125330553863343370 55804151695870534 213569188060528818) (.seq (.w4 150943904782159378 82966207619995374 50175468098358142 183313338212621086) (.w4 154183517030385790 91557258923806094 154004529730102682 34698313000098178)))) (.seq (.seq (.w4 38639026885952446 95068506467795382 6262867649956150 126740626017422010) (.seq (.w4 152070015316069026 121675012645652810 117449022593371590 76496419209156334) (.w4 122094476455773602 338687559832898950 154006604143202490 34698313000098178))) (.seq (.w4 124066639481209790 206535848421166538 7636038777113098 35255073852035918) (.seq (.w4 117449026985335358 214807561286520262 227502620261291322 228347616386548782) (.w4 8233540369057034 27937420083265666 213572087080091694 103518966211612178)))))) (.seq (.seq (.seq (.seq (.w4 117449022593371590 117490954327627502 26953730889424257 88174405183145410) (.seq (.w4 92678262550760714 55804142950355138 95773598221535754 244251442274439394) (.w4 50738199037545858 121812022199260254 150669817208445790 77618496740820563))) (.seq (.w4 76493636058686874 77656507015562694 101825366037694329 43000218458590006) (.seq (.w4 96620896434716674 103374586491898014 80723229767177922 183313737584281030) (.w4 95774195226317026 76634356400065942 53554331784250786 83670955888543210)))) (.seq (.seq (.w4 121671284794787218 126742129162257818 206536862153511198 200165429653342730) (.seq (.w4 122797193217377930 154185372455733122 121671284707629918 13722500166223747) (.w4 98868521509257614 101830511408514226 124204619604102554 166284492967054798))) (.seq (.w4 183452864485331714 246505428262261022 206533799835799738 89863555952478730) (.seq (.w4 10907303528929599 87929566340254146 98868521521189093 95069953838878654) (.w4 89862190049200578 76634644247676802 121675012645651946 125189584454094098))))) (.seq (.seq (.seq (.w4 92255010690371050 103235708776285550 50738435249476214 121812022199260254) (.seq (.w4 50320977294072670 87478684935853806 42995747233792162 98874341277991075) (.w4 42995476814959074 244251442246125698 48909092602973570 166284492995627902))) (.seq (.w4 183452864485331714 246505428262261022 206533799835799738 92291277626608138) (.seq (.w4 102530015513352629 241299068967920966 124062073902275854 126740625992650186) (.w4 50738435244886902 246505428262261854 171211859866225534 206533799835799738)))) (.seq (.seq (.w4 124379424971622922 13309977012013901 19499394202930018 98872730705664714) (.seq (.w4 58341944742318014 131383056340158962 70766042221118 121952738114735566) (.w4 53552953043258778 121675012645651946 51159642596378266 117590000593870126))) (.seq (.w4 103234815525588458 183452864485331574 96623808504597902 156010664838760934) (.seq (.w4 240032384311955742 338687525435934102 100946659770829238 87893303835821954) (.w4 6304022468334 0 0 0)))))))
def a26 : List (Nat × Nat) := [(239,18964347352310247317533),(357,16308641919),(480,1094475876668907668),(624,84627500849890621607092249),(627,8965896828330015924255),(1467,46527909035136795408548904683872428057)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 34).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 49 then (if page < 24 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x28065008a00940027fe4ff89fe93fc27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec27d64fa89f493e827ce40c4817902d1f8e356c6768a86150029b05318a5c147428c44ea08eb116c221c3c607820eec1a7c2e885c20b6215b02a0053f0a7814e829c85380a1404b006a00ce else (if page < 2 then 0x28865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a029404 else 0x2908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a229444)) else (if page < 4 then 0x298c5314a6214c329845304a6014bf297a52f0a5d94ba297252e0a5b94b6296a52d0a5994b2296252c0a5794ae295a52b0a5594aa295252a0a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e291a5230a45948a29125220a439486 else (if page < 5 then 0x2a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7 else 0x2a9a552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054d8a9a95332a6454c4a98152f2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8915112a20543ca87150d2a18542ca849508))) else (if page < 9 then (if page < 7 then 0x2b3e5678ace959c2b365668acc15972b2c5654aca15922b1e5638ac6958c2b145620ac395862b0a5600abf957e2afa55ecabd15782aee55d8aba95722ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac0557caaf155d2ab65568aac95582aae5558aaa15532aa45544aa8154f else (if page < 8 then 0x2bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b825700adf95be2b7a56f0add95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a0 else 0x2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0d961a2c325860b0b16152c285848b0896102c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f22be057bcaf715eb2bd457a4af415e72bcc5794af215e3)) else (if page < 10 then 0x2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b else (if page < 11 then 0x2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a70b4d969a2d305a5cb4b16952d285a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cdc59b4b36166b else 0x2de65bc8b7896f02dde5bb8b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc25b80b6f96de2dba5b70b6d96da2db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd2d985b2cb6516c92d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x2e745ce4b9b97362e6a5cd0b9997322e625cc0b97972d2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2a5c4cb8917112e205c3cb87170d2e185c2cb8517092e105c1cb8317052e085c0cb8117012e005bfcb7f16fd2df85becb7d16f92df05bdcb7b16f5 else (if page < 14 then 0x2f065e08bc097802efe5df4bbe177b2ef45de4bbc17762eea5dd0bb997722ee25dc0bb7976c2ed65da8bb497682ece5d98bb297642ec65d88bb0975f2ebc5d74bae175b2eb45d64bab97562eaa5d50ba917512e9e5d38ba6974c2e965d28ba497472e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b else 0x2f945f24be417c62f8a5f10be197c22f825f00bdf97bd2f785eecbdd17b92f705edcbdb17b52f685eccbd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce179b2f345e64bcc17972f2c5e54bca17922f1e5e38bc6978c2f165e28bc497882f0e5e18bc29784)) else (if page < 16 then 0x30146024c041807300c6014c02180330046004c0017ff2ffc5ff4bfe17fb2ff45fe4bfc17f72fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb else (if page < 17 then 0x30966128c249848308e6118c22984430866108c209840307e60f8c1e983c307660e8c1c9838306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820303c6074c0e181b30346064c0c1817302c6054c0a181330246044c08180f301c6034c06180b else 0x3118622cc4518893110621cc4318853108620cc411881310061fcc3e987c30f661e8c3c987830ee61d8c3a987430e661c8c38987030de61b8c36986c30d661a8c34986830ce6198c32986430c66188c30986030be6178c2e985c30b66168c2c985830ae6158c2a985430a66148c289850309e6138c26984c))) else (if page < 21 then (if page < 19 then 0x31a0633cc6718cd3198632cc6518c931906318c6298c431866308c6098c0317e62f8c5e98bc317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313c6274c4e189b31346260c4b9896312a624cc4918913120623cc47188d else (if page < 20 then 0x32266448c889910321e6438c86990c32166428c849908320c6414c82190332046404c8018ff31fa63f0c7d98fa31f263e0c7b98f631ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d531a8634cc6918d1 else 0x32aa6550ca9995232a26540ca7994e3298652cca519493290651cca319453288650cca11941328064fcc9f193d327864ecc9d1939327064dcc9b1935326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8a9914)) else (if page < 22 then 0x33366668ccc9998332e6658cca999433266648cc89990331e6638cc6998c33166628cc49988330e6618cc2998433066608cc0998032fe65f8cbe197b32f465e4cbc197532e865cccb9197032de65b8cb6996c32d665a8cb4996832ce6598cb2996432c46580caf995e32ba6570cad995a32b26560cab9956 else (if page < 23 then 0x33ce6798cf299e433c66788cf099df33ba6770ced99da33b26760ceb99d633aa6750ce999d233a26740ce699cb33946724ce419c7338c6714ce199c2337e66f8cde99bb337466e4cdc19b7336c66d4cda19b3336466c4cd819af335c66b4cd599aa335266a0cd399a6334a6690cd199a233426678cce999c else 0x345868acd151a29344e6898d129a2434466888d109a20343e6878d0e9a1c34366868d0c9a18342e6858d0a9a1434266848d089a10341e6838d069a0c34166828d041a07340c6814d021a0334046804d0019ff33fc67eccfd19f933ee67d8cfa99f433e667c8cf899f033de67b8cf699ec33d667a8cf499e8))))) else (if page < 36 then (if page < 30 then (if page < 27 then (if page < 25 then 0x34ea69d0d399a7234e069bcd371a6d34d869acd351a6934ce6998d329a6434c66988d309a6034be6978d2e9a5c34b66968d2c9a5834ae6958d2a9a5434a66948d289a50349e6938d269a4c34966928d249a47348c6914d219a42348068fcd1f1a3b347068dcd1b1a35346868ccd191a31346068bcd171a2d else (if page < 26 then 0x35786aecd5d1ab935706adcd5b1ab435666ac8d589ab0355e6ab8d569aac35566aa8d549aa8354e6a98d529aa435466a88d509aa0353e6a78d4e1a9b35326a60d4b9a96352a6a50d499a9235226a40d479a8e35186a2cd451a8935106a1cd431a8535086a0cd411a81350069f8d3e9a7c34f469e0d3b9a76 else 0x36046c04d801aff35f86becd7d1af935f06bdcd7b1af535e86bccd791af135e06bbcd771aed35d86bacd751ae935d06b9cd731ae535c86b8cd711ae135be6b78d6e9adc35b66b68d6c9ad835ae6b58d6a9ad435a66b48d689ad0359e6b38d669acc35966b28d639ac6358a6b10d619ac235826afcd5f1abd)) else (if page < 28 then 0x368c6d14da21b4336846d04d9f9b3e367a6cf0d9d9b3a36726ce0d9b9b36366a6cd0d999b3236626cc0d971b2d36566ca8d949b28364e6c98d929b2436466c88d909b20363e6c78d8e9b1c36366c68d8c9b18362e6c58d8a9b1436266c48d889b10361e6c38d869b0c36166c28d849b07360c6c14d821b03 else (if page < 29 then 0x371c6e34dc61b8a37106e1cdc31b8537086e0cdc11b8036fe6df8dbe9b7c36f66de8dbc9b7836ee6dd8dba9b7436e46dc4db81b6f36dc6db4db61b6a36d26da0db39b6636c86d8cdb11b6036be6d78dae9b5c36b66d68dac9b5836ae6d58daa9b5436a66d48da89b50369e6d38da69b4c36966d24da41b47 else 0x37ac6f54de99bd237a26f40de79bce379a6f30de59bca37926f20de39bc6378a6f10de19bc237826f00ddf9bbe37786eecddd1bb9376e6ed8dda9bb437666ec8dd89baf375c6eb4dd59baa37526ea0dd39ba6374a6e90dd19ba237426e80dcf9b9e373a6e70dcd9b9a37326e60dcb9b9437266e48dc81b8f))) else (if page < 33 then (if page < 31 then 0x383c7074e0e1c1b38347064e0c1c17382c7054e0a1c1338227040e079c0e381a7030e059c0a38127020e039c06380a7010e019c0238026ff8dfe1bfb37f46fe4dfc1bf537e86fccdf91bf137e06fbcdf71bed37d86facdf51be837cc6f94df21be337c46f84df01bdf37bc6f74dee1bdb37b46f64dec1bd7 else (if page < 32 then 0x38c27180e2f9c5e38ba7170e2d9c5a38b27160e2b9c5638a8714ce291c5138a0713ce271c4d3898712ce251c493890711ce231c453888710ce211c41388070fce1f1c3c387670e8e1c9c38386e70d8e1a9c34386670c8e189c2f385c70b4e161c2b385470a4e141c27384c7094e121c2338447084e101c1f else 0x39467288e509ca0393e7274e4e1c9b39347264e4c1c97392c7254e4a1c9339247244e481c8f391c7234e461c8b39147224e441c87390c7214e419c8239027200e3f9c7e38fa71f0e3d9c7a38f271e0e3b9c7638ea71d0e399c7238e271c0e379c6e38da71b0e359c6a38d271a0e339c6638ca7190e319c62)) else (if page < 34 then 0x39dc73b4e761ceb39d473a4e741ce739cc7394e719ce239c27380e6f9cde39ba7370e6d9cda39b27360e6b9cd639aa7350e699cd239a27340e679cce399a7330e659cca39927320e639cc6398a730ce611cc1398072fce5d1cb7396c72d4e5a1cb3396272c0e579cae395a72ace551ca9394e7298e529ca4 else (if page < 35 then 0x3a7274e0e9b9d363a6a74d0e999d323a6274c0e979d2e3a5a74b0e959d2a3a5274a0e939d263a4a7490e919d223a42747ce8f1d1d3a38746ce8d1d173a2c7450e899d123a227440e879d0e3a1a742ce851d083a0c7408e801cff39fc73f4e7e1cfb39f473e4e7c1cf739ec73d4e7a1cf339e473c4e781cef else 0x3afa75f0ebd9d7a3af275e0ebb9d763aea75d0eb99d723ae275c0eb79d6e3ada75b0eb59d6a3ad275a0eb39d663aca7590eb19d623ac27580eaf9d5d3ab8756ceac9d573aaa7550ea99d523aa27540ea79d4e3a9a7530ea59d4a3a927520ea39d463a8a7510ea19d423a827500e9f9d3e3a7a74f0e9d9d3a)))) else (if page < 42 then (if page < 39 then (if page < 37 then 0x3b847700edf9dbe3b7a76f0edd9dba3b7276e0edb9db63b6a76d0ed99db23b6276c0ed71dad3b5676a8ed49da83b4e7698ed29da43b467688ed09da03b3e7678ece1d9b3b327660ecb9d963b2a7650ec99d923b227640ec79d8e3b1a7630ec59d8a3b127620ec39d863b0a7610ec19d823b027600ebf9d7e else (if page < 38 then 0x3c08780cf011e013c0077fceff1dfd3bf877ecefd1df93bf077dcefb1df53be877ccef91df13be077bcef71ded3bd877acef51de93bd0779cef31de53bc8778cef11de13bbe7778eee9ddc3bb67768eec9dd83bae7758eea9dd43ba67748ee89dd03b9e7738ee69dcb3b947724ee41dc73b8c7714ee21dc3 else 0x3c947924f241e473c8c7914f219e423c827900f1f9e3e3c7a78f0f1d9e3a3c7278e0f1b9e353c6878ccf191e313c6078bcf171e2d3c5678a8f149e283c4e7898f119e223c427880f0f9e1e3c3a7870f0d9e1a3c327860f0b9e163c2a7850f099e123c227840f079e0e3c1a7830f059e0a3c10781cf031e05)) else (if page < 40 then 0x3d1e7a38f469e8c3d167a28f449e883d0e7a18f429e813d0079fcf3f1e7c3cf479e4f3c1e773cec79d4f3a1e733ce479c4f381e6f3cdc79b4f361e6b3cd479a4f341e673ccc7994f321e633cc47984f301e5f3cbc7974f2e1e5b3cb47964f2c1e573cac7954f2a1e533ca47944f281e4f3c9c7934f261e4b else (if page < 41 then 0x3db07b58f6a9ed33da47b44f681ecf3d9c7b34f661ecb3d947b24f641ec73d8c7b14f621ec33d847b04f601ebf3d7c7af4f5e1ebb3d747ae4f5c1eb53d687ac8f589eb03d5e7ab4f559eaa3d527aa0f531ea53d487a8cf511ea13d407a7cf4f1e9d3d367a68f4c9e983d2e7a58f4a9e943d267a48f489e90 else 0x3e4c7c94f921f233e447c80f8f1f1c3e367c68f8c9f183e2e7c58f8a9f143e247c44f881f0e3e1a7c30f859f0a3e127c20f839f063e0a7c10f819f023e027c00f7f9efe3dfa7bf0f7d9efa3df27be0f7b9ef53de87bc0f779eee3dda7bb0f759ee93dc87b8cf711ee13dc07b7cf6f1edd3db87b6cf6d1ed9))) else (if page < 45 then (if page < 43 then 0x3eea7dd0fb99f723ee27dbcfb71f6d3ed87dacfb51f693ed07d9cfb31f653ec87d88fb09f603ebe7d78fae9f5c3eb47d64fac1f573eac7d54faa1f533ea47d44fa79f4e3e9a7d30fa59f4a3e907d10fa19f423e807cfcf9f1f3d3e787ce8f9c9f373e6c7cd4f9a1f323e627cc0f979f2d3e567ca8f949f28 else (if page < 44 then 0x3f7e7ef8fde1fbb3f747ee4fda9fb43f647ec4fd81faf3f5c7eb4fd61fab3f547ea4fd41fa73f4c7e94fd21fa13f407e7cfcf1f9d3f387e6cfcc9f973f2c7e50fc99f923f227e40fc79f8e3f1a7e30fc59f8a3f127e20fc39f863f0a7e10fc19f823f027e00fbf9f7e3efa7df0fbd9f7a3ef27de0fbb9f76 else 0x40007ffcfff1ffd3ff87fecffd1ff93ff07fdcffb1ff53fe87fccff91ff13fe07fbcff71fed3fd87facff51fe93fd07f9cff31fe53fc87f8cff11fe13fc07f7cfef1fdd3fb87f6cfed1fd93fb07f5cfeb1fd53fa87f4cfe91fd13fa07f3cfe71fcd3f987f2cfe51fc93f907f1cfe31fc53f867f08fe09fc0)) else (if page < 47 then (if page < 46 then 0x4082810101fa03e407a80f101da03a407280e101ba036406a80d1019a032406280bd017202d405880ad01520294050809d01320254048808d01120214040807d00f201d4038806d00d20194030805d00b20154028804d00920114020803d007200d4018802d00520094010801d00320054008800d0012001 else 0x410c8215041a0824102820103fa07e40fa81f103da07a40f281e103ba07640ea81d1039207140e081bd037206d40d881ad035206840ce8199032a06340c4818502fa05e40ba817102da05a40b2816102ba05640aa8151029a05240a28141027a04e409a8131025a04a40928121023a046408a8111021a042) else (if page < 48 then 0x41928321063a0c6418a8311061a0c24182830105fa0be417a82f105da0ba417282e105ba0b6416a82d1059a0b2416282c1057a0ae415a82b1055a0a94150829d05320a54148828d05120a14140827d04f209d4138826d04d20994130825d04b209541248245048208f411c8235046208b411482250442087 else 0x421a843108521094210841d08321054208840d0812101420083fd07f20fd41f883ed07d20f941f083dd07b20f441e683c9078a0f041de83b9076a0ec41d683a9074a0e841ce8399072a0e341c4838507020df41bc837506e20db41b4836506c20d741ac835506a20d341a48345067a0ce419a8331065a0ca)))))) else (if page < 73 then (if page < 61 then (if page < 55 then (if page < 52 then (if page < 50 then 0x42a285410a7a14e429a85310a5a14a429285210a3a146428a85110a1a1424282850109fa13e427a84f109ca138426e84d909aa134426684c9098a130425e84b9096a12c425684a9094a128424e8499092a12442448485090211f423c847508da11a4232846108ba116422a8451089a11242228441087a10e else (if page < 51 then 0x432886450c8218f431c86350c6218b431486250c42187430c86150c22183430486050c0217f42fc85f50be217b42f485e50bc217742ec85d50ba217342e485c50b8216f42dc85b50b6216b42d485a50b4216742cc85950b2216342c285810afa15e42ba85710ada15a42b285610aba15642aa85510a9a152 else 0x43c0877d0ef21dd43b8876d0ed21d943b0875d0eb21d543a8874d0e921d0439c87350e621cb439487210e3a1c6438a87110e1a1c2438287010dfa1be437a86f10dda1ba437286dd0db21b5436886cd0d8a1b0435c86b50d5a1a94350869d0d2a1a4434686890d0a1a0433e86790ce219a433286610cba195)) else (if page < 53 then 0x44448885110221f443c887510e221b4434886510c2217442c885510a221344248845108220f441c8835106220b441488251042207440c881510222034404880510021ff43fc87f50fe21fb43f487e50fc21f643ea87cd0f921f143e087bd0f721ed43d887ad0f521e943d0879d0f321e543c8878d0f121e1 else (if page < 54 then 0x44d0899d133226544c68989130a26044be897912e225a44b2896112ba25644aa8951129a25244a0893d127224d4498892d12522494490891d12322454488890d1212241448088fd11f223d447888ed11d2239447088dd11b2235446888cd1192231446088bd117222d445888ad1152229445088951122223 else 0x455c8ab515622ab45548aa5153a2a6454a8a91151a2a245428a8114fa29e453a8a7114da29a45328a6114ba296452a8a51149a29245228a41147a28e451a8a31145a28945108a1d143228445068a09140a28044fe89f913ea27c44f689e913ca27844ee89d913aa27444e489c1137a26e44da89b1135a26a))) else (if page < 58 then (if page < 56 then 0x45e48bc1177a2ee45da8ba9174a2e845ce8b99172a2e445c68b89170a2e045be8b7916ea2dc45b68b6916ca2d845ae8b5916aa2d445a68b49168a2d0459e8b39166a2cc45968b29164a2c8458e8b19162a2c445868b09160a2c0457e8af915ea2bc45768ae915c22b7456c8ad515a22b345648ac515822af else (if page < 57 then 0x466e8cd919aa33446668cc9198a330465e8cb9196a32c46568ca9194a328464e8c99192a32446468c89190a320463e8c7918ea31c46368c6918ca318462e8c5918aa31446248c45188230f461c8c35185a30946108c1d183230546088c0d181230146008bf917ea2fc45f48be517c22f745ec8bd517a22f3 else 0x46f08ddd1bb237446e68dc91b8a37046de8db91b6a36c46d68da91b4a36846ce8d991b2a36446c68d891b0a36046be8d791aea35c46b68d691aca35846ae8d591aaa35446a68d491a8a350469e8d391a6a34c46968d291a4a348468e8d191a2a34446868d091a0a340467e8cf919ea33c46768ce919ca338)) else (if page < 59 then 0x47868f091e0a3c0477e8ef91dea3bc47748ee51dc23b7476c8ed51da23b347648ec11d7a3ae475a8eb11d5a3aa47528ea11d3a3a6474a8e911d1a3a2473e8e6d1cca397472c8e551ca239347248e451c7238d47188e2d1c5238947108e1d1c3238547088e0d1c1238147008dfd1bf237d46f88ded1bd2379 else (if page < 60 then 0x481c9035206240b481490252042407480c901520224034804900520023ff47fa8ff11fda3fa47f28fe11fba3f647ea8fd11f9a3f247e28fc11f6a3ec47d68fa91f4a3e847ce8f991f2a3e447c68f891f0a3e047be8f791eea3dc47b48f651eba3d447a68f491e8a3d0479e8f391e6a3ca47928f1d1e323c5 else 0x48e091b9234246748cc9195230a45b48b2916122aa45348a49145228244f489091152222442488090f521e243a487290e121ba436486890cd2192431486090bd217242c485690a9214a428484e9095212242348449085210241f483c907520e241b4834906520c2417482c905520a241348249045208240f)))) else (if page < 67 then (if page < 64 then (if page < 62 then 0x4a5694a9294a5264a48948528d25194a30945128725094a109409280a50049fa93e927ca4f749da93b127524e749ba936d26ca4d649a8934d26924cd4992931d26024be497a92e925a24b0495e92a9254a4a6494a9289250a4a0493e927924ea49c49369265249a4914920922d242a4844904920123d2479 else (if page < 63 then 0x4bce97992f2a5e44bc697892f0a5e04bbe97792eea5dc4bb697692eca5d84bae97592eaa5d44ba697492e8a5d04b9e97392e6a5cb4b9497252e425c74b8a97092e0a5bf4b7c96d52d8a5af4b5496952d1a59a4b2a96212c3a57e4af695e52baa5734ae095bd2aaa5494a8c95112a1a5424a6694c5298252c else 0x4c4e9899312a6244c469889310a6204c3e987930ea61c4c36986930ca6184c2e985930aa6144c269849308a6104c1e9839306a60c4c169829304a6084c0e9819302a6044c069809300a6004bfe97f92fea5fc4bf697e92fca5f84bee97d92faa5f44be697c92f8a5f04bde97b92f6a5ec4bd697a92f4a5e8)) else (if page < 65 then 0x4cce9999332a6644cc69989330a6604cbe997932ea65c4cb6996932ca6584cae995932aa6544ca69949328a6504c9e9939326a64c4c969929324a6484c8e9919322a6444c869909320a6404c7e98f931ea63c4c7698e931ca6384c6e98d931aa6344c6698c9318a6304c5e98b9316a62c4c5698a9314a628 else (if page < 66 then 0x4d4e9a99352a6a44d469a89350a6a04d3e9a7934ea69c4d369a6934ca6984d2e9a5934aa6944d269a49348a6904d1e9a39346a68c4d169a29344a6884d0e9a19342a6844d069a09340a6804cfe99f933ea67c4cf699e933ca6784cee99d933aa6744ce699c9338a6704cde99b9336a66c4cd699a9334a668 else 0x4dd69ba9374a6e84dce9b9937226e34dc49b8537026df4dbc9b7536e26db4db49b6536c26d74dac9b55369a6d24da29b41367a6ce4d989b2d364a6c84d8e9b19362a6c44d869b09360a6c04d7e9af935ea6bc4d769ae935ca6b84d6e9ad935aa6b44d669ac9358a6b04d5e9ab9356a6ac4d569aa9354a6a8))) else (if page < 70 then (if page < 68 then 0x4e5a9cb1395a72a4e529ca1393a7264e4a9c91391a7224e429c8138fa71e4e3a9c7138da71a4e309c5d38b27154e289c4d38927114e209c3d387270d4e189c2d38527094e109c1d38327054e089c0d38127014e009bfd37f26fc4df69be937ca6f84dee9bd937aa6f44de69bc9378a6f04dde9bb9376a6ec else (if page < 69 then 0x4eda9db13b5a76a4ed29da13b3a7664eca9d913b1a7624ec29d813afa75e4eba9d713ada75a4eb29d613aba7564eaa9d513a9a7524ea29d413a7a74e4e9a9d313a5a74a4e929d213a3a7464e8a9d113a1a7424e829d0139fa73e4e7a9cf139da73a4e729ce139ba7364e6a9cd1399a7324e629cc1397a72e else 0x4f6e9ed53da27b34f649ec53d827af4f5c9eb13d5a7aa4f529e9d3d327a54f489e8d3d127a14f3e9e753ce279b4f329e613cba7954f289e4d3c927904f1e9e393c6a78c4f169e293c4a7874f0a9e113c1a7824f029e013bfa77e4efa9df13bda77a4ef29de13bba7764eea9dd13b9a7724ee29dc13b7a76e)) else (if page < 71 then 0x5008a00d401280150009ffd3fe27fb4ff49fe13fba7f54fe89fcd3f927f04fde9fb93f627eb4fd49fa53f427e74fca9f913f1a7e24fc29f7d3ef27dc4fb69f693eca7d84fae9f593eaa7d44fa69f493e827cf4f9c9f353e627ca4f929f213e327c54f889f0d3e127c14f809efd3df27bd4f789ee93dca7b8 else (if page < 72 then 0x50aca155429a85250a2a139426a84b508ea119421a8415080a0f541e283b5074a0e141ba836506aa0d1419a8325062a0c1417a82e505aa0b1415a82a5052a0a141328255048a089410a820503ca07540e281b5034a06540c2817502ca05540a28135024a045408280f501ca035406280b5014a0214032805 else 0x5146a289450a8a0513ea27944ba8945126a249448a890511ea239446a88c5116a229444a888510ea21544228835104a205440287e50faa1ed43d287950eea1d943aa87450e6a1c9438a87050dea1b9436a86c50d6a1a9434a86850cea199432a86450c6a189430a85f50bca17542e285b50b4a16542c2857))))) else (if page < 85 then (if page < 79 then (if page < 76 then (if page < 74 then 0x51e6a3c9478a8f051dea3b9476a8ec51d6a3a9474a8e851cea399472a8e451c6a389470a8e051bea37946ea8dc51b6a36946ca8d851aea35946aa8d451a6a349468a8cf519aa32546428c7518ca31546228c35184a30545fa8be517aa2f145da8ba5172a2e145b28b55166a2b9456a8a8514ea299452a8a4 else (if page < 75 then 0x527ca4f549e293b5274a4e549c2937526ca4d549a29335264a4c5498292f525ca4b5496292b5254a4a54942927524ca49549229235244a485490291f523ca47548e291b5234a46548c29175228a44d4892911521ea439486a90b5214a419482a9035204a40147fa8fe51faa3f147d28f951f0a3dd47aa8f4 else 0x52fca5f54be297b52f4a5e54bc297752eca5d54ba297352e4a5c54b8296f52dca5b54b6296b52d4a5a54b4296752cca5954b2296352c4a5854b0295f52bca5754ae295b52b4a5654ac295752aca5554aa295352a4a5454a8294f529ca5354a6294b5294a5254a42947528ca5154a229435284a5054a0293f)) else (if page < 77 then 0x537ca6f54de29bb5374a6e54dc29b7536ca6d54da29b35364a6c54d829af535ca6b54d629ab5354a6a54d429a7534ca6954d229a35344a6854d0299f533ca6754ce299b5334a6654cc2997532ca6554ca29935324a6454c8298f531ca6354c6298b5314a6254c42987530ca6154c229835304a6054c0297f else (if page < 78 then 0x53fca7f54fe29fb53f4a7e54fc29f753eca7d54fa29f353e4a7c54f829ef53dca7b54f629eb53d4a7a54f429e753cca7954f229e353c4a7854f029df53bca7754ee29db53b4a7654ec29d753aca7554ea29d353a4a7454e829cf539ca7354e629cb5394a7254e429c7538ca7154e229c35384a7054e029bf else 0x547ca8f551e2a3b5474a8e551c2a37546ca8d551a2a335464a8c55182a2f545ca8b55162a2b5454a8a55142a27544ca8955122a235444a8855102a1f543ca87550e2a1b5434a86550c2a17542ca85550a2a135424a8455082a0f541ca8355062a0b5414a8255042a07540ca8155022a035404a80550029ff))) else (if page < 82 then (if page < 80 then 0x54fca9f553e2a7b54f4a9e553c2a7754eca9d553a2a7354e4a9c55382a6f54dca9b55362a6b54d4a9a55342a6754cca9955322a6354c4a9855302a5f54bca97552e2a5b54b4a96552c2a5754aca95552a2a5354a4a9455282a4f549ca9355262a4b5494a9255242a47548ca9155222a435484a9055202a3f else (if page < 81 then 0x557caaf555e2abb5574aae555c2ab7556caad555a2ab35564aac55582aaf555caab55562aab5554aaa55542aa7554caa955522aa35544aa855502a9f553caa7554e2a9b5534aa6554c2a97552caa5554a2a935524aa455482a8f551caa355462a8b5514aa255442a87550caa155422a835504aa055402a7f else 0x55fcabf557e2afb55f4abe557c2af755ecabd557a2af355e4abc55782aef55dcabb55762aeb55d4aba55742ae755ccab955722ae355c4ab855702adf55bcab7556e2adb55b4ab6556c2ad755acab5556a2ad355a4ab455682acf559cab355662acb5594ab255642ac7558cab155622ac35584ab055602abf)) else (if page < 83 then 0x567cacf559e2b3b5674ace559c2b37566cacd559a2b335664acc55982b2f565cacb55962b2b5654aca55942b27564cac955922b235644ac855902b1f563cac7558e2b1b5634ac6558c2b17562cac5558a2b135624ac455882b0f561cac355862b0b5614ac255842b07560cac155822b035604ac055802aff else (if page < 84 then 0x56fcadf55be2b7b56f4ade55bc2b7756ecadd55ba2b7356e4adc55b82b6f56dcadb55b62b6b56d4ada55b42b6756ccad955b22b6356c4ad855b02b5f56bcad755ae2b5b56b4ad655ac2b5756acad555aa2b5356a4ad455a82b4f569cad355a62b4b5694ad255a42b47568cad155a22b435684ad055a02b3f else 0x577caef55de2bbb5774aee55dc2bb7576caed55da2bb35764aec55d82baf575caeb55d62bab5754aea55d42ba7574cae955d22ba35744ae855d02b9f573cae755ce2b9b5734ae655cc2b97572cae555ca2b935724ae455c82b8f571cae355c62b8b5714ae255c42b87570cae155c22b835704ae055c02b7f)))) else (if page < 91 then (if page < 88 then (if page < 86 then 0x57feaff55fe2bfb57f4afe55fc2bf757ecafd55fa2bf357e4afc55f82bef57dcafb55f62beb57d4afa55f42be757ccaf955f22be357c4af855f02bdf57bcaf755ee2bdb57b4af655ec2bd757acaf555ea2bd357a4af455e82bcf579caf355e62bcb5794af255e42bc7578caf155e22bc35784af055e02bbf else (if page < 87 then 0x6aaccf559d7354c6c16cd01693b5c55b34b3adb1aac4c5896b11d6222c415880b0fd61f2c3d5878b0ed61b2c355866b0c1617ac2d5856b0a56142c27584cb08d610ac1f583cb07560d2c19582eb05960aac145826b049608ac10581eb039606ac0c5816b029604ac08580eb019602ac045806b009600ac00 else 0x6034b9a1981b0456802c361ab632d85c74c9b9976aee45d5ed4d1724b0f959dcc979ab4b0a25d16d5859ae30d36c0ecffd76235a76704cc859712fec61f4c2159bbb0e559b4c2459cfb06b6524cc9d74cad8b61fac8c570cb33067e0d8716cdb5475decc0919ef2df26176c3f999b32bd6180c18997a353d)) else (if page < 89 then 0x685ad0b1a15b42a6852c3318683428684ed099a12b0a76848d08d862b0c66844d085a1030b4663ed079a0eb41c6836d069a0cb07a6830d05da0ab08d6110c231a08b41060e4d03da07340d6818d02d82430496812d0218263407680cb9a5735315a62d0d0117d5afae5f5ebeb172db1b55f5ab9ad81cb402 else (if page < 90 then 0x68a8d14d8b8b452655ad145a283337630cd13da27344d62e4d1318c1b3346896c5718b0316362cec5ad8b231666894c565a24b4486292c519a23b145688cd1158a1b4446886d1098a7b44062a4d0fda1f343d6878d0eda1d34396870c465995b437686cd0d5a1a3433654cd0c9a18b11c6860d0bda173115 else 0x68e0d1bd8dcb1b86682d1b98cd346d634ac659a36346b68d4c64d8c8b195634ecac58cbb1a6633ac671a34b18e68d0d19da3331d16336c6918ccb190667cd195a3234636324cceda31317d68c2d181a2fb45e68bad1718bf345b6674d169a2cb2b062f4cabd957345868aec6158bcb17862eac5d1a2b3455))) else (if page < 94 then (if page < 92 then 0x6924d245a483202656ed23da4732b6691ad231a45b48a656acd298e9b48863ced21d8e43486638ccd218ebb4856386d2118f331d063bad20d9a3b1e9639ac7a1a4131c76902c709a4031c068fed1f98ea347d68f8d1ed8e5347a6354c6c1a3cb1a968f0c6bd8d6b47768ecd1d58d8b47468e6c6d1a393471 else (if page < 93 then 0x696ed2d9a5ab23e6968d2cda5932376962d2c1a57b4ae6426d2b5a56335f66bcc8a590b321d6956d2a990bb4a96950c90595cb4a6694ac8b1a52321a647ec8a1909322d645cd28da5132356438c851a50b4a0693ec865a4f349d6938d26991b34996930d25d919b4966454c8f590c321b66a2d255a4a3493 else 0x69d0ca4da73b4e669cad391947b4e36536d389a70b4e069bed379a6eb4dc69b6d369a6cb4d869aed359a6ab4d469a6d349a68b4d0699ed339a66b4cc6996d329a64b4c8698ed319a62b4c464fcca59a61b4c26982d301a5fb28e697cd2f594634bc6516d2eda5d326f64aec9b192d32756444c8ada5cb4b8)) else (if page < 96 then (if page < 95 then 0x6a16cb51a8532cb6a12d421973b2e665cacb7d969b2e46a0ecb65a8332bc6a0ad41196432c665aad40da8132de658ecb0996832e1657cd405a8032c369fed3f9966b4fd6532ca69a7e34fb69f4d3e5a7c34f769ecd3d5a7a34f369e4d3c5a7834ef64f2ca61a7734ed69d8ca41a75b4ea64f0d3a593e3284 else 0x6b14d5b9ab8b5866b04d621ac035706a40d4899eb33a867cace3d9eeb3ba6752cf6d9f5b3dc67a2cfb59ed33e267c2cf9d9ecb3e66722cf5d9f733e467becfa99be32e96a3ecb81a8f32d26a3ad471964b51b6a34d465a8c351765d0cb3da8b351565a2d451a89b5126a22cb0196b35106a1ed439a86b50c) else (if page < 97 then 0x5e4cba5970dada56112bcd579c35e66b82d701adfb5be6b7ad6f1addb5ba6b72d6e1adbb5b66b6ad6d1ad9b5b26b62d6c1ad7b5ae6b5ad6b1ad5b5aa6b52d695ad135a16b40d67dacf359d6b38d66dacd35996b30d65dacb35956b28d64dac9358d6b16d605ac4b5856b0ed5e5abeb5766af6d5ddaba3573 else 0x1938af29)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<11446 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-11446)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg92 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg93 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg94 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg95 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg96 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg97 : ∀ i : Fin 2, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<6210) : wantedMask i=outRhs i := by
  by_cases he0_49 : i<3136
  · by_cases he0_24 : i<1536
    · by_cases he0_12 : i<768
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
          · by_cases he9_10 : i<640
            · have h := outPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · by_cases he10_11 : i<704
              · have h := outPg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
              · have h := outPg11 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
      · by_cases he12_18 : i<1152
        · by_cases he12_15 : i<960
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
        · by_cases he18_21 : i<1344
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
    · by_cases he24_36 : i<2304
      · by_cases he24_30 : i<1920
        · by_cases he24_27 : i<1728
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
        · by_cases he30_33 : i<2112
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
      · by_cases he36_42 : i<2688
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
  · by_cases he49_73 : i<4672
    · by_cases he49_61 : i<3904
      · by_cases he49_55 : i<3520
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
        · by_cases he55_58 : i<3712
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
      · by_cases he61_67 : i<4288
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
    · by_cases he73_85 : i<5440
      · by_cases he73_79 : i<5056
        · by_cases he73_76 : i<4864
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
          · by_cases he76_77 : i<4928
            · have h := outPg76 ⟨i-4864,by omega⟩
              rw [show 4864+(i-4864)=i by omega] at h
              exact h
            · by_cases he77_78 : i<4992
              · have h := outPg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · have h := outPg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
        · by_cases he79_82 : i<5248
          · by_cases he79_80 : i<5120
            · have h := outPg79 ⟨i-5056,by omega⟩
              rw [show 5056+(i-5056)=i by omega] at h
              exact h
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
            · by_cases he83_84 : i<5376
              · have h := outPg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
              · have h := outPg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
      · by_cases he85_91 : i<5824
        · by_cases he85_88 : i<5632
          · by_cases he85_86 : i<5504
            · have h := outPg85 ⟨i-5440,by omega⟩
              rw [show 5440+(i-5440)=i by omega] at h
              exact h
            · by_cases he86_87 : i<5568
              · have h := outPg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · have h := outPg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
          · by_cases he88_89 : i<5696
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1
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
