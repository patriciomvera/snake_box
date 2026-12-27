import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R3_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (1 <<< (v%2048)) ||| readBits n (v/2048)
end Replay


namespace ReplayFast

private theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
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

def evenMaskSmall (n : Nat) : Nat := (4 ^ n - 1) / 3

private theorem evenMaskSmall_succ (n : Nat) : evenMaskSmall (n + 1) = 1 + 4 * evenMaskSmall n := by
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
  unfold evenMaskSmall
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

private theorem evenMaskSmall_even (n : Nat) : ∀ k, (evenMaskSmall n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMaskSmall] at hk
  | succ n ih =>
    intro k hk
    rw [evenMaskSmall_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMaskSmall n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMaskSmall n) / 2 = 2 * evenMaskSmall n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMaskSmall n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMaskSmall n) / 2 / 2 = evenMaskSmall n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def evenMask : Nat → Nat
  | 0 => 0
  | n + 1 => evenMaskSmall 64 ||| (evenMask n <<< 128)

private theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · exact evenMaskSmall_even 64 k h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ih (k - 128) h2.2
      omega

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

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

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact Replay.correct a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact Replay.correct b a (j / 2)
    · exact or_sound a

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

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

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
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

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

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
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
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

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

namespace C6Projection
def evens : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | a :: _ :: t => a :: evens t
def mkStore : Nat → List Nat → Replay.Store
  | 0, xs => .tip (Replay.readBits 16 (xs.headD 0))
  | _+1, [] => .tip 0
  | _+1, [a] => .tip (Replay.readBits 16 a)
  | d+1, a::b::t => .fork (mkStore d (evens (a::b::t))) (mkStore d (evens (b::t)))
end C6Projection
namespace C6R7LiteralCase0
def rootWords : List Nat := [0x2,0x82,0x1a,0x9a,0x62,0xe2,0x10,0x90,0x10601c02803,0x2041081101201401802003,0x10a20c02803,0x4a05402803,0x2082102202402803004005,0x2e03c03803,0x4e03c03803,0x8e03c03803,0x4e05c03803,0x8e05c03803,0x8e09c03803,0x20c2182302602c03804007,0x3204404807,0x5204404807,0x9204404807,0x3204404805,0x5204404805,0x9204404805,0x5206408809,0x9206408809,0x920a408809,0x12222408809,0x9606c05803,0x5a04406805,0x9a04406805,0x5a0740880d,0x9a0740880d,0x9a0b40880d,0x2182302602c03803405004,0x1222340880d,0x86903,0x5e04407807,0x9e04407807,0x5e07c0880f,0x9e07c0880f,0x9e0bc0880f,0x21c2382702e03c03c05006,0x12223c0880f,0x87903,0x1220440780d,0x12204407809,0x1220840880f,0x1221440880f,0x12204406809,0x1220840880d,0x1220c40880d,0x1221440880d,0x12208408809,0x1220c408809,0x12214408809,0x1220c410811,0x12214410811,0x12214418811,0x2201401802002203806008,0x14224410811,0x16224418811,0x1a224428811,0x6606c09803,0x740c815,0x6a0640a805,0x640a805,0xd40c815,0x2540c815,0xd40e815,0x2541a815,0x1640c815,0x3e0640b807,0x6e07c0c817,0xae07c0c817,0x12e07c0c817,0x6e0640b807,0xae0640b807,0x12e0640b807,0xae0dc0c817,0x12e0dc0c817,0x12e15c0c817,0x22c2582b03603c05c09006,0x720dc0c817,0x8b903,0x720640b815,0x4602c0380400640a008,0x4602c0380400640b008,0x4602c0380320580a008,0x4602c0380400640b014,0x4602c0200320580a008,0x4601c0200320580a008,0xf21641c819,0x8c905,0x8c911,0x13607c0e81b,0x1360ec0e81b,0x1360ec0f81b,0x2341681d01e03806c0900a,0x13a26c0e81b,0x13e26c0f81b,0x17626c1d81b,0x1b626c2d81b,0x8d903,0x8d90f,0x8d917,0x3a06c0a80d,0x7a0740d80d,0x2382702e03c0400740a00c,0x3e06c0b80f,0x7e07c0d817,0x23c2782f03e04007c0b00e,0x8f919,0x4207c0c811,0x420740c811,0x820840c811,0xc20840c811,0xc210410811,0xc609c11803,0xc60cc11803,0x6a0b414825,0x5a0a412805,0xca0b414825,0x14a0b414825,0x6a0a412805,0xca0d414825,0x14a0d414825,0x6a0b412805,0xca0d416825,0x14a0d416825,0xca0b412805,0x14a0b412805,0x2482903203405809411004,0x2482903202c05009411004,0x720d414825,0x92903,0x9290d,0x6e0bc14827,0x5e0a413807,0xce0bc14827,0x14e0bc14827,0x6e0a413807,0xce0dc14827,0x14e0dc14827,0xce0a413807,0x6e0bc13807,0xce0dc17827,0x14e0dc17827,0xce0bc13807,0x24c2983303605c09c11006,0x24c2983303605009c11006,0x24c2983303605c0a013822,0x93903,0xd20a413825,0xd20e414827,0xd20e414825,0x1521a41c829,0x2502a0340380600a412008,0x2502a0340380600a413008,0x2502a03403005209812008,0x2502a01c03005209812008,0xf21a41c829,0x94919,0x760bc1682b,0xd60bc1682b,0x1560bc1682b,0xd60ec1682b,0xda0b415825,0x7a0b41580d,0xda0f41682b,0xda0b41580d,0xda0f416825,0xda0f41680d,0x15a1b41e82d,0x2582b03603c0600b41200c,0x2582b03603c05a0a81200c,0x2582b03603c0600b41500c,0x2582b03603005a0a81200c,0x2582b03603c0600b415024,0xfa1b41e82d,0x96911,0x96919,0x96929,0xde0fc1782b,0xde0bc1580f,0x15e0bc1580f,0xde0fc17827,0x25c2b83703e0600bc1300e,0x25c2b83703e0600bc1500e,0x25c2b83703005e0a81300e,0x25c2b83703e0600bc15026,0x25c2b81f03005e0a81300e,0x1bc1f82f,0x97919,0x9791f,0x97929,0x9792d,0x620bc16811,0x620bc14811,0x820c417811,0xe20c417811,0x620b414811,0x820c416811,0xe20c416811,0x820c414811,0xe20c414811,0xe210418811,0xe60dc1a833,0x1660ec1a833,0x2642c83903a0680cc11012,0x99903,0x16a0f41a825,0xea0d412815,0x2682d03a03c0700d412014,0x2682d03a03c06a0c812014,0x2682d03a03806a0c812014,0x2682d03a03c0700d419014,0x2682d03a03c0700d419024,0x9a919,0x9a929,0x9a92d,0x16e1dc1c837,0x7e0dc19817,0x6e0cc13817,0xee0dc19817,0x7e0dc13817,0xee0fc1b817,0xee0dc13817,0x16e0dc13817,0x16e1dc1b817,0x26c2d83b03e0700dc13016,0x26c2d83b03e0700dc19016,0x820fc1c837,0xf21dc1c837,0x9b919,0x9b929,0x9b92f,0x820e41b835,0x720dc1a819,0xf20e41b835,0x1720e41b835,0x820e41b829,0x820e41b819,0xf21041c837,0x720dc14819,0xf20e41b829,0x1720e41b829,0xf20e41b819,0x1720e41b819,0x1721e41c837,0x820e41a829,0x820e41a819,0xf21041c835,0x720d414819,0xf20e41a829,0xf20e41a819,0x820e414819,0xf21041c829,0x1721041c829,0xf21041c819,0x1721041c819,0xf20e414819,0x1721e41c819,0x2702e03c0400720d81a028,0x1822e420839,0x7a0ec1981b,0x7a0ec1581b,0xf60f41d81b,0x7e0ec1981b,0xf60fc1d81b,0x760cc1581b,0xf60ec1981b,0xf60ec1581b,0x820f41d82d,0xfa1041e83b,0xfa0f41d835,0xfa0f41d82d,0x820f41a82d,0x820f41a81d,0xfa1041e835,0x17a1041e835,0x820f41681d,0xfa1041e82d,0x17a1041e82d,0xfa1041e81d,0x17a1f42083d,0xfa0f41a82d,0x17a0f41a82d,0xfa0f41a81d,0x17a1f41e835,0xfa0f41681d,0x17a1f41e82d,0x2782f03e03d0740d01601c,0x2782f03e04007a0e81a01c,0x2782f02003d0740d01601c,0x1822f42083d,0x9e903,0x9e91b,0x820fc1d837,0x820fc1d82f,0x1041f83b,0x820fc1b82f,0x820fc1b81f,0x1041f837,0x17e1041f837,0x1041f82f,0x1041f81f,0x2fc2083f,0xfc1d837,0xfc1d82f,0xfc1b82f,0xfc1b81f,0xfc1781f,0x2fc1f82f,0x27c2f82003f0740d81701e,0x1822fc2083f,0x9f91b,0x820fc1e839,0x1821041f83d,0x1821041f839,0x1821041f821,0x820f41c831,0x1821041e839,0x1821041e831,0x1821041c831,0x500600410780e018020,0x5006004107c0e018020,0x5006004107c0f018020,0x5006004107c0f01c020,0x5006004107c0f01c030,0x5002083e0780e018020,0xa0911,0xa0919,0xa0929,0xa092d,0xa092f,0x13424845,0x19424845,0x12422805,0x19426845,0x13422805,0x19422805,0x17426845,0xae13c24847,0xce13c24847,0x9e12423807,0xce15c24847,0xae12423807,0xce15c27847,0xae13c23807,0x28c3183304e09011c21006,0xa3903,0x1921a424847,0x1921a424845,0x290320340580a012422008,0x290320340580a012423008,0x2903203405809211822008,0x2903202c05009211822008,0x290320340580a012423044,0x2901a02c05009211822008,0xa4905,0xa4911,0xa4919,0xa4929,0xa492d,0xa492f,0xa4941,0xb613c2684b,0xd613c2684b,0xd616c2684b,0xd616c2784b,0x2943283505a09c12c2100a,0x2943283505a09812c2100a,0xa5903,0xa591b,0xda13425845,0xda1742684b,0xda1342580d,0xda1742680d,0x2983303605c0a01342200c,0x2983303605c09a1282200c,0x2983303605c0a01342500c,0x2983303605009a1282200c,0x2983302e05009a1282200c,0x2983303605c0a013425044,0xa6905,0xa6911,0xa6919,0xa6929,0xa692d,0xa6935,0xa6941,0xa6949,0xde13c25847,0x9e12c2380f,0xbe13c2580f,0xde17c27847,0xbe13c2380f,0xde13c2380f,0x19e13c2380f,0xde17c2780f,0x29c3383705e0a013c2300e,0x29c3383705e0a013c2500e,0x29c3383705009e1282300e,0x29c3382f05009e1282300e,0x29c3383705e0a013c25046,0x29c1b82f05009e1282300e,0xa7907,0xa7911,0xa7919,0xa7949,0xa794d,0xa213c26811,0xa213c24811,0xc214427811,0xe214427811,0xa213424811,0xc214426811,0xe214426811,0xc214424811,0xe214424811,0xe218428811,0x16c2b853,0x1cc2b853,0x2a43483905a0ac14c21012,0xa9903,0x1d42e853,0x17429815,0x1d429845,0x14c22815,0x1d429815,0x3543a853,0x1d42e845,0x17422815,0x1d42e815,0x3543a85d,0x1d422815,0x3543a845,0x35422815,0x5506a0740b816022014,0x5506a0740b014822014,0x5506a0740b816029014,0x5506a05c0b014822014,0x5506a0740b816029044,0x5503a05c0b014822014,0x1842e859,0x1f43a85d,0xaa919,0xaa949,0xaa94d,0xaa94f,0xee15c29847,0xee15c29817,0x1ae15c29817,0xee17c2b847,0xbe15c23817,0xee17c2b817,0xee15c23817,0x1ae1dc2b817,0x2ac3583b05e0b015c23016,0x2ac3583b0580ae14823016,0x2ac3583b05e0b015c29016,0x2ac3582f0580ae14823016,0x2ac3583b05e0b015c29046,0x1dc2f857,0xab919,0xab92d,0xab92f,0xab949,0x1842c857,0x1642b849,0x1e42c857,0x1642b819,0x3642c857,0xc21642b819,0xb215c24819,0xf21642b819,0x1842c849,0x1e430859,0x1842c819,0x36430859,0x1e42c849,0x16424819,0x3642c849,0x1e42c819,0x3643c859,0x3642c819,0xf21842c819,0xf617c2d81b,0xb614c2581b,0xf616c2981b,0xf616c2581b,0x2b43683d05e0b816c2904a,0xad94d,0x1742d84d,0x1f42e85b,0xfa1742d84d,0x1842e84d,0x1f43085d,0x3743085d,0xfa1842e84d,0x1f42e84d,0x1742681d,0x3742e84d,0x1f42e81d,0x3743e85d,0xc217c2d857,0x1842f85b,0xc217c2b84f,0x1842f857,0xc217c2b81f,0x1842f84f,0xc217c2781f,0x1be1842f84f,0x1842f81f,0x37c3085f,0xbe16c2b84f,0x17c2d857,0x17c2b84f,0x1be17c2b84f,0x17c2b81f,0x37c2f857,0x17c2781f,0x37c2f84f,0x1c237c3085f,0x3fc6f85f,0x580700610b816028020,0x580700610bc16028020,0x580700610bc17028020,0x580700610bc1702c020,0x2c03803085e0b816028020,0x580700610bc1702c050,0x5803085e0b816028020,0xb0905,0xb0911,0xb0919,0xb091d,0xb091f,0xb0929,0xb092d,0xb092f,0xb0935,0xb0941,0xb0949,0xb094d,0xb094f,0xb0955,0xb0957,0xb095b,0x1c619c32863,0x1c61ac32863,0x1c61cc32863,0x1c61cc33863,0x2c41c8350660c818c21022,0xb1903,0xb190d,0xb191b,0xb1927,0xb1939,0xb193d,0xb194b,0xb1953,0xda1a432863,0xea1a432863,0xd219431845,0xd219431825,0xda19431825,0xca18c22825,0x2c83903a06c0d019422024,0xde1a433863,0xee1a433863,0xd219c31847,0xd219c31827,0xee1bc33863,0xde19c31847,0xee19c31847,0xee19c31827,0x2cc3983b06e0d019c23026,0xb3949,0xe21a433849,0xe21a433829,0xf21a433849,0xf21a433829,0xd219c24829,0xf21c434865,0xe21a432849,0xe21a432829,0xf21a432849,0xf21a432829,0xd219424829,0xf21c434849,0xf21c434829,0x1d21e438869,0xe21a424829,0x1d21c434849,0x1d21c434829,0xf21a424829,0x1d21e434849,0x1d21e434829,0x1d21a424829,0x2d03a03c0690cc19024028,0x2d03a03c0700d219832028,0x2d03a03c0700d219832048,0x1e23a438869,0xb4903,0xb4963,0xde1b435863,0xf61b435863,0xf61bc35863,0xde1ac3182b,0xf61ac3184b,0xf61ac3182b,0xd618c2582b,0xfa1c43686b,0xe21b43584d,0xfa1b43584d,0xfa1b43582d,0xe21b43284d,0xfa1c43684d,0xfa1c43682d,0x1da1f43886d,0xe21b42682d,0x1da1c43684d,0x1da1c43682d,0xfa1b43282d,0xfa1b42682d,0x1da1f43684d,0x1da1b42682d,0x1e23b43886d,0xe21bc3584f,0x1c43784f,0x1c43782f,0x3bc3886f,0xe21bc2782f,0x1de1c43784f,0x1de1c43782f,0x1bc3584f,0x1bc3582f,0x1bc3384f,0x1bc2782f,0x3bc3784f,0x3bc3782f,0xe21bc36869,0x1e21c436869,0x1e21c434851,0x1e21c434831,0x5c0780710d81a028030,0x5c0780710dc1a028030,0x5c0780710dc1b028030,0x2e03c03886e0d81a028030,0x5c0780710dc1b034030,0x5c0780710dc1b034050,0x5c03886e0d81a028030,0xb8911,0xb8919,0xb891d,0xb891f,0xb8929,0xb892d,0xb892f,0xb8935,0xb8941,0xb8949,0xb894d,0xb894f,0xb8955,0xb8957,0xb8961,0xf61dc39863,0xee1cc31853,0xee1cc31833,0xf61cc31853,0xf61cc31833,0x1e43a873,0xf21d439835,0x1f43a873,0xfa1d439835,0x1d439835,0x1f43c875,0x1e43a865,0x1e43a835,0x3d43c875,0x1f43a865,0x1f43a835,0x3d43e875,0x1d432835,0x1e43b873,0xf21dc39857,0x1e43b867,0x1e43b857,0x1e43b837,0x3dc3c877,0xf21dc33857,0xf21dc2b837,0x1dc39857,0xee1cc2b837,0x1dc33857,0x3dc3b867,0x1dc2b837,0x3dc3b857,0x3dc3b837,0x1ee1dc2b837,0x2ec3d83c0770e41982b036,0x1f23dc3c877,0xbb953,0xbb963,0xf21dc3a869,0xf21dc34839,0x1f21e43b869,0x1f21e43a869,0x1f21e434839,0x5e07c0790e81a02c038,0x5e07c0790ec1a02c038,0x2f03e03c8760e81a02c038,0x5e07c0790ec1d02c038,0x5e07c0790ec1d034038,0x5e07c0790ec1d034058,0x5e03c8760e81a02c038,0xbc911,0xbc919,0xbc929,0xbc92d,0xbc92f,0xbc935,0xbc937,0xbc941,0xbc949,0xbc94d,0xbc94f,0xbc955,0xbc957,0xbc961,0xbc965,0xbc971,0x1f43d873,0x1f43d86b,0x1f43d85b,0x1f43d83b,0x3ec3e87b,0xfa1ec3585b,0x1ec3985b,0x1ec3585b,0x3ec3d86b,0x3ec3d85b,0x3ec3d83b,0x2f43e83e07b0e41a82d03a,0xbd963,0xfa1ec3a83d,0xfa1ec3683d,0x1fa1f43d86d,0x1fa1f43d83d,0x5f07e07d0e81b02e03c,0x2f83f03e87a0e81b02e03c,0x5f07e07d0f41b02e03c,0x5f07e07d0f41d02e03c,0x5f07e07d0f41d03603c,0x5f07e07d0f41d03605c,0x5f03e87a0e81b02e03c,0xbe919,0xbe91d,0xbe91f,0xbe929,0xbe92d,0xbe92f,0xbe935,0xbe937,0xbe941,0xbe949,0xbe94d,0xbe94f,0xbe955,0xbe957,0xbe961,0xbe971,0xbe979,0x1ec3b86f,0x1ec3b85f,0x1ec3b83f,0x3fc3d877,0x1ec3783f,0x3fc3d86f,0x1ec2f83f,0x1dc3783f,0x1dc2f83f,0x3fc3b83f,0x3fc3783f,0xbf0fe0ec1b82f03e,0xbf0fe0f41b82f03e,0xbf0fe0f41d82f03e,0xbf0fe0f41d83703e,0xbf0fe0f41d83705e,0xbf07a0ec1b82f03e,0xbf911,0xbf919,0xbf91d,0xbf929,0xbf92d,0xbf92f,0xbf941,0xbf949,0xbf94d,0xbf94f,0xbf957,0xbf961,0xbf971,0xbf979,0xbf97d,0x21441803,0x21c41803,0x1922a448889,0x640a811221842008,0x15a2744888d,0x19a2744888d,0x19a2b44888d,0x3305609c11a2284200c,0x15e27c4888f,0x19e27c4888f,0x19e2bc4888f,0x3385709e11e2284300e,0x12223c46811,0x12223c44811,0x14224447811,0x16224447811,0x1a224447811,0x12223444811,0x14224446811,0x16224446811,0x1a224446811,0x14224444811,0x16224444811,0x1a224444811,0x16228448811,0x1a228448811,0x1a22c448811,0x340580a012223846088,0x6a0b412a24842014,0x6a09c12a24842014,0x5a09c12a24842014,0x1ea3545a895,0x1ae2dc4f897,0x1ae27c4b817,0x1ae2dc4b817,0x6b09e12e24843016,0x5b09e12e24843016,0x1ee35c5b897,0x1762744d81b,0x1b62744d81b,0x17627c4d81b,0x1b627c4d81b,0x1b62ec4d81b,0x3685d09e13826c4908a,0x13a26c4a88d,0x1ba2744d895,0x17a2744d88d,0x1ba2744d88d,0x1ba2f44e89b,0x3705e0a013a2504601c,0x1be2844f89b,0x17e27c4d897,0x1be27c4d897,0x17e27c4d88f,0x1be2fc4f89b,0x3785f0a013e2584701e,0x1822844f891,0x1c22844f891,0x1822844e891,0x1c22844e891,0x1c230450891,0x1c629451883,0x16a2b4548a5,0x15a2a452825,0x16a2a452825,0x16a2b452825,0x3905a0ac14a28842024,0x3905a0a814a28842024,0x390560a814a28842024,0x17a2d4568a5,0x16e2bc548a7,0x15e2a453827,0x16e2a453827,0x16e2bc53827,0x3985b0ae14e28843026,0x3985b0a814e28843026,0x398570a814e28843026,0x1722dc548a7,0x15229c52829,0x3a05c0b015229044028,0x3a05c0b015229844028,0x3a0580a914c29044028,0x3a05c0b015229852028,0x2e0580a914c29044028,0x3a05c0b015229852088,0x1f23a45c8a9,0x1762bc568ab,0x3a85d0ae1562884502a,0x3a85d0ac1562884502a,0x1da2b4558a5,0x1da2f4568ab,0x1da2c45682d,0x1da2f4568a5,0x17a2b45282d,0x3b05e0b015a2904602c,0x3b05e0ad1542904602c,0x3b05e0b015a2a84602c,0x3b05e0b015a2a85202c,0x2f0580ad1542904602c,0x17e2bc558a7,0x1de2bc558a7,0x1de2fc578ab,0x1de2fc578a7,0x3b85f0b015e2984702e,0x3b85f0b015e2a84702e,0x3b85f0b015e2a85302e,0x2f8580af1542984702e,0x1622bc56891,0x1622bc54891,0x1822c457891,0x1e22c457891,0x1622b454891,0x1822c456891,0x1e22c456891,0x1822c454891,0x1e22c454891,0x1e230458891,0x1762dc5a8b3,0x3c85d0b616628849032,0x3c85d0b416628849032,0x1722dc5a8b3,0x17a2d4598a5,0x1ea2f45a8b3,0x1ea2f45a8a5,0x1ea2f45a835,0x3d05e0b816a2904a034,0x3d05e0b51642904a034,0x3d05e0b816a2c84a034,0x3d05e0b816a2c852034,0x2f05c0b51642904a034,0x1822f45c8b5,0x17e2e45b897,0x1722dc53897,0x1722dc4b837,0x1ee2e45b837,0x17e2dc598a7,0x17e2dc59897,0x1ee2fc5b8b3,0x1ee2dc598a7,0x17e2dc53897,0x1ee2fc5b8a7,0x17e2dc53837,0x17e2dc4b837,0x1ee2fc5b837,0x3d85f0b71642984b036,0x3d85f0b816e2984b036,0x3d85c0b71642984b036,0x3d85f0b816e2c84b036,0x2f85c0b71642984b036,0x1822fc5c8b7,0x1822e45b8b5,0x1722dc5a8a9,0x1f22e45b8b5,0x1822e45b8a9,0x1f23045c8b7,0x1822e45b839,0x1f22e45b8a9,0x1822e45a8a9,0x1f23045c8b5,0x1822e45a839,0x1f22e45a8a9,0x1f23045c8a9,0x1822e454839,0x1f23045c839,0x1f22e454839,0x7c0c01722d854038,0x7c0b916c2d054038,0x17e2f45d89b,0x17a2ec5589b,0x1f62f45d89b,0x17e2ec5989b,0x17e2ec5589b,0x1f62fc5d89b,0x1762cc5589b,0x3e85f0bc1762c85503a,0x1822f45d8b5,0x1822f45d8ad,0x1fa3045e8bb,0x1822f45d83d,0x1fa2f45d8b5,0x1fa2f45d8ad,0x1fa2f45d83d,0x1822f45a8ad,0x1822f45a89d,0x1fa3045e8b5,0x1822f45a83d,0x1822f45689d,0x1fa3045e8ad,0x1822f45683d,0x1fa3045e89d,0x1fa3045e83d,0x1fa2f45a8ad,0x1fa2f45a89d,0x1fa2f45a83d,0x1fa2f45683d,0x3f05e8ba1682b04e03c,0x2023f4608bd,0x1822fc5d8b7,0x1822fc5d8af,0x1fe3045f8bb,0x1822fc5b8af,0x1822fc5b89f,0x1fe3045f8b7,0x1822fc5b83f,0x1822fc5789f,0x1fe3045f8af,0x1822fc5783f,0x1fe3045f89f,0x1fe3045f83f,0x1fe2fc5d8b7,0x1fe2fc5b8af,0x1fe2fc5b83f,0x1fe2fc5783f,0x3f85f8ba16c2b84f03e,0x2023fc608bf,0x1822fc5e841,0x1822fc5c841,0x1822fc50841,0x1822f45c841,0x1822f458841,0x1822f450841,0x1822e458841,0x1822e450841,0x20230458841,0x400608bc1702c050040,0x400608be1702c050040,0x400608be1782c050040,0x400608be1782e050040,0x400608be1782e058040,0x3045f0bc1702c050040,0x400608be1782e0580a0,0x38c62883,0x38c63883,0x38c65883,0x38c69883,0x38c41843,0x1b234464849,0x1d234464849,0x1d236464849,0x1b232444849,0x3a06c0c918c31044048,0x3a0680c918c31044048,0x360680c918c31044048,0x3a06c0d019231862048,0x3a06c0d019231862088,0x1c2364688c9,0x1f23a46c8c9,0x1b633c668cb,0x1da3746684d,0x3b06e0d019a3104604c,0x3b06e0cd1943104604c,0x3b0680cd1943104604c,0x370680cd1943104604c,0x3b06e0d019a3286204c,0x3b06e0d019a3286208c,0x1fa3b46e8cd,0x1de3446784f,0x1de33c4784f,0x3b86f0cf1943184704e,0x3b86f0d019e3184704e,0x3b8680cf1943184704e,0x378680cf1943184704e,0x3b86f0d019e3286304e,0x1fe3bc6f8cf,0x1a233c66891,0x1a233c64891,0x1c234467891,0x1e234467891,0x1a233464891,0x1c234466891,0x1e234466891,0x1c234464891,0x1e234464891,0x1e238468891,0x1b635c6a8d3,0x3746c8d5,0x3d46e8d5,0x3d06e0d81aa34862094,0x1c23746c8d5,0x1f23d46c8d5,0x1ee37c6c8d7,0x1be3646b897,0x1be3646b857,0x1ee3646b857,0x1b235c4b857,0x1ee37c6b857,0x1be35c4b857,0x3d86f0d71a43184b056,0x3d86c0d71a43184b056,0x3786c0d71a43184b056,0x3d86f0d81ae34863056,0x1c237c6c8d7,0x1f23dc6c8d7,0x1fe3dc6f8d7,0x1c23646b8d5,0x1b235c6a8c9,0x1f23646b8d5,0x1c23646b8c9,0x1f23846c8d7,0x1f23646b8c9,0x1f23646b859,0x1c23646a8c9,0x1f23846c8d5,0x1f23646a8c9,0x1f23846c8c9,0x1c236464859,0x1f23846c859,0x1f236464859,0x7c0e01b235064058,0x7c0e01b235864058,0x7c0e01b23586a058,0x700d91ac35064058,0x1be3746d89b,0x1f63746d89b,0x1f637c6d89b,0x3e86f0dc1b63486505a,0x1c23746d8d5,0x1c23746d8cd,0x1fa3846e8db,0x1ba36c6a8cd,0x1fa3746d8d5,0x1fa3746d8cd,0x1c23746a8cd,0x1fa3846e8d5,0x1c23746a89d,0x1fa3846e8cd,0x1c23746689d,0x1c23746685d,0x1fa3846e89d,0x1fa3846e85d,0x1fa3746a8cd,0x1fa3746a89d,0x1fa3746689d,0x3f0700dd1a83304e05c,0x3f0700dd1b43504e05c,0x3806e8da1a83304e05c,0x3f0700dd1b43506605c,0x1c237c6d8d7,0x1c237c6d8cf,0x1fe3846f8db,0x1c237c6d85f,0x1c237c6b8cf,0x1fe3846f8d7,0x1c237c6b89f,0x1c237c6b85f,0x1fe3846f8cf,0x1c237c6789f,0x1c237c6785f,0x1fe3846f89f,0x1fe3846f85f,0x1be36c6b8cf,0x1fe37c6d8cf,0x1fe37c6b8cf,0x1be35c6789f,0x1fe37c6789f,0x1fe37c6785f,0x3f86f8da1ac3384f05e,0x3f8700df1b43584f05e,0x1c237c6e8d9,0x1c237c6e861,0x1c237c6c8a1,0x1c237c6c861,0x1c237c68861,0x1c23746c8d1,0x1c23746c861,0x1c237468861,0x400708dc1b034050060,0x400708de1b034050060,0x400708de1b834050060,0x400708de1b836050060,0x400708de1b836068060,0x400708de1b8360680a0,0x39471863,0x39c71863,0x3ac71863,0x3cc71863,0x1de39c718a7,0x1f23c4748c9,0x1f23c4748a9,0x1f23c474869,0x1e23a4648a9,0x1e23a464869,0x1e23a454869,0x1f23a4648a9,0x1f23a464869,0x3e0748e61c832054068,0x3c0748e61c832054068,0x3e0780e91cc39054068,0x3e0780e91cc39064068,0x2023e4788e9,0x1da3ac718ab,0x1de3ac718ab,0x1fa3c4768cd,0x1fa3c4768ad,0x1fa3c47686d,0x1e23b4668ad,0x1e23b46686d,0x1e23b45686d,0x1fa3b4668ad,0x1fa3b46686d,0x1fa3b45686d,0x3f0768ea1c83305606c,0x3c0768ea1c83305606c,0x3f0780ed1d43905606c,0x3f0780ed1d43906606c,0x2023f4788ed,0x1fe3c4778cf,0x1fe3c4778af,0x1fe3c47786f,0x1e23bc678af,0x1e23bc5786f,0x1fe3bc678af,0x1fe3bc6786f,0x1fe3bc5786f,0x3f8778ea1cc3385706e,0x3c0778ea1cc3385706e,0x3f8780ef1d43985706e,0x3f8780ef1d43986706e,0x2023fc788ef,0x1e23bc768e9,0x2023c4778ed,0x1e23bc76871,0x2023c4778e9,0x1e23bc74871,0x1e23bc68871,0x1e23bc58871,0x2023c4768e9,0x1e23b474871,0x1e23a468871,0x2023c468871,0x400788ec1d034058070,0x400788ee1d034058070,0x400788ee1d834058070,0x3c4770ec1d034058070,0x400788ee1d83a058070,0x400788ee1d83a068070,0x400788ee1d83a0680b0,0x1ea3cc718b3,0x1fa3e47a8d5,0x1fa3e47a8b5,0x1fa3e47a875,0x1f23d46a8b5,0x1fa3d45a875,0x3f07a8f21c83505a074,0x3f07c0f51e43906a074,0x1fe3e47b8d7,0x1fe3e47b8b7,0x1fe3e47b877,0x1f23dc6b8b7,0x1f23dc6b877,0x1f23dc5b877,0x1fe3dc6b8b7,0x1fe3dc6b877,0x1fe3dc5b877,0x3f87b8f21cc3585b076,0x3f87c0f71e43985b076,0x3f87c0f71e43986b076,0x2023e47b8f5,0x1f23dc7a8e9,0x2023e47b8d9,0x1f23dc748b9,0x1f23dc6c879,0x2023e47a8d9,0x1f23d474879,0x1f23d46c879,0x1f23a46c8b9,0x1f23a46c879,0x1f23a45c879,0x1f23645c879,0x4007c8f41d03605c078,0x4007c8f61d03605c078,0x3e47b0f41d03605c078,0x4007c8f61e83605c078,0x4007c8f61e83a05c078,0x4007c8f61e83a06c0b8,0x1fe3f47d8db,0x1fe3f47d8bb,0x1fa3ec6d87b,0x1fa3ec5d87b,0x3f87d8f21d43685d07a,0x3f87e0fb1e43a85d07a,0x3f87e0fb1e43a86d07a,0x1fa3ec7a8bd,0x1fa3d4768bd,0x1fa3d47687d,0x1fa3d46e8bd,0x1fa3d46e87d,0x1fa3d45e87d,0x1fa3b46e8bd,0x1fa3b46e87d,0x1fa3b45e87d,0x1fa3745e87d,0x4007e8f41d83705e07c,0x4007e8fa1d83705e07c,0x4007e8fa1e83705e07c,0x4007e8fa1e83b05e07c,0x4007e8fa1e83b06e07c,0x4047f8f7,0x3fc7d8ef,0x1fe3ec6f8bf,0x3fc7d8bf,0x1fe3dc778bf,0x3fc7b8ef,0x1fe3dc6f8bf,0x3fc7b8bf,0x1fe3bc6f8bf,0x3fc778df,0x3fc778bf,0x3fc6f8bf,0x2023fc7e8f9,0x2023fc7e8f1,0x2023fc7e8e1,0x2023fc7e8c1,0x2023fc7c8f1,0x2023fc7c8e1,0x2023fc7c8c1,0x2023fc788e1,0x2023fc788c1,0x2023fc708c1,0x2023f47c8f1,0x2023f47c8e1,0x2023f47c8c1,0x2023f4788e1,0x2023f4788c1,0x2023f4708c1,0x2023e4788e1,0x2023e4788c1,0x2023e4708c1,0x2023c4708c1,0x808fe1f83e0700c0,0x708c112a18420815,0x788c112a1c420815,0x608ab12e10415817,0x708c112e18420817,0x788c112e1c420817,0x788c114a1c420825,0x7e8c114a1f420825,0xff18229c20827,0x648c115212420829,0x668c115213420829,0xd51822a420829,0x708c115218420829,0x7a8c11521d420829,0x7c8c11521e420829,0xff1822a420829,0x788c91521c424829,0xf11aa2a438829,0x7c8f11521e438829,0x788c11561c42082b,0x7e8c11561f42082b,0x7c8c91561e42482b,0x708c115a1842082d,0x708c116618420833,0xff1822cc20833,0x788c116a1c420835,0x708c116e18420837,0x788c116e1c420837,0x788c916e1c424837,0xf11aa2dc38837,0x788c917a1c42483d,0x7c8c917a1e42483d,0x668c918213424841,0xd519230424841,0x6e8c918217424841,0x6f8c918217c24841,0x708c918218424841,0x788c91821c424841,0x7b8c91821dc24841,0x7c8c91821e424841,0x7e8c91821f424841,0xff19230424841,0x708cd18218426841,0x788cd1821c426841,0x7e8cd1821f426841,0x7d8cf1821ec27841,0xe11aa30430841,0xf11aa30438841,0xfd1aa3043e841,0x708d71821842b841,0x788dd1821c42e841,0x7c8dd1821e42e841,0x708df1821842f841,0x748e11821a430841,0x768e11821b430841,0x778e11821bc30841,0x788e11821c430841,0x7c8e11821e430841,0x7e8e11821f430841,0xff1c230430841,0x7c8ed1821e436841,0x7a8f11821d438841,0x7b8f11821dc38841,0x7c8f11821e438841,0x7d8f11821ec38841,0x7e8f11821f438841,0xff1e230438841,0x7e8f91821f43c841,0xff1f23043c841,0xff1fa3043e841,0x788cd1921c426849,0xf11aa32438849,0xf91aa3243c849,0x788df1921c42f849,0x7c8f11921e438849,0xf11aa3343884d,0x788e119a1c43084d,0xff1e233c3884f,0xff1e238438861,0xff1f23843c861,0xff1f23c43c871,0xb,0x8b,0x13,0x93,0x18,0x3e03c018,0x23,0xa3,0x54028,0x1902a024028,0x1f02a03c028,0x1682b01a02c,0x5602c,0x1982b02602c,0x1e02b03802c,0x5702e,0x5a034,0x1f02d03c034,0x5b036,0x60040,0x64048,0x6604c,0x6704e,0x6b056,0x70060,0x78070,0x7c078,0x7e07c,0x1ac3202b048,0x1f03203c048,0x1e03303804c,0x1ac3382b04e,0x82044008,0x155209,0x8304600c,0x15f2ab,0x15f20d,0x1692bf,0x8504a014,0x1732d3,0xba169a15,0x17d2e7,0x17e2e9,0x1872fb,0x1882fd,0x88050020,0x191221,0x192311,0xc9187a21,0x19b323,0x19c325,0x1a5337,0x1a6339,0x1af34b,0x1b034d,0x8c058030,0xdd1afa31,0xdd9b0a31,0x1c4375,0x1c5377,0x8e05c038,0xe79c4a39,0xe81c5a39,0x1d939f,0x1da3a1,0x1e33b3,0x1e43b5,0x91062044,0xf71e3a45,0xf79e4a45,0x91863046,0x1f83dd,0x1f93df,0xfd1efa47,0x9286504a,0x2023f1,0x2043f5,0x1021f9a4b,0x1029faa4b,0x94068050,0x106a02a51,0x107a04a51,0x108205a51,0x94869052,0x10c20da53,0x21941f,0x10d20fa53,0x10da10a53,0x9606c058,0x223433,0x111a18a59,0x225437,0x112a1aa59,0x9706e05c,0x22d447,0x117223a5d,0x22f44b,0x9786f05e,0x23745b,0x23845d,0x11c22da5f,0x23945f,0x24146f,0x242471,0x243473,0x9a074068,0x24c485,0x126241a69,0x24d487,0x126a42a69,0x256499,0x25749b,0x2604ad,0x2614af,0x9d07a074,0x26a4c1,0x26b4c3,0x135a60a75,0x2744d5,0x2754d7,0x9e87d07a,0x27f4eb,0x13fa74a7b,0x140100,0x14527fa81,0x515,0x81042004,0x295205,0x81843006,0x29f52b,0x29f207,0x150295a07,0x8284500a,0x15529fa0b,0x155aa0a0b,0x2b4555,0x2b5557,0x84849012,0x15fab4a13,0x1602b5a13,0x2c957f,0x2ca581,0x8704e01c,0x2d3593,0x2d4595,0x16a2c9a1d,0x16aacaa1d,0x8784f01e,0x2dd5a7,0x2de5a9,0x16f2d3a1f,0x2df5ab,0x16fad4a1f,0x1702d5a1f,0x88851022,0x1742dda23,0x174adea23,0x1752dfa23,0x175ae0a23,0x2f25d1,0x2f35d3,0x2f45d5,0x2f55d7,0x2fc5e5,0x2fd5e7,0x2fe5e9,0x2ff5eb,0x3065f9,0x3075fb,0x3085fd,0x3095ff,0x31060d,0x31160f,0x312611,0x313613,0x31a621,0x31b623,0x31c625,0x31d627,0x8e85d03a,0x192b1aa3b,0x326639,0x19331ba3b,0x32763b,0x193b1ca3b,0x32f64b,0x33064d,0x33164f,0x33965f,0x33a661,0x33b663,0x343673,0x344675,0x345677,0x34d687,0x34e689,0x34f68b,0x35769b,0x35869d,0x35969f,0x3616af,0x3626b1,0x3636b3,0x36b6c3,0x36c6c5,0x36d6c7,0x9686d05a,0x3766d9,0x1bb36ba5b,0x3776db,0x1bbb6ca5b,0x3806ed,0x3816ef,0x99072064,0x38b703,0x1c5b80a65,0x1c6381a65,0x99873066,0x396719,0x1cb38ba67,0x1cbb8ca67,0x9a87506a,0x3a172f,0x1d0b96a6b,0x1d1397a6b,0x3ab743,0x3ac745,0x9c879072,0x3b6759,0x1db3aba73,0x3c076d,0x3ca781,0x3d4795,0x7a9]
def store : Replay.Store := C6Projection.mkStore 11 rootWords
def prog : ReplayFast.Prog := (.seq ((.seq ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x58269ec8f90d4534ee47b86a29a73108422483729a6f099c1484d35928a29844d7427b8f8609ec40f4d338f8634c640f8d2f8fc21fc43514d2d919e23e449947a58d721e9400386a29a57251453089fc9a531b3c3784d2789ee05ea605c8130ffe20725fbc52b0a252fce5fb8bf2980f302c6034435819610d2692c7c31a29348e29d84209a231b145358d109a4325944d74d1f8f923452422c65d12de211268ec5130c9a18a2323c3270c8e18a268dc07300de10842dd85948dc304ac3704d198e561b3c37c46e18dc22cd268bc73514d2204a68ac6c514d6204a689c9c113f93446472892e9a1f1f0c4094d0d8e66253c3794d0b8f86207a291c52301b910d606e8435084134263f388149a0f1ccc4a386f29a0b0ff41934d038e66252c3794d0194a224ca67fcb270dc71b8c59d4cfd848e178a3d7c0cf0f5d33ee3df881299f326d44cb89ae92fb26c44be89b499ef03f4018813e99eb116422b4cf391ea1a8a678c0f502c1035e06b80c899df00ac08c814099db045c0a04ceb94b633a647f893099cf29b44a389b099cb136c28e49bd937a115a671c4f10686144a670c42719af192c3144c11916624ba49dc93b19c124f649e8cd6981f30446074cdf928e25240a04cdb894612c44d74699814e1a624dec459002525862e085c308ad257e1ff85670c510f4e07683d30845250e06482f105d925065a08b2f10c624fe32e8848927b336c66f893b99c633946748ce6801726f400548c792c2002a462c95f0015230e4a1800a8013002c4a0800890eb002c49f800890e7002c49e800890e3002c49d8008800f231c003486f918a001a436c8c3000d003e43a800e90d721cc007486990e2003a433c86f001d2196436800e90c721ac007482990d2003a413c867001d2096432800e9047218c0074003801620a400148218016209c00147ad8016209400147ab8016208c00147a98016208400147a78f5a001a3d2c7ab000d1e8e3d480068f431e9c003473b8f4a001a39cc7a3000d1cde3d080068e6b1cec00747338e72003a398c737001d1cbe39a800e8e5b1ccc007472b8e62003a394c72f001d1b36396800e8d971cac00746c98e52003a363c0030d9a002a362c6cb001d1b0e364800e8d7f1b1c00746bd8d8a003a35dc6c3001d1ae635f80068d6f1af400346b38d76001a358c6b9000d1abe35b80068d5b1acc00346ab8d62001a354c6af000d1a9e35680068d4b1aac00346a38d52001a002c0070d4e0012350c0070d4a001234fc0070d460012344c0070d420012343c0070d3e0012342c689001d0036007868700191a0e007868500191a060078683001919fe0078681001919f6007867f001919ee007867d001919e6007867b001919de0078679001919d60078677001919ce0078675001919c60078673001919be0078671001919b6007866f001919ae007866d0019199e007866b00191996333800e8cc71994007465f8cc6003a32ec65f001d196e32e800e8caf196c00746558cae003a000c0030caa0002329c0030ca600022a2c5450011150e2a180088a831504004453f8a7e002229ec53d0011133626680088997132c00444c989920022263c4c70011131626280088987130c00444c189820022242c4850011120e241800889031204004447f88fe002223ec47d001111ee23d800888f311e4004447788ee0022239c473001111c6238800888df11bc004446d88da0022235c46b001111a6234800888af115c00444558012115400544538012114c005445180121144005444f8012113c00543db87b600121ecc3d900090f5e1eb800487ab0f54002434f869e00321a6c34d00190d2e1a5800c86930d240064347868e00321a2c34500190d0e1a1800c86830d04006433f867e003219ec33d0019089611280048447088c00242218442001210fc21f0009087610e80048437086c00242198432001210bc217000906860d0800c833f067c006419d833a00320cdc19b001906660cc800c832f065c0064195832a00320c9c193001906460c8800c831f063c00640f3800203cc00440f1800203c400440ef81de0032076c0ed001903ae075800c81d303a400640e781ce0032070c0e10009037e06f800481b7036c00240d981b20012068c00501a2001a067c005019e001a066c005019a001a065c0050196001a064c0c90009031e00280c7000d031600280c5000d030e00280c3000d020e0028083000102060068081001d01fe006807f001d01f6006807d001d01ee03d800c80f3003403c800e80ef003403b800e80eb003403a800e80e70034039800e80e30034038800e80df0034037800e80db0034036800e80d70034035800e80d30034034800e80cf0034033800e80cb0034032800e80c70034031800e80c30034030800e80bf003402f800e80b7003402d800e80af015c006405580aa0032029c05300190146028800c809f013c006404b801a012c0074047808e0032022c0450019010e021800c80830104006403f807e003201ec001007a001201dc00d0076003a01cc039001900de01b800c806b00d4006403380660032018c031001900be017800c805b00b4006402b80560032014c0290019009601280008047008c00040218042000200fc01f0001007600e80008037006c0004017802e000200ac001002a000a009c0130001004600080110005) (ReplayFast.packedGroup 6 0x215c5a14e779cf2144a474c869104e39da229c4531689129625288e89cf723e44858d2f1c56205a73ccb490f5a1eac67184f31c1313d45a18b35104e382273bcd65168539d60cb813e9ce72d2c4a688e98942382a469cb1d1632234c4748d2e9ce32d0c3d687ab0afe290442b4e6f8f561ea432a895110d220ea736c2630c5139ae42d8b429cb30ff472c44ab894e12ac7054d659aca2cfa734c8231096199c42e4e679c0a2d0a732c869106d398e211844b0735398659a8e1b9c362d0a728c73516921cc45938e5109561b1e3638b3e8ee32824517457f968a21cc004857f0ee228f44ef4e5f96863804430885a9cbb1eb43d58b4310ae262c4bf898916922cd470281950a29396e37f86a29cb30acc1cd4e57822e074272ac2b31ca7015c1934e518e621cd459384a71691393e59b86cf164d393614e828e9c97209c52f8e49920a24ca723c5bf0a39391616583ad0735390e0238b2e9c031eb43d58e0099f71e3467d4e41930205a271fc6df0ded386e4c28e1a9c7b1efc40e4e3b808e058271cc2b31c6f24145a14e3581d6378405d4e3399d6207a39bc8130e6e2052718cb3f0f561ea44a5886b106938be59f89511162382a716c98b10ad38ae58e8b1919e904ae59a800110e62c9409586e69a4f2cd43b7c1951a4d1ac6358876e9c530b944de4e27969226c44db886716820bec2748967169938965a088670f5a1ea426a896b127e2cba711c6f11c431b3c5974e1f8f92205a087c107021d28fe5a68b4910ea21c44db89b11c0e219c4ba485f90ce25a44da485790be19c442b4a35946a28fc4d84e1d92fe20a442f4e1b8f5a1eac5a188291c113866335885c9c2f1eac3d48e16929b2d2c2528b49095f25344a784ae9c2f02041a58e15906e2cfa709c78d0f7e207a706ce0d1679384611c8199051d383e52e87ed103d38360c9825f0521382e3d587a910662cfa704c66510b5381e4b584e916811cde58e8b190e6e37c2702c7ad0f52136426d84dd16822cbc411893e9c07098c1198dac86af0d5c0094e0190ba2d0a6ffc6f3164d37ee59a84f30c5120ce419867f10711dbe3b78dfa9bfb2cfc3d587a9001a19f441b4dfb80022c7434d4df98f5a1ea45a08865109537de4258b409beb136c2884df38de22c9a6f8c6b90d4537be33b88489bdb19cc4254deb8f561ea4040834b1bce20e459f4de981da20843d580b3077202944494de7869e0d2c5a48945167d379659a8de3964e33b60c88cec9bc314842884ddf89b22d026eec70f165d376e58e8b191bb31f7c3f586a29baf136428e45058a06141459a8729136137563c78b369ba72cf4539881498ff0ef463f49378caa20da49ac9370d0624d26e8cce31691373e367897499b31b14539800f12611a6e052869a88a720843d589cd11fe225a228c44f08a2114c6648cd119ba333466a893b927633626b1c3451ac5373601682b70595372e3ca8d9194b2205263fc56f014636442ca4395872e0e541934c7598fa31fc63a4dc98ae20d4c1d14dc786ba0e8a6e2c4a1094a20d2348c7530d221d526e1c94714da26ba6e0c6bd121624ca6dfc6e5025d0ee607683b89b7b13cc28a4dbb8f2636e64e08a049b6f08046dac5550b25130628884c10a2536b60d0829892f729946d648c58e1e1c5c462897a9b6714cc29882fb00ce0b226d8c34d09b20a941f785e30c06183c16480710a2136be07380e91aa536b63e488129b57195c3e386b481a7032406980129b5317042e185c50b8e117622b845d0191296e0078a73136105a60078a5b1361058e0b1806b02d1369e01189bc9b4b08cc07785e30c1a108214bc94714aa26c214ac29500ea0a5a675c7b10f821a8a5a8c72d14d62cae3e4881e9653003c67546c7801a19f436341078da2041c59746d78cf219cc363c7a90f5620d2258c6c7165e2cdc08386d6895f12c459484af165512c625884b316a1368e35d86bf0d45336e0cf84a7027d265e2518cdb132e26d26d0c0ed0786367e04580b09b3b0acc1934d9b85b60b2a5fbcd2709ee2fda6ccc919120a108a6cbc6110bc536562a885929b2727344ed85949b23168c05942c38586004a6c7c8cd11be34ba674c8a519d136362c985bf0a21362e02b817a9b1305046c3c5a50b2536161df8d629b07139c6c0c2c9062a0bea1dcc3b91aff028c0594d2780ae349a6bec34101460ff40598433084535ee4e688a913fd35e648289309aef149c0a04d75869e0ff427b84230a76145267ac7b50f9a1a8a0a6c013029a33d26b9c3e90aa2178a6b8c73514ba20526b7c9650e5e336a4e3c9c1138e164a6b6c0ef033a081c14c4d6b87da0d1c2104d6989ce359e11c85e29acb0acc1654d63854a0b226b0c4030859109e21380770855357e50586a2836f07040db4d5d902a1cdc4094d5b81ea05126acc0ed07ce022c21484330161355e06888c89aab062c0bd4d53986630f46238c389aa31f743f286a296a7022c07a80b102de05824b9c97301612cce07a8b31835e06ec09f4973837206ba346c08d0d1925c65188a2f10a225da44ec893113a2252275c97112e613aa4bbc97709d713ac27184e1166113ae59984eb16a5353e0f5856f0b2935362bd81610c7a18a26a3c4db1a8d352e32e896f0e1d216648288589a9313cc2894d4782c214a42884d458a7614426a1c5bb08593506131829088cf119c22b4d3f89be))) ((.seq (ReplayFast.packedGroup 6 0x2d240d08b1d16321e544a88b3f069a3ddc3f38ebb103e183c29882531b620f2c453891f12520b2c6b18b4505662d045a18e01119a38143318f7999d6178c2ad8b369eef2d245a58951167e0d345a381a116763a4c0f38f7308a60ec458f80a31eee03ac0594f778a4239da7b9cb4903423dcc7bac0eb163d3a4e5a58f751d2603ac58f4f75967607a458f4e9396761e545a386c5169a2d240d088711ee636c440f82650fda04ac7ba8299046608e459b8b2f1a321b3c33f867312621c3c43684dd1d26237c4624f75967e2d241a6852f1ced3dce5a48b3f069a0f2c4538b1f168a028c71bc0b30a4239da6d8c25316922cfc1a68b470d8a2d340d08453076236c459784db0a2214c44748d651c6e24c26d8c6ad167e2d1c3628b4d16921efc59b855b1b622d0443288cd1d2624c27b8c8170f9e05827b7c9650e1d0b5e16b807a9edb2d044b188469ed7015c14dc29b00f53da60cc8b2e9ecf381c7b2c96905f538763d687ab1686241470e4f6388163a927b0c98713653d7e333885a9ebb199c4254f5b963e080c1058b370f86206a750c6731be50fb61f68ea09eb31d843aa4f578caa37ca74fcb4d10ea002474f4777823a1dda7aac6cf1be53d4e59388710ca61a0c33f881f0de23d463e484b09e9f1eb43d587a901020d2c1a08347167e2d0c5a088471096199c36b899910b53d3659a8647882e23dc5a182b3067e140c02b86469e97199c7004f498d663bca19ac33500f53d1e58e8b191266370469e4f4592c2109c1a08f43881638027a0c0ed168d3cfe2a68b2e9e7b199c42440a996762d1434b8b2300062c5c58d80a89a6f064c69b4f3b83262cd24b0c421168d116630b8598812b2c8c0018b17163625846d48459012a004a79cc67b1a193cde39e87b10f5d340e32a8d029c6338c459f4f358cd61c82799c7490ded3cc659a80570a06064c133817a9e5f1eac3d48835167d3cb636f86e502822c9a795c6d302c13ca639e87508f77282c3dd8a309c77139c71d4f258caa3c923a3c7e7103e1d1c3bc4f278e7a1de2792c7ab0f52252c41d4f238eca1d42790c19304ce0a4a78fc07f0e6a1ca478382909e3b36a43184f1b8c5a06143184f198cd6380278bc7ad0f56261c2818e789e2b17142f44f1396860acc5a24f1184a6207a787c6ff0e4d3c360cc822f051d3c2e70385e29e13386c783c26716692586591800312c11b665a688750012172450a4101964e2cdc4388653164a040436c44bb89761eac3d484a109462cfc593886b0caa20d2782c2331db506b658f82110efe1e140588b37164e067c0d640a9802602b40544f0395ea2842780c5931dff168c0584a5594aa273c50241ad8f0e1e145a58593035a3bf2718c6551c613bf609f8b269df700ec01b80351c622c9a0b9cb2f164e0a4c0b081650da605cc76b86f882c705cc0b14edb9db62cda77cc84916813bde4af8629082e24ca77ac6d50e1d3bce0008b45163e2c7434c4ef19686241442b4eef8c9e18a2776cd651c6d3bae59f89451c153ba65938e75165d393e101820f1c9d3b9e36f87e30ee93b9659e87890406083c59b8b270e623492771c2030b253b86367870e9c5b24147164edf8ce61c3a76ec787139e29645024edb847208fc59786cf0e993b6633287209daf1b7c59a454d8d9e1efc3a64087969a2c7c5a380ed084210cc3068b2300062c5c58d81fb0466369405880b30bce1534043809f098a26f276ac6cf0fa21d32769c69701513b3659e877f00fe067c0cd8195164e2cbc59a86df0fc63b32768cb351b7b06546de4ecf92822cfa766c7bf1a3219ec40e445b8092116c22b4ecb9046216a4a0c7ad0f52136426e84db12813b265a38b4903420d3c7594ec78dca050249bc4f309e23822375cb491ce621c443987ab0f522cfc7058869126e256208ecb35164e00044398b25023a1baa762c9d30d2e224a6e8cb471692068407784210a76374275cc7f71d71336e66d8b268e4713e427b8b350dfe1c8a66dc03919b53b0e5a4807f0e5a144426d8b2e9d832c7458c8d509d7f29646844ebd94ae273c4ff4ebb96921eb43d485110a26137426c84db1c0a2d045978b430cba1cac27c84f710922cd43388eb98dbe1c8275bc68310b53ad625484a513f93ace5a48eb18a223abe6e88e669d5b1454755c53b08593aa65a38417082224c44138b42913b20843d5889c8dd32c9c0008873164a1ba273ac0f51ce939ee59e8b1d163239ea753cde31cc13a9641087ab112e2d12751cb370f86345a750c4e70bc5227644e8b449d3f17245094e9d8e3e04aa4c3c9870a0e2cd274dcb4112d2211a74cc6b71c01377e70389bb136e219c6ef49ab9c0e1eb43d484db09b226ac74bcb2f127e2d0274ac6030bc5355608b8d5519d93a4e58e8b19121634bc35187b3103d17662ec84569d2313c42798e609d1f1c2c3784e8d96923a2c288807f0342066c60587c9165d3a2e5298b49163a2c64275884d108e137c59787c9145a28243968d30908f1eb43d4884691a7234c529881e9a532cdc6948b2688570d3c2d885bb0b7e1084215806f00ea0b2c18e85129d0f3a1c2f14e8982c22cba743c5fd035d3a161ff842a909b1eb43d484d909ba211e5a088470cf22132374c1230dd139f63d687ab1cf93a0e01c8d649d0308cc123824110261cb45974e779cee2d2273fc6791bf139f627884f51cf3) (ReplayFast.packedGroup 6 0xd3c07781a10a2214ec298842d11d22b7449c40d9969a20e41f48b4b1692036409e803b036e12a4496887911da35d4479cb3f10c63cba476c8ed0d1223ca6bac13d006e2c7a496c4a91c1600dc58f41b7827a03645a48839069e2d341f480ef169606840db83c5084214ec75941b796920d3c1f480ef0342109429d851112822cfc01b8b1e827b03645a48839069e2d341f480ef169636c41e284210a7624b425481b7027a187633d86831e5d04f65a48839069e2d341f480ef01b236c41e284210a7624b40d081b7167e250428a8477169622a45a28b1f095210cc09e8b270932081404383b901662cdc59d80a70f1e273c3a38edc827b2d2441c80d91b622d340db8b3f12820d3c1f480ef078a108429d81a10a2a18745a588a9168a2c7c49684a908661e5470a881f027a1f9c1dc8b3a836f2d245a58839069e2d341f480ef01b236c41e284210a7624b4254844b087e110443c81a1094e2c9c3ca81b70a2a385435f88ef10da39f20dbcb4b164e1e541e280ef169a068443880091c0a39946ba8b430cfe2cdc6f9855b0466041c4e48edd140a2cec44d89d103be2d1472c81b7053138565938b49069e2d341f480ef078a108429d81a10f5a1eac28a861d103e1f9c3f68b3b166a04ac27b84fb0de62d0c33f866b10b518761a78b4d07d203bc1e284210c1a094c30e85e69b6303645a48839069e2d341f480ef169621c400484250c1a10cc29d892d095212ac7058b270f2a3ad44ff887b0aba273c4e689c916762d146ba85e305120ee458f4d7589ba136c7328b2f0cf22b5e3df8ee095432d145a683e901de2d240d085e304a6207c3f68e711aea2cd2496cb4910720d3c5a681a1125a3b3c288442592c210941d78b45139a3d8a496c0d9169220e41a78b4d07d203bc0d083bf084214ec75940d9907224ac49680d9007636c46e040d990722d2c495845315ae0ebc5a48b4d125a3994362834f07d203bc0d080d915be12ac593879513fe3af459d8aa1103e1fb47388b3507fa13dc7564aa1969620e406c8adf12562d242298ad7075e24b4490834f1d25036641c8b4b1256114c1d78b49169a24b473289210d8a0d3c1f480ef03422c8c43a887100062c5c58d8b1d16321eb43d485110c1e14ec28f8531085a0ff45a18e010cd6016c333866300f6370455e82cb1ac60b2415d839316820aa446f88cd1092004c6978f7912f2013440f8aa100921e6406c8e35163d37063d587a91c2920e65a58b4d16922d1c36288391c962d0c7b984a91bc2370401b8b1e9b832d2c5a68b470d8a20e47258b431ee62d242548de1094e2c9c3ca8343109a06847bb88b7116622bc4538b1f168a03ac6e0881f0fce1fb459d8b351d2f07a405184f70166148428a4dc1968e1b147258b43169637845a282b3163e03ac5a6887100122c7458c82531d2e24cc6e0890d11f233ac59b81fb0ab6022c4e480b11dba28141d38b3b13a2028c1cd4e97969a19e46fc83ef054a0b3c30183150bc63a5c2ad8047166e1efc5974f7796961e545a38de10d8a392c5a18b4d08a624bc49a8e6f13fe0acc1d88679121623e45208df9103e0fbc1528f790c060b3a7b9cb49068621345a381a10a2214cc2988e3700ce3a5c49788b31d772c7c01b8b3e9d2f19e443488651bf22cfc1f782a505f538de5a38953116e22cc4538d651689254e5a38453125e21a447483b1167d20e65a386c516962d345a481a112a637841a68db11072129c59387951c6e0f2c453891f12522c7c5a280eb1cca3a4c40f87e70fda2cec59a812b03d2028c37980b30cd6148470084f70a293a4e5a48b4d1cca2d2c1fb81a104a63a4c76e855d0bc6183c73e85149d27094c58f80eb168a2d240d08b3b03d2028c059829d04c60a62732c7ad0f52137426c84db1d2d38de5a58b471bc2129c59387950d8a2d3443880091d6a27fc75e887b0aba2cec4e48e37103e1fb4520812b126219fc3794e37964e2d1c3628b1d16321d24378867f126221b44858cea9bc32cfc4598e0a9b6300dc58f483992a62d341fb8b470d8a2d2c5a481a10f561ea47328b271b6222cc43489411072114c4988b1f069a0ec4436890b01d60814288860f0a42149c7bc80b31efa028c40f8787167536c67328b2712a62d1c3628b4b169a2d240d0887100122cfc1a68db1079621e44538b1f168a03ac1028f7316761f9c4e787871dba207c2ae89c90f7e1d1c59780a709b637840594db196922cfc1a68b47169606842298db107621e1c3cc8b3b163e028c0758e369ccb2d1c5a58e651ccf22cc7374e6596961e544a98b4d07ee2d1c3628b3f1b620f2c4538b451cce1f9c732881e9ccf2d2c3ca8db1168e2cec74981e71ee53996129880116922cfc1a68b4b169a068475d8edd0c1e14c42ae8d651cce178a6d8cb49167e0d344a98b470d8a2d2c0d089ff08a636c475e89cd0762207c59d87ed1ce22cd46b284f70a62144a4a9cb4716962d2443888730f561ea42548f770076254c5938957007222cc732495396922d2c2548f7712a22cfc01b8b1e895312a44a98b3e9eef2d341fb8b470d8a2d2c5a481a110e221cc7bb8957116621a44a08453126221b4485890516860d0c288860f0a42149c7bc8f7d103e1e3c3cc8b1f166e03ac1da8d9e9efb2c9c3f387ed1ef72cec59a81e71bc53de65a68b1d1632094c7bc4f77969a0fdc5a386c51696))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x115a22fc46508ad0bc6231845684fb118422b40c988be115a026c04d0191095e17880c881ab09f4064405d84ae032202cc05d00b1013606a8058809301340244115822a0122009c4bd00250bbe177801284ab095400941a98352004a09ac1350025044e0898012815b02b4009405d80ba004a026c04d002511d62448486889b16f423a43dd889a0f721efc3df07b9038e29280e2831306240714437886e038a072c0e501c516862fa80e281bb18e406e451f8be6037203dc51f00f505b60b6807a886310c403d4309861201ea199c5a100f50306060807a85ab18d403d40278666009a00cc2d5003110be2178018860f0c1c00c40bf817e00625c8cb9117792e3e5c78bbc971b2e345de4b91972a2ed25c7cb9317692e365c68bb497172e445da4b8997122eaa5c3cb8717552e265c58ba2970b2e245d14b8197022e725bfcb7f17392df65be8b8e96f72dec5c74b7996f22e125bbcb7717092e5e5cb8bd096e32e7c5e34b6d97322f1a5b3cb6717d12da65b48be896cf2db45ec4b6396ce2dc25b0cb6116e12d7e5af8b62974b2ea45fd4b5996b22e925efcbdf18512ec65d88c2897bf2f7c60f4baf975e307a5d6cbad183d24ee49d8cdc927b24f46684c0f981e33425f1cbe319a124f649e8cc897cf2f9c6644c0f981e33225f1cbe3198124f649e8cc097cf2f9c6604c0d981a33025e4cbc918952f165e28c4a97872f0c6254bc19782312a5dfcbbf18792ede5db8c3c9827310c61e4bbf977e30ca5ddcbbb18652ee65dc8c3297cb2f9463e4bdd97ba31f2603cc071965300e6018cb297c733545f14c0f99aa3332606ccc51979302665c8cb0980f32ec6574c05996a32ba601ccb7195930066558ca497ff32a46514bfd994e32825fccc9f19312fd664e8c9697e3326c64a4bef992632325f6cc9119152fae6478c8897cb321c63c4be1990231e25eecc8318ed2f5e63d8c7297ab31bc6334bd398da31925e7cc6b18c52f366348c609797317462a4bc998b6314a5e2cc5918a12f0e62b8c4e9783313461f4bbf989230ea5ddcc4518752ee66208c38976f311c61b4bb3988230da5d8cc2f18552ebe5f08bdc975b2f846074ba9980a30025d3cc0517fd2e966018bfc97432fe45fa4b6f97de2dba5b6cbf116d92dae5f58b6a96d32fb45b44b9f97ae2f3a5cdcbd717992e665e98bca972f2f545e44b95978a2eea5c9cbc317712e465e08bb8971b2efc5db4b8b97662ea25c4cbaf17512e1e5d88ba697072eb45d24b8197422e6a5bfcb9f17312df65cb8b9296f72e545c84b79971a2e225bbcb8b170d2dd65c18b7e96e72e045be4b6796f62dda5b2cb7b16e92d865bc8b7296bf2d7c5b34b5d96ba2d925abcb6116ad2d6e5b08b5a927b24f45f24be799a62f966678cc697c7332c6634bdf986230b45ef4be1984a30825efcc0d182a304a5eecc1918252d665ac8c0697b72d646044b6f97ce2f825b6cbe517bd2dae5f28bdc96d32f8c5ed4b5f96de2daa5aecb6d16d12d5e5ae8b5696b72d7c5ad4c15983a305a607cc1b182d30366138c2296b3303c6064b5796b22d5a609cc15182529465288d2c925b1cd470746dd8d8a392a06cc8271c91021e04380d9125a04ae5a4834f07822d341f480ef0aa2068409584210c1a14ec36e8b3f128236942f18511166e08e44a684a3165e2c9c3c686551ea91b765a68b4909421b747028dd116852bf604680b0925b2bf404340d9810e2d1c06c812a907b399c59f4839806a2c7a095c61d16922d340db87ab0f521b7459f86eb107a04ac3a3c4a31b8a1954593412b96922d340db861d0dba1bac59f8b1f041622d42a881a10f5a1eac0958593068616fc5a18e2d0a311b762a883c7069a1284095461d96922d340db887510e20fbc1fb8b411bf2211c32e8978836f13647328865168104ae0d085110c1e16fc2f182890b25036657e8087969a2d240d08b4b107203bc1f4834f01b221340db892d078a108429d85110952021c01d812b1e5e1a0c58f80350db904ae0438037163d021e5a48b4b10720d3c5a680d9109a06841f480ef036e24b41e284210a76144425484330c1a021c59f88a9163e2d1470a8b3b0fce1e1c76e855d0bc6094c30e881e810f2d2441c834f169a036442681a107d203bc0db892d078a108429d85110a2a11dc5a584a90c1a21c40048497094e2c9c3ca812b0cf637cc0438b451146226c502855d0bc6272411c8e20810f2c7c5a683e901de1084219860d169638540438b3b166e3b74367855d1ace2cba095cb4b169220e41a78b4d01b221340d083e901de06dc49683c5084214ec28884a7164e1e5424b851508ee12a4306887100121b7432a8747168a228c44d8a050aba178c4e482530472207c59787e70fda1b3c59d812b0ded1d1e58f8b4d07d203bc1e2842108662d2c0438b371c2a2cec4e78edd0e8e220444588c09c2b07a41dc46dd96962c9c3ca8b4910720d3c5a680d9109a06841f480ef036e24b41e284210a761444254843b0c1a1bcc6f986dd1b63207c6bac7e70fda2a860958b3a8dbb2d245a6884d034221d443882530bc6156c59b86dd0da62cbc4bc8161008e211a496c1b716922d3406c884d10720d3c1f480ef16960684212860d0a76144425484ab1c162c9c1df87951d6a27fc2ae89cf139a36942f18b3b166e08e45508b2f0cf63d520dbcaeb107104f61d786c51692) (ReplayFast.packedGroup 6 0x202c5208635103e3df43f689510caa2cd479784f70dc720945a14635967e1f2453b8b2f12a2195426f88f316810ebe04883c3163d0c767be8158827b2d240438091069e03bc59f8a530d8a3784459886915be25442298dc1075e19ac339831d127237e456e83e7085a04f4219843909be2b847be853796a22cba18ec3af164e1b140778a53124223944a98e0107fa10b4219843915c2056653b881e81232cfc5298b1d16322d1c3628de1116621a4254895108a637044988a51125e2c9c58f866b1216238c4a9820501d60ed471586a3103e1e3c3c38811166e2cec25e81491cea33b45978f0f1669023e5a5808714a62d2458e8b19069a18d41df80ef063a28842318159109a211c26f83e7054a2cbc4b087c9086628ac5168ae1137e270c4e08a0b141234e459b8da30122023c6d58e8a82b3288418e863501de0efc5a4834d1696021c52981a10f5a1eac1f5896108662b8440589110952129c29b8b270dc6207c6ba81590de62d0c33f866b10ba291442d46e3894e2c9c25488710ca61f0c3e486e309623d5a0accb27087a10cc07787f30fda35d459a86f700ae05f42188b1f02b2252450ecb2f122f1b3c59b46e389522d2c5298a1d1d6a1b8c502480b88c6294c58e8b190d06202c7328b1f12922cdc4e08a31141621bc6d1491196920d3418e8635077e03bc1f589610a7606842898b4b08662b842218439010e294c58e8b190f5a1eac5718b431316215c48889171c56207c7be8d2f11d62d046c28a8714812b8e5a4834d063a18d41df80ef07d6258429d81a119c52b8610a881094ef1f0c3e48b37165e07e473a4a4196962c9c4a88a4094430c7431a80ef077e2d241a68b4b010e294c0d087ad0f5628841b384a9094e2c9c51c8515148219b434184f11686262c42d4a4196962c9c3ca8a530f5a1eac2788b431482262c42b86551222245c3798e2b1b6129065a58b270f2a294c3d687ab1686262c42b8911122e244c715881f148228144ff89bf118128e60778b4b0a4214ec4b0842307ce28a41fe8b45139a36ec202cb3712922c7a1b3c3bf16920d3441087ab0a22148429d853112c2108c1f38a29080e10141b383fd168a2734454889686cf20843d582c905520d9c6e68d65168a27344488b1f017202940544a2996821eb43d587a9168636647344a21863a18d407783bf16920d345a5808714a606841f58961086614ec28884a9094e2c9c58f8949166e27046dd8edd139a2cec70a8b44929307ec6d045379696129c59387950952294c43886530a6e19543798df31aea207c469c7c31ea114de25384a909e214da371c9cd10f2230229bcb4b164e1e5452987ad0f562d0c4c5885710da245c4898e2b103e234c52088c113fd0c7631a8b4b010e294c5a48653163a1b145748ad10dc6129c5938795063a2b8431c84df165e1f245a889531d1628ac0658dab138229dc345431d96962d2431a86e3094e2c9c3ca84a90d8a0d340438a53034221c432989490a6e145457185f509ee2cd43f68b51103e2cbc3e1831d09623a846fc431d957a03bc1df83e7054a2b2418e82cf062a249602382fa863b0c5c18e8305088a10b22fac7ad0f563bc229bcb4b164e1e5456883bf14a621c432985210a6e17d44e189c1166e24945a086391bf225bc3398957896237ca492c3bf07ce0a941b9808b163d1b8e3628abd16920d340438a530dc60efc3d687a91ac62d0443288dd1096199c4ab8925114e380450fcd651689255e2298eed127118d65a4834d1696021c5298653163a2d1c36286350dd212a42538b270f2a255c4a486d710021f843f687e715421bcc33f8673126624bc7a38b1f148222bc0658dbb0d6a02343454957964e2d1c3628a5308c618e426f8b2f0f922d443f687e712a62a8451686f3147219fc4994949969612fc3628a531292254c185881f143a17d24a9cb1d1632233c4718d2e92931b1458e8b19119e239446e88e3168234bc1528b5105f6011c59748118f1e2c7c6cf8b368dd32d1c25f86c516920d340438a53034204ac2318639054a1b8c16982c9116621a42298e3912611b8e5a481a10a6239da370c0eb1b3d18e65a088dd108d04ae5a384bf0d8a2d241a68a530256144445988690a62114c4a9893111ba24145a08b43054a0acc169463596962d1c25f8b49069a021c0d08ac5036e04ac25484a7164e1e5431a88a7163e2d1407586390dba2d0c36b87ed0fce2cd474b8b3a8daf2d1c3628a53103e1ed43e687c31ea63d1a31cc6c514a62c7458c88cf1452238c69846358d8a294c4fe89ff1442287c40f8a41126917d65a58edd13fa2cec4538b1f168a17ce0758525814607a4059412b968e12fc3628b49069a294c28885311ac62d0446e8e370dba2d0a043c0871022296452f8b4b02562d1a043cb49169a068443a88710f5a1ea4043800d0cee1cb47288e65165e25e411c85bd0a4a15442f1860f0a220d2477c4525969a021c2de8731164e2d2c2c380390a4916f633b800d0f5a1ea41f783f71bed161e59f86c7107e37f2292cb4b169a021c3968b2f04721cc459386cd166a2d240068e65101a39444388873069a3b0c30785270bc615742758b3b139e3b74501882f12ad13ae0f38cec897f22dc1d88452895312a44a644bd8dd22cea257c6d7167d122659384878dc21b8a232c949095d118e4b384ea88af161c22b4461897e))) ((.seq (ReplayFast.packedGroup 6 0x20144b083eb108e118c28885210b7e164c1b480b1163d201659384330b7610e44084407827a2d1c07780911692023c04381a10f5a1ea42038207100a19d434186e910172d04403c84910a2212a402c407027a2d1c0778b49069a023c1e384a10122021c52981a1100a202c40f87f30fda1f9c59a8b3b022e201c42384630a2214ec295876f1451201e5a380ef07ce2b8c4b08a8708720c72402c08f080e081c58e813d168e03bc5a4834d078e1284048808714a6068458c83eb12c216ec21c853b1b6e164c18e8511166e15445478a8708c61f0c5188ae3103e21bc5a088eb1a5d101e09e8b4701de02445a4808f010e294c0d087ad0f52201c20386750d0620147ad8df70dd32c7c5a38b49069a0f1c2508b2300062c5c58d83e7054a258421985bb088614ec05880b30b2a164c16985130982022423f85530a8e369a203c807027a2d1c0778b49069a023c1e384a10122021c0d0887110e61ba44238a4108c614442df853b084629dc5148407168a244436e895b105e3a946c989d903d62cea488cb410f5a1ea433f8dec8dd304f45a380ef16920d3404783c70942024404381a107ce25842dd853b0dd21442403c13d168e03bc5a4834d011e0f1c2508091010e294c0d08b2300062c5c58d83eb12c210cc2dd84430a76144428984c1100e201458f8f5b016202cc2ca8593011211fc2a9854706da26f401182d2900f0f1c58e8b4701de0d341f589610b7612845298b190dd22d0447588d51a5e34cc7ad81ac8dd32c9c5a380ef069a0f1c2508a5315c6137c32a86e1965e1f2440f87e71aea2cec68c81eb035b36d459b413d96920d3404783c70942024404381a10f5a1ea40d680ef157a04f410a83af164e24446b182c905962d0431c886511ba118c4258511009616fc29d807b0b2628a418f836508590ebe10a878d163e2cdc2aa83af129104f643988711692023c2508091035a2af44ad86c5069a0f1c04381a1027a39dc29385311ac637e452086730dba2a3418e46dd94a621c43298b270de637cc6ba8d0b096106b6362808f078e2d242508091010e294c0d086e9040e1b7440386e115b62b740d680eb163d2b765a4834d078e12845a086391bf22194231865b0a223d1c2df8a0b0b2615442ab8a2e95b7081c3c68b1f166e03ac4fccdb701163bfa370cb490342021c04780910dd21b7410383c70942294c46e8b410dc206b40758b1e835b0a943628b49069a0f1c25089111ac60b4c43481ad126223fc4828f12835b2d241a683c70942229458f8b4518fe39dc59d85210b7e149c0d6491185b216c416d88118b2a36dc0a08b370efe2c7c59d81cb839602ca370ca870f1a358c58f8b3705b21b8236ec6c516920d342508a53027a1b745a1880b103e1fcc3f687e7166a2cec08b8bf690172d241a683c709421f343e18e8d166e16fc6db46e9811e0f1c5a484a101222c9c0ac82150f1a2c7c59b80eb0daf022c2aa8f00875f168c2c94159964e1b145a4834d011e0f1c2508091010e294c0d0813d0dba2d0c0ac87ed0fce35d459a8b3b09ee144c2df83af1a9e1bcc5a2867f11fe24ca1d7c87110e6256c434882f125d05663628a5310e221cc36b881f12b61ed43e688691e8d04f63628b49069a0f1c2508a53163a2c6446788dd11c6254c6998b411eb62d4459b8b2f0aaa137c6c64091811e021c048813d15c227e44fd8e0a827b024401b8b1e81232d24047808703420564048813d14420ebc077834f0dd2128c5488811063a10e429389610a222b6c1f38ae8863b294c18e46e9967e2c9c3ca865515bd05665a4808f010e06842508ac3078e0d3437480ef15ce204456e8ae31682202c4888a9102b20d9c574caed108d05660778a53163a2c641f588eb11aa2584697843902b1202e5a087ad0f5219d4341880b10952b8e1f38d6308862582405c0ef010e2d240d083eb12c210cc29d880b0a212b7657380ef16920d341e387ad0f5219fc3398add12c22b6c1f38df695bb19cc33f8b49069a2b0c25081a10f5a1ea4221853b1b0a14445a08aed109124460438b49011e1284374834d078e2b9c40880ef1586294c58e8b1912220fac58f89610866110c4a48d85166e2d043e188eb11aa34c2488cb27010e2d2404784a10dd20d341e38ae7102203bc57d8a5303420d9c4888aed100235d451589f10de5023e0438b4b011e2b745708795163e00d45934ae180762b7c01a8b1e95bf288459f8a53164e254479786f31aea207c3e18f5295bb023c01b8b1e94ef258453b842294832d044b78846916f1f9c40f4635916e12fc7378b3e811f2d2c0438b49011e2cfc04880ef069e04f41d786350952382c4548b45148210cc4b0842307d629de1f383fd1451290658f8b4b1c2a252459d8b3713823b7231acb4b011e28845a48087027a0ebc048834f102218d2510cb3f0cf61a0c6e0883f1e5d20460778215100e1e3c3ca8811166e04045938149086639d44b08b2f07ce352c5a046358c6a2d240438b4b011e04f41d78091069e03bc52989110fe61fb43f38d75166a2cec5108b271efa045c21c818b0ede25841f38a28944303bc59f8b4b12a219546bd86f31e5e2d140f38825163e35f45a1491196920d3c529881f0f9a3a3429d896108460f9c2018a288c6b2d240438b4b011e04f41d78091069e03bc59f8a5303420fac4b08433087214ec57085110a26) ((.seq (ReplayFast.packedGroup 6 0xc7c59f8a211bc221a445989f11262242c09e8e77163e14bc290828f016602c43de80a30116023459d8f29166d0d665a48349034208542988e7686370c6c0758b1e863f12fc1528b49069206b415982d30a6239da18dc03316920d240d0831b1ced0c7612a824c86370c6c41c8b271cce2cfc01b8b1e863714c429081ad14ae085459380cf167e22cc58f8205076a02cc05880a301162cec59b89cf04b7270450140cf8a6214ec0d68a571646000c58b8b1b0f5a1eac15284bf1ac60b4c47488b305660aec5a1890510ba19b402d8663127224c403d813d11ca10b40208045019e10041fc80d2842b18d473381c99ac62cfa0d6cb45114e114a0acc9c1145504f658e8b190257233c47186a2821f13dc59a8b2f0e461bfc333871280672d241a4803103422d3430e81b70a2200cc41c8b27107a00dc58f40338a4e14842978033167e3784459895108a62c9c58f80eb040a0ed4148828f028202cc11980a3014e2cdc59d8783010f273c3fc87750dca0472019c5310a7614bc52b8b2300062c5c58d82a5097e358c16988691166114c15982bb168617d448289891c022cd4336805b126203bc216807b08020fe4020804501a608a412d829280632d240d0887510e221cc0438a530062003433b872d1ca220243988b2f164e02441a484df008e00cc5a58959040e1b1c2888039054a0f1c2df85330a62164c6b185510aae2ad44bb82fb157228aa019cb49010e00c4006867701220d243968b2f1ca206842c38033168e03bc1df808e81231eb43d4880a811f2d1c5a484df07ce1444039c53b12c100ce0188677001a021c01987ad0f522d0446e884a806700c42c384bf16920d343988b2700721cb45978e51010e068426f82a5025614441f38abd159236ca018c087169206845918003162e2c6c0478091027a00ec037807300660854018894d094a128424a84a31e5e23cc1e78b3f164e2d04434878d0f0a2d1c58f8b3716760f9c01780290aaa022c4b08113088210cc2dd843f016e16640e481c5053206cc117810e806300ec4388873035a2d1c18d8b2712b200e4015803111e605641f38b40863706b45a383c100e62d243c68b1f166e00bc014855502b2164c1f583e70b7e211c2318510835b06b45938035163d06b6037878d0f0a2c7c59b8b3b079a00dc2aa808b167e1bac2c988a50b462d1405180b6806704f401d8091011e021c5298b490066253425084a3063a3cba019c13d006600d458f4159968e0f04039806f16922c8c0018b171636346c4b085bb0a760562019c033010e023c18f813d00e601bc01d8091169206843d687a906b22d040d686750d06201a0d6cb41163a2d1c1e08a53169221c44398b190f5a1ea40d688471482118c36e851112b616fc4318593109615442aa85570cb60c6a1acc08f00662d1c1e08087063e04f4039806f01222d240d08b2300062c5c58d83e71a36258458f85bb0a7600bc01481598b26144c26085530a8e11fc4de4033827a00cc01a8b1e80671b14043808f063e04f4039803b01222d2452981a110e221cc58e8b190f5a1ea40198b410c72219446e896f109639dc36e865b0b7e256c0ac85930aa215542ab831b966e1f0c3b88d3282b30f0445a892e8067021c047831f027a01cc0488b49034200cc59f86eb079e22945a28e770b7e159c2ca4033810e023c18f813d00e602445a481a11646000c58b8b1b078e00cc0168159054a39dc55e83e7159216fc2988db30b2a164c16884d109ae151c24189bc827b02445a4808f0f561ea409e8b3f063608541ac894d094a128c1e78b270f1a195458f8b371b8a23cc075808b010221a45a080b1168e0f9c219896086b308545a481a110e221cc1ac8b47078203bc1a783af12b220144b083eb07ce2d0448888f286b3085459f86eb079e22945a28b1f01d631fc59d87850efe2c9c4fc8b36863704f459f8091011e021c5298b490f561ea418d894d09462c9c32a8dc5063b37fc3418d7516561b7218dc087011e0c7c2038b4701de04f40488b49034221c443987ad0f520c6c33a867b0d063cbc1b289588637021c047831f1692101c5a3834f01de04f459f809103420c745a08863035a0c6c4888b7916ae2dd45b18b5c863b0d64043808f063e2d242038b47069e03bc1e0809114a606841f389610b7610e429d8db70b260c742888b370aa22a3c5458a8908c6137c3e18a2b14622cbc437854d0d4e23c21acc087011e0c7c2038b4701de02445a481a10f5a1ea459383590cea1a0c1b2c80b163e2d245a3834f07820f9c4b084330b7614ec6d080b10b26144459b808d0aae137c79f4359827a2cfc593865516ae2d74043808f063e101c5a380ef01222d240d08b630dae2dd45a08b7910c60c6a18fca5303d63d6c3f38b3a86372d045a48b47069e0f045298bdb174e2e845b78b9b0f5a20843d587a916fa06b4423884b08c6012c288807b0b7e14ec2c98961084628a41b28359063e0c6c5c08b91171106b658e8b470782294c58c83eb11aa23ac4b08d330b7606b236bcb2716922d1c1a780ef011e0f04048808714a606841f389610b7614ec28884df0dc1101e09e8b3f01222d2404780870f561ea437586c510d20f3c4528b45163e082c0758747163e294c63f8b3b0fce207c3e186d7166d04f60488b49011e021c0d084a1078e0d3409e8b4701de101c10a83af0dd2) (ReplayFast.packedGroup 6 0x14841fc831b163e3af408ac5f31675023e5938de1035a0ec416c8b1f01d617cc18d8ebd167500ce5a481a10f5a1ea4019800d0cee161c1a68115168e03bc0478b410122212c5a683eb1cca3514043408f8b0e2d1c1df8b49069a19bc00687ad0f560f9c0478087165e14ec3648513166a0b4627d84f71cd504565a480330b0e0d3433b800d0062068443a88710f5a1ea40d684bf0a4a0acc2a68b41042a02444248b4d12f21cac3848407164e14c441c82d105520a9c58f8b2701d6081408a454d835a00cc2c38525056612fc5a4834d054a1534168c2d305a220e431ace67164d15362928b49034214c42a684f7166a1b2459784df0a2115ce46e88e505f515362988b490342144a292c66f001a2d0c4828e0089832c7c1da80eb063e1252200c401094b2cec27c84f7166a3ae43fb86df0cbe3bcc3ba4495963e101459b89c11406273c2928b3a880b07ec6cf42f78fa23b820bcc3530ae60e72019c179007600cc5a082f706ff2cfc479886309290bde0bc8037163d096e5a3808707d629da0fcc037163d00ce5a48033168e0d3c1f38179007607e459f82f704b620fc79788251ba22d0a12dc1f9167e2d240198b47069e068407783e7010e14ec0bc803b0f561ea441b882519c62d0a0fcc179006e2c7a0bccb4900662d1c1a780ef034207e40bc8b4104b62cfc1bf88630a7614444a08b4d012219cc25789f51b81096e0bc81f9169200cc5a3834f01de00c40d083bf04b6021c220843308722c7c4a4820d01662cdc14887830f262cec59381c7028105e60fc8b4900662d1c1a780ef006206841f38087088210cc21c853b0a22144c27084d909be2d340bc83af8f261012104c949166d05e65978b2704120a4414781411dfa1f5c0bc8b35131a1fec1b3870f0cce0ebc796872086cf1b5408041f9969200cc5a3834f01de06840fc8b4106ce2cfc431837f0a7614444a08b4d012219cc2578495907e37021bfcb41167e218c5a3808707d60dfc4888a771b8211fe4548b4486cf07e45a48033168e0d3c07781a104b6021c29d851308fe2d341b3842488ff14ec764445383d22cea212cb410f5a1eac5a1882313163d7c048436799c62d2212dcb4707d20fac5a6836708c6211a0fccb4900662d1c1a780ef006206841f38087088210cc21c853b0a22144c26084e109b2137c5a68b2f149a096c59f81f9115220fc58f8949168a12bc59b8e1513821f4459d870f139e1b3c36a8a05164e082c09f41f9967e2cbc07781a10f561ea47058951164e07e441b8b1f129219cc1028b371dfa1f4477a41f9964e29340d08671104a2d0c27c84f7166a0ebc4e787f70e4207e479643af966a2c9c59d84bd03ce1c843fd829085ef0f0c58f425b89b22d3452684df165e13845928b4701de0d3c1f38087088610cc43a8b190f5a1eac15283bf15c60b4c12d882b105e22a458f8949168a2cdc1598e1513821f445a18b3b0f76262c4e7885b140a199c3328713153e1c0212dcb47069e03bc1f3808708860efc15282d309022b8c26c8b4d149a2f6c5d38ba116de135c0d08b2300062c5c58d8b7104b62d144e68ea512262d0c27b8321056e10c40208135137a0bdc1d78b27166a10e42198b23163e08146f481411b7e2cea1d7c7ab0f52254432a883a85ef27345a383bf149a20b46bd8a070a8e2c144e08d39166e022c58f425b89020a9452684391646000c58b8b1b0f5a20843d587a905660aec5a188251316216c336866b00b619945ab883b08622cd45ae895100820bdc5b18b27137a2dd4275835316f22cec5c789cf170e2e045be81f983f2081c12d8b36810f2d1c4b083c5084900ce5a481a100660854043840707f20eba203cb490a2214641a184019686262c2fa43af86b206b429083af0c6a0c6a1d7c521164e082418f4087969200cc10a8b4110ca00c40d087ad0f56021c5a185f5120a21744c5866d0cd6016c33386630a32024430e80cf069a0fe41d78037163d0fe60758b1e875f14c429d852f00f62d0443281ad14ae12fc1d7893107fe10b21d7c4bf168221943d487ad1096233458c8b1d11be1a8c0488b4d035a229c4598b1f1de60b2416582a9057601240f481fb16762cdc4e787f51e4d01265918003162e2c6c1478e11047a0122043c08701d62c7a1b2c35108b9021e0438839164e399c59f8037163d021e5a48033042a06841a185110a62149c290852f035a00c41b28b27163e08141da80b30146050414880a7010e2cea08ac5270a5e2c8c0018b1716363bf41478233047a2cdc36a810d02260454028807a86cb06b431a8e671ac908560db8b4d08c618e2019c1ad169206841a4803306b239dc2908531042a2c9c1048b1f01d60c7a1acc839164e399c75d431f963e0ed405980b10146022c59d8783166d0c6e3cd878b167635fc58f4033806620e45938e67167e00dc58f403386362c4c019410f8cd6033e59f88b31b8100ce01980eb163d00ce0198b490692295c0d087ad0f56043c5a18e77120a209c42e80cf0cda2cfc4598930821f0d6418d8a57063e043c59f8a2110d23042087cb27040e06b41d9803316920d2452b803103422c7458c82a5019e0acc288851305a6118c0db84df09ee0b845978b3505220a3c3eb87fb145628b408789f31382282449a810112161c3c32b86a2863f0c6c1ac8b27040e06b41d9803316920d2452b80310342))))))))) ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0xa65a48049168e0d3c077803309520684593808f007600a40fc87930f161e6c59f88f31c162cdc59d8b1f16820f14454808b07ce2d1404380a3086602da014c0610076019c5938b49168e0d3c2548df3163e00dc017802907862cfc4798e0b1e5e38bc5a088a9104a0f9c5a28b43010e0ff42248445088e112c29d820908d214240ba832908f60bcc0b14209968a2d0458b8b231636000c0098b490952145417d82ff08ee13bc2368317137a12d41a98563074505d66828b4282c72c8c0018b171636134426f89bd165e0d4c367837b0a9e2cda047cb27169201245a3834f01de00c404781630f261e6c1d78b37163e0a7421983c31e1a258459783eb07ce29020b1cb4900660124593808f02ea29345a3834f01de12a46f9816308c62c7c1e182091682211c1f580870866252459b811506fe12846dd4115822a2c7a104cb1f168e0d3c07783e709be021c59784330d9e08220baca4d168e0d3c07784a90cfe19cc32a8091167e2c7c1f384a1077e021c2198949166e36ec08ac9cd139e04545a24163811e29345938b4900922d1c1a78033095206846f986f302c62d041bf84a1077e05d428a84f10849099633a8683012105d65a380ef0a7628e41f5896082c729345a48b1d164a01245a3834f01de00c40d0887510e200241f38087088210cc21d853b0a2a058c58f894907862cdc4e086cf0da62cbc023843102c2059c3ea817512e22cd450586df167607a4059829101620704046873f0ea105ce15982ce82c7068417c86270525023e5938b4900922d1c1a780ef006612a401881a1169a0fa4043844108660ebc0478e6509b619fc5978df305f21b3c1478b3703f62c7a047c08f168201245a38b27169203bc1a78b4d07d2021c21983af0a7610ec3068441006612a401881a110ea21c43d687ab0f5214540b1867f0cd619cc32a8849167e25e41df8e5f163e252459b86cf01de06840048b1d164a13dc27c8b351d722cec0f481d5016202cc148823f011a070413287550e461cfa0b1cb4d164e37cc37982f90bc60a4c0ea855b16762cdc36f86d30d9e2cd40b18b2e811f01245a38b27169203bc1a78b4d07d2021c21983af0a7610ec3068441006612a401881a109b21454047847708860d3c3d687ab0cfe19ac32a8b3f092e0efc15282cf1cbe0a941df8b1f169a136422484330c1a0fa41a780ef03422c8c0018b1716360acc19084f709de13e415b8b4508622cd44e680411d7226f459d854b03d237a42f688a30a860dea047cb4d164e37cc17c85e303aa156c59d8b370d9e2cbc023817280932d2401984a910ea21c43d687a91bc2129c593808f1682085443280490cee1cac12cc09112f22122024cb49006612a46f08049006e2c7a024cb1f01d6023c5a08865169200cc2548de1094e2c9c0d683b10062068418d865304b22c7c07588a7011e2d044328b49042a00cc2548de1094e2c9c1a684a1035a0ec452b81a110e20124048804b0ce619746f984b11b76273c4e88b3b0be6028c1d385210182145421282b3064a0e6a024cb1f01d6023c5a088651692085401984a91bc2129c593834d035a0ec40d0887510e21eb43d48049168617d4482898b1c02145433586670a4237cc4248405122e25e2024c61d169a096458f80eb114e2d240478215006612a46f084a7164e399c2458497069a12840d683b114ae00c40d082b306f22cec4e78a05094a157428a852f0c1e148429585310bc60b3c17c82a91be61bdc33984870dbe2cd43b7805704fe01ec059809f00910de61598b1f01d62d045a4834d076206845918003162e2c6c2f981e901460a7416c83a70a4238440bc81d5059e1454597823d055213bc32e845b137a01440604259811e2d044328b49006612a46f084a7164e12840d683b10062068424a8b1f01d6096418dc7930f161e6c18d8b3716760a7478681d5165e08cc32e826181222d3212ccb1f01d606b45a4803309523784159808f042a122c24b834d09420ec452b803103422c8c0018b17163627fc75e89cd13a22cec2f981e901460a741d38521052205e41cd81d50a2a0964130840d064a13bc22e80db0181075614781d505250be611982391439023e5a48033095237842538b271cce0d340d082a5011e1494365872b166a2cbc02b804705f200dc58f42f9835a0acc1d882cf07f20b5a047cb49006612a46f082a5094e2c9c733834d094206b41d88a570342023c4538b1f006e03ac17c82cf05b214c420285f306362cdc59d89cf1b762d340db84010a290be60478b1f169200cc2548de1006e22bc15284a7164e122c24b834d035a0ec40d087ad0f560acc15d8b430bea2414413885d1316016c33384070a2a2c7c07581a11646000c58b8b1b036e138426884df169a2cbc17b8b37080a022c1c180c100820be44de835306f1101e02d866b163e03ac593852100f6101418d80471c462cda047cb49006612a46f0808f006e2c7a047c08f169200cc2548de1054a129c5938e67069a12840d683b114ae00c424a82b3059e0b642034495964e37840d683b1168617d44c48b3507f2125418d878b0f360a747068b3a892b2d0c41389051c0219ac2fa8989164e3af455086f2880f2c7c26080eb0f361252022c041008a034a047cb49006612a46f082a5094e2c9c733834d094206b41d881a1169a06dc04782cf05662d0c2fa898b0a2a) (ReplayFast.packedGroup 6 0x30de2b3855109f2051e0a385988367070c0d94c338e3a1c5a618c7c91edd30be0078baa985b1f2440d446788ce0d52615ca710d8a204a614c2b7059d309e3f68d70984b1f2468b4c2384063682610c00f14ce348260fc6df0f02346260ec2630ad207424dbca5d130226da60dc5690b31306600686830f1e343a60bc09700aa10da60ac09701a530461fe82b30846110c16544b38966366c66f4bfb8dbe3b1a5fbc8170eae20523cdc2030f352fa6179877f19d61f9440a4bd98e5a1dfc71e47bb904e1eea1eac62f07aa18a25ebc7691121048e091848897a30aa40694bc98aaa2f225e7c21d02f92f262d18598978f260c5e341dd83a207740bd876f130605a25e3c4f713612efe15482ce977b01dc03a8512976b1cc45388795175724c4571892e9753209c52f8d7897471fac6d74b9f8e621e146844b9d8c9e16625cdc5a50b292e6603b807500de0b2c298851295c721b45714b958e621bc2063c94b0e661bc2061c0c7018a030c5cc40c7990a2f5c5e78bc9177e2eec0638b9497332edc5cacbe5178a31c45e64ac9805a0aec1654a1595920592088c1410222050a509ca15000a284a5c9c6c514a2242c67a4b918d8a204c3e688f70dc12e3e2e08b2c908b219446e884492ef1b344bb4b89868613c428a49b9937200344db4b718f7e1e3c3a646bd904e198c35e868496df0f041f4842096c7066411c8d4696bb081410686f896af20a439a897f14ba26c25aac0a303a12746279851c90572094415426f84de2742596c62b074a18ba4e8c9d10b8e2cb208cc119009e05ea598c1ff19ed2cb61d2862a82b31f0c0ac497b8e5a25ea595c6c514e21e1c56f4b138e5a1efc1794b058116156c1b94afb8ace15ec4ff4aed814615e41cd4ae994ca204a386c70d15d107f60fe881c95d3092c71d4495916a1b1449788e309292b9e05b8527153d2b8e40988151aba1ab46f8489793aa225a570c0471a7d2406498892f120223d4570496f806a25ba54fc035153d25be0f6896e95c31ab43514121824203fc4de4adf8d9a1f8c40a4a8f904e2a3a56ec0c902612b6e34387b90e7a1a343a84a5797c231c45e68bc5186a295c6a9401d803a00941934ac980be05f255cc00b0aba1d3254fc1ed19d9148e06580e900860fd429149cb93a2272c20a840f01a5148e04282490a4529de3bf8a76939718a478d89d104ea272a353c4a50d4e17b2547c8fd12612a362a585c10bd92a2e01a81ff1ce92a2626f80471a220bea53bc7c31031295e60980c506491d3e3a787430e991f4e3e986a2949b1cf43dc87529473015c1944a2989be249250ec24900860582505c6571cb5120624089bc940f027c15f839a93f30224156837293e703a404280b093e30f8c78a49d98132039c05949d18b8e09bc317422d8bc617b411689cb8b8a034a1adc0b506b60e7a4c6c7a30ff925de6ec8816875f33b40ed83ae92df09c46aa493581162cc248bc7b50b461ef2489c45f05d523c62818e52916b23d4467893490c7241c69d48518f1a2cdc3da8b1e8837240c20d444d8112034a084c109089920fe0738da8907b080c04581ae905b07cc63f425784ae0baa415c6650d0920460cd8df4858707cc26042c185860b02405c5c51013171c069455f8dae034a296c08b0a5a148401a81ff01ea1c8c05881af01d2157c2a7845c900f03a404280b8900b022c0ff80b48ff7015c03d47bd84061ef23fcc19f19e11b2602b86c8880f1c8439388c7080d106e484841b16a91fde3a2877a8feb3544675881c8fb71b5407d8b2e8faf03e407b89bc81c7039c07147bd879a165e2aa85968f6b022c1da87b48f7723dc49947b583c2028c05a479b811602d2005c74d0eaa002c4e5459b8aaa0f3477140bd8b3602f42ce477d822e362a3b8c20f09811d1e04f80d28e47039c04c80b88e270f8c1a88376878b039c1e247098afa27821d9c56707661672374c24119e11b861bc8d5d1be1046e08c811b137919a635b86688dbb092c3e58b2c892b376424a414b80d2039c07481650296034a36bc3e30b8a179a364c411064d1a9e2e089bc8c4f0b94607456d87420e941ce45638d8a29ac2a6c7c905e5150e47a890119d513e62b383b309c315442ce402b8056047c0a0422b8456091422e44a5899e1292268c135025d13061e68d94892b1b145358495120224c2252c5c30bd912563628a6b102e24c43da87cd19e510962e189bc881b232c46d8dd8880f13d44ca40b7832a352205ac0b500de02da200c0bf01750fe62b383bd0b290f1602a809704e6106407143b1986a2ee40618c1286371b7c18d43af84e2395a1bcc8150fb620721a9c7e310390c965e1832197ba2f5462f431b8fc61c82179c8130efa205a168c11302190986028832684b71a5c77342098d9e1efc67d86f9103619d40fec7190e2d07e62b481f30b2905d62b689bc82c719ec41d41158b7e164a043c46300930bdc597403381d600cc2d18404806707f46da4029969206843d687a9006601245a380ef069e00a4006866f0cee161c2538b270d961cac59a8b2f005e021c29d808f0a2a137c2718ef8811f1eb43d582d0805f0fa41f3826080532d240248b47069e03bc01984a90052128c25384ab167e0f144548b1f168a00d4102825b088210cc29d8115080a0c7c59b802f169a29346dc402f9692068401880ef05220d3c4a086270a29))) ((.seq (ReplayFast.packedGroup 6 0x251c5e3807d01d61e5440983cf0fce2cec3f987f11aea01d458e8b1905b20b7c16e87b50efa2cdc37b8ae90da61b3c6758b4d165e23e43868b9b168105a658f80ed168e387439a83cf0fce2cec05183b50fda2cd403b806f1696159c0f981db1c620acc0b48595113e168c2d885b9114a02d4169835f073905a639a87ed166a2c7c1e787e716762d2c0f981db1c6203b45a3800f01460ed407587ff00ee01a403e887510e2253c250816919f229144998b9b12a62d045a683ef09d20a944ba82fb19f60c2c3cd8b36913f2d2c1da807700de35942d8859488ab11942568b3f10d63cba228c87510e221cc0048cc308a2115449e483381222d323c8c07d01de00c45948b468b2f2d2c2b38596879f0f3c5a78b4a879f2c7c4198b4f0f221fc43f38b4511720f3c59d87ff00de01f441087ab01da07cc5a388ff113e22944488b3f13b628f45cd8b41129a24cc0078b49094231b42ca494d967e2d0415280ed168e03ac39887ff00ee01bc034807d12a60fcc5a68cb3160a2cdc67d8b2f09ce36044a684a1147d32ce59f807700de01a41c28387059225342508e2697372d1c3ff8b1d163221946c78932969f06b45a7483380021f9c3f88b1d01e622723c8cb27168a1eac3d48791129a12b459f8833114a2d3e7a08b1e8f231f9c3f68b350fe22d3c3c88b4c969f00043f38b450fe22c745a780f311392d3e3f687e716762cd4593806f03de378c16d87ff0fc21fc41e78b4f01da2c7a5a7c06f00fa2c7458c8b4711fe22940958b3f1ac639fc49948b980022c74079479180022c743c880f311391e462a88b3b164e07bc08b807500de0f3c6c441dd80021f9c59d87f100de2c7441087ab0f1e1e343c88b4b164e2c7c07980ed079a2d1c0ed889d168a23fc4528891167e276c2568b9a83b703b45a38e1d0fce2cec593811716961fcc03a806300de159c05181dd03a225340ed8de28eaf29743f68757184d22ae59e86c50fce1dfc6e944298f561ea42518dc50caa2c9a1fec46309d22d321e5cb3f0102003c4148b4716860ff4159842908860b3a1dbc3b7079622e44558b4e9873003c4338b4707ce2d0248cc0810f5a1eac5a1882312322d0442b8c53187132c66ba8d0c995f03bc21044bf878e0efc5a584bf168d1bf637e8b49167e003433f80810d0600a459e8dcb0f2a35d46058dff190e12ac18a82c88dfb2d2459f800d01021a0c43888730952256c16480290dfa0c5459e8c871815078e0f18592990f2d0451482fb165e13646434cad80ae10c25d6cc0717fe2fd45f68be118e22f345e28d531762231e329800117591e8e463871d0e031e8c3804207833a081c256813e90bf1cbc42f4cab94de1cd44d84ca98e621f0c6dd89c10ea61d9440f4201840233da653c33f1b9924d601a8934994b00dc1598334916f294c45b4ca384c6066414c44018782138200ac015080132860cb804700f525760ff8da08fa726cc4ae89b48e7728ac39d87d2993f258c2a443d78b6616e418183d7073d0cd619a83268a93003c53389ae85a315242b08598802f1b5400b82d0993b19d456b4c9b882232320efc23303be0a5264cc6c514e224c264bc77f04f532562788b42992718a43208298992332345a143bb87760acc647c0a3073617ca646c33f1b39322e34b80b28d87238c361800f14ce24ba388c7110cee1c52644c2db1ac5321e3e48b4c896725142594c8596860cfc72a42bf8ade1ed42d18594804f027c15f80269907062c3be41af81ea09040d74c81832e356a63fc047011203dc15680bf01690e6e1d3839a98fb0c2417d402780a2009c1934c7b943a354a022c2e300891e9e43387a698f31a841d84c7788060d0421146e9832e1ba2420c90f108131ce3c388d193a627fa43bc2a9054e0ae44de484191a221dc4208d5698df0fa42ad85e2809f013c5ef4c6d8b62358a5cdc1ef173631aa5d7c93b181e30325d6cbad00222eba635c1ef19d924d60ff893498d3358c1f38443084d051e0a3859c97c713cc28a406180c2037c059445597c6115449d4c67832e33c2415c6cd10551d5e3ab881698cb3bbc2ca4c638a0e18a2630c55d0bc510de066806900be026421b418382aa060a21bc415086d1df63be8b3487a70d0420186290c960f4a283c50709e6140c5a48b430e6a20a44d84c5d9b2e167a62dc4f1168613cc27a8b350cca1eac3d6885a9873262c4bf85128d37237468040f396761a6c58f4083810603cc4de4c2d966e308c58f47978f2a1e5a489c82918710f6e3788b370d9e2cba01ec03d09920f6c4894b3994ca30b2590cb1f03c22cea3cbc7970f1a2ce46d08b2098b307846d04c5780f201ac4b68f6498a70efc6294c5592d2219c4d74859904e21624c4c47908b92166332898910b1314e03c807500e20f9c628cd85088610823d3c963135d1ce63d387390ea928ce536894513f91cee515873b146505360bd8181009e0532376c6f50dda1bc2078c0f1025d313e2b284910b29313639489851db1312e23284a312f931264358733129625f2461c46512960502373c8c30e3e1b9a1dec3bd0be5311e0cb804708612f464f98bd0988b29944e0815910de28c2476c85d1192208c4764ae98f862ba2621c0ef053131063c98d128cc31aa43304c3f80ae0cfc14d4c3d86863daa61dc0ef05211aae33a892f12621aac69e4a099412357a61cc9851361) ((.seq (ReplayFast.packedGroup 6 0x2d1c52f886904962d1405181e30f2a22cc64c878f164e2ea44868b3716861ed4159814905b20cdc1d3802b16620b4c646832d07420bbc15284ef06a20bb20f1cb1f022a2d2c0f181270f1a2cda125c86919d1078e5a58b1f01da2d1c52f811503ea00c406c807d10421eac0f18bf7166e1e7c093875d0ebe07be5a288ff1121078e593806f0d9a2cd4047852718d505a6018811501b201a403e8b1d16321eac3d48b1f01da2d1c52f886902d237f441b86eb125e24c45fb88170caa06b4356890b11f22e4c59b8b270d462d343da87b70f6625040b787f9165d05a658f887110e622944598b451696049c59b878d050a2fda093c56f122d045606c807d022a12fc0938b49065605a41e88b1e82d300c443888731bfa05a4705411581b201f408a8b491ae203ac58f412781b201f46b880eb163d045606c807d024e04540f18b2f079e183c29381ef0d9a1cc459a8b27153e2c7a0f7c379102a302c5a68a5914be25041258b4b1ae62d1a0f1c11501b201f40938d7100ee01d439681e306f216fc5a689410a21045606c807d024e35c408a807700ea07bc5a3825f079e2cbc39681e306f216ec5a683e90a22109c21589191cc90f3e06c807d1ae201dc047837910222d32047c00d0cde1b3459a808f1779097e0f78b47024e045406c806f00fa1eb43d4860f0b7e14c46b18b4104be078c59784db09c62d341bc800d1bdd078e3968379102a302c5a68a590f7e2d2c59b855103c5097e1e7872d06f220546058b4d14b21f2c12f43cf9ae22cbc12c8379102a302c5a68a590496097e6b98b4a84b32d0443a88710f5a1ea4006867704b107be06c807d024e35c403b807514be205439686cd0e6214945978b35164e13dc0c585170a4e2a7c58f418b89be0852093c0eb163d045608a80eb163d045609386cd06562c9c59f80d900ee01d403e83791ae220545a68a5912822d2c28881ef0aa20452093c32b01b201bc03e887110e62cd409383cf169a062c12f83791ae20a164ac86c683170cac0c5412781b201f452c8587102a03bc1428b47024e06b21e7cb27169631ac0f785511b0d0cae59f80d900ee01d403e87311c6200c41bc88151816372c5a68a5f169625042a88b470a220fa430782f58bc6077612387c50db9062e0c58b1e82d336444ac4127824e062c58f4127967e036403b807500fa1cc4718803106f220546e58b4d14be2d2c4a08b470ade14442df840081b301f43f887e70fda1ffc3f98b3b166a0f3c58f80ed01d60ed45a38169169207740c58731024e13dc06c82f50852204c209832b167e2d347338bbd169616fc1614429876a07d43c688510f2a2cdc2d1859688270f3c09382b30fce2cec58f83b502d207743f687f31692062c59a84f701b21cc46ba8075177a2e64295882f10621df46ff432b968e2c7458c8a5119e90bd63988b4900ee01d4031806f00d201f433c882710ca21a449488e91bf22cfc16c8315067214c415282b310a20cac28b881305ea321a06cc1270fda1fcc3f38b3b163e05a45a4818b0e6207740768b47079e0ed46ba807700de12a41d580d90cf219fc43489291bf237fc59f82a510a20acc0bcc2d9059d03660b48b4909521fb459a812709ee1fcc3f38b3b163e062c39880ed168e03ac1e787ff0fe2018c03e8b1d16320364482890d11f20fcc5a58de10f2a3234409833719d61ed459b40d981b205a45a484a9024e1fb43f987e716762c7c0c581dd01da2d1c1e783b50ffe01f44998b9b10fe254c5a6861d1cca05e45a58429129903660b48b4909521fb459a812709ee077458f80ed168e0f3c1da87ff00fa21d4439899110c2214c06c8b9b12a62d3430e8e6502f22d2c1f9c4a108522cfa0bccb4100ee01bc03488b31bc20acc15282fb062a0b3a093c7ed0fe61f9c59d8b1f02d22d240ee80ed168e0f3c05183b50ffe01dc03a807d168617d4413890501b2262c5cd8953169a1874732851516822cd403b807500c601a45918003162e2c6c3d585330a5614e417d82ff02f605f415682ab054a049c09484cd167e0b044de88a502f1062e0768b47166a01d40318b27022e0eac54f818b0ede05ec27d85f4875712a425384a31bc22d2a0eec16916922c7c0768b470fda2cd43f38b3b0fe601d403e8ba9168613dc0ee8b270956076a0eec1dd02d22c7c0768b47079e0ed407587ff0fe201bc034807d163a2c643d688210e621e545da8e671026219459f8b41054a1bf430e83f3073b33d43e68a091cf6355a0eec16916921fb459a8b1f01da2d1c03e8ba9168613dc58c800100c619a41e787e716761fcc3ff87e10fe201d458e8b4b1ce6159c0f981db0e62227c32a88690d561a120edcb35164e320c54f4169963e03b45a383cf076a03ac3f68b350fce2cec3ff807d163a2c6439a800f02d22eac4978cd903ea07744a988f9166e2d3469787b50116156c1fb88db11be0e0c1b98b41054a3bac71881da82d32c7c0768b47001e387439a83cf0fce2cec05183b50fda2cd43f987ff00ee01d4037807d02d222cc4538b3f05660e74593811703da12cc5e3877d030e0b7c1d580b5059e0d7c15283a11682104c5cd439d879e2c7c0768b471c3a05a44598b3f05661cd41da80eb0ffe01dc037807d163a2c643ca8813073a0b3c1528b411736247c47c8df90d5234ba1cecb1f01da2d1c00787351c3a1ffc3f68b3502d2) (ReplayFast.packedGroup 6 0x9b413980d2824721c443987350e623944142411d875e2c9a08ac9630c71041636687ed102903fe5a3834f12c22dbc1f583e701fb3db45a640d990ce30e45a082a50795023e23284a9169101f607580ed01b2205452f8b4680df01bc0758b1e80df041459d8123169207c45a38a5d011e04545a5807500fa22ac5cf82f3163e2cdc593855500de1f243e781e2814303d449a406f822a2d2c0828b3b02462d240f88b47011e22ac59b8555163e022c07480e700fa29745cf8b2701b235c43c482f3001e38740b4807500c62c7458d8b19162e231c5d88b2310e2000c4398b25169a091c49a80fd01ea2cbc3e387b317722f0c62f8bd502fa1ef44ee806f136633e44bf89811306255459a811d03ea092c4568b45014203fc4028149030e0e0c677871301a608845e740ff811603a40738b3b00ee018c5918003162e2c6c1ca809f014e0e243b98713034a034a050cb370aaa2c7c0458b3b00122c745928741036a1dcc0dc80a70f3501be5938b370aaa01d458f893501ea2cbc07e80ff169a022c70e816900ee01bc0348b2300062c5c58d896912da2d041f780a1036a17f40dc8311037617943cd82ff022214f40d140a1969a2d041f78555163e03a40738b2700ee01d4037806910ea21c443980090a8224ec0fb85e504462f745f68bf517fe301460680a1100a0524185811105fe121431340a19676277441087ab02ea028404f81ee82eb2c8c0018b171636034c05485cb02e907de5a08b27163e01dc03a806f00d22c8c0018b17163617c42fb86050f36044417f81a380421214714417d80fa048c5a48a5d020a2cec5cf8b2703e22d1c04788ab166e04545a5855500ea2c7c1798b4d048e24d407a8b2f01fa022c07480e701b235c43c4800f1c3a05a403b806f1646000c58b8b1b0c22168c2db85a50b5216ac2d8879b022206d401080a91aca07d4456871301a6088c110821d02fa26cc4b4896d16820fbc2f2417d80ea018c4c0898302e305f459a4123811e04545a581051676036403e817114ba07c45a381f7048635c445582f302461e2458f8b370f96068c2aa8b4d098218442f183ef07ee3a6a121c0eb163d07de0828b3b02e207c45a38a5d011e01f40f28b4d03162cbc0d180eb163d07c60768b1e83cb26ac73289a31bbd05c60478105167601f4018817103462d340f281b7168e03b458f41e5822a2d2c03e8105167600c40b880d917b22cdc03b80750a2216fc2cd8b1e8347294c2a64171965e05c40c58b4701da2c7a0b8c0310246297c5a380ed163d048e597808f020a2cec06c807d102a2e7c1798bf70f122cdc1218170811f04545a581051676036403e87350e5a1cc45a48031165e2c9c04785bf0a4e2c7c076820f15162d1c2608b3714be29dc5a64115822a2c7a08bc4df09b620ca08ac10516761e1c06c807700de01f407680eb168e35c475f81ad16921cb42c38525076a2cbc15983cf031614c412c82a505a5041603b806f022a04145a481170f1e2cdc58f80ed168e38740d683b50f6a097c16c8d64822f045c5a380ed163d045e0828b49169605a408a81f700ee01bc70e811711fe2d142b781230b62359412f8b1e82d30f3458f4117822a2d2c0fb81170ad2048e2ca8b4a822f04145a48e1d00ee01bc2d88117168a359412f8b1e822f045c2d8806f039204145a488a503ea2c7a08bc5a5020a2d240078115169607dc39a8a5d01b201bc03e8b41022e22943c88f2517ee2c9c6f18b37166a39d44c08b2f12d226ca08bc5b10b4a04145a48e1d022a2d2c0fb873500ee01bc4388873167e0b241658ca705520a9c15a811712aa378c7208b34822f2d042d585a30c22003c0fb873514ba0364037807d00062c5c3c68b37163e30b42aa80eb011624cc34d881711c22d3412381b50bc6068c7128082820b045406c806f00fa05a459f84bf0656297c0828735001e045c3c68795166e2c7c5a5855501da03ac0938817168a0e8447f86110b6224cc6b18b41042a1a6c4708cfd1699045e19581051c3a05a459f84bf022a01dc0378b2703e2045c2d282db1aca06b45a585690b29045e08a8b2703e20cac082800f0e6a297c0b480d900ea01bc03e887110e62c7458c8de31dfa050459a812313021c84392865f022e2cdc07a8b2f0dfe079440b87070f8e26ec351895511f227d45888cd883cb03ac58f41178e6a01f47ba8756820b045403a806f020a1b343988b35164e023c08b81f11aed0416018832b14be05a459f84bf022a036403b806f00fa1eac5fb8b37020a1e540d68b27163e1ed40a482d9153e359459a88591685041608a832b14be00c406c807d17ee2cdc0f2881702d22cfc25f807700ea01bc0348b2300062c5c58d8b4b0aaa0cb4597818b04862c7c04583a10b46169c2d585b10b7e02d40b08165036a0b2c28b809d020a040c26381a309010e8658f859b169505c6597806f00d22c9c73a81710ff10cb65a587c90f962d3430e81b70bc618442c9432b968e03b458f416982d22d1c0768b1e82d305a452e807d163e03b412f824b1689097e39a8a5d01b201f40758bf7166e07d44598127169507d652e873501b201f40758bf7166e205c076886b00ea2c7458c8f2519b224bc593890b11f22e4c3568b4d0d46156c12387b303c724d407a8b2e82d3045403b807500c601bc03e8b2300062c5c58d87ad02d212fc58f80ed03ea))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x2c9c11c82f9165e1cac6f948d58af239b2469cb2f09be1452077c3ff01de15e41318ce0810f062c04348b98c6218bc20b826707d62cd244fc6670bad225e07788329113121c09845539646000c58b8b1b0aa521fe02d8667086201242eb459d8a8e15842ce41e583ca26b473243dd85c60d441ee43bf868a2d1c07e80ef077e314207bc0f701a52186337800d0d3f1eb43d58e6a83cf06740f3802a864303bc41940c596462c945f08c71179a2f145d98bbb176e2f0c062869f064101260258047009121665a08867169a119c4238b2f1c0e08e46b9485388a232fc603484d96462c9458d8b1d162e2c644638bb1186a304c5e18c5f17aa171c2e285c308a232fc6038bad17fe1a1c5fa8bed17b91c465978b1d16321c44505870e906f2d345a485e70c62381c4c387d2874b20843d583a50836225c5a2483381fa0ffc21648278ba6034a408ca610f4d1ffe5918003162e2c6c16482cb194e0aa415a84d0878f0f1c5a380fd069632ba3dcc7b9141e28c23f8c9630fc11fbe01f842e898f2d1c07e87ed098e33823f6c7ad0f56261c2818e6a8fd31cbc5978b4d047216f433b800d1ad2178c70385d6856f2d1c1a58b3d01de2d2407e84210882098c148404596820a941a28b2300062c5c58d82fb008a0c12016c02d1851019e5a082a5068a2c8c0018b1716360bec182806701b60b8c16782b701a51f865a082a5068a0ff44b28e4305f51f2e1f68e208f8f2d2407e8b4d19f20a5c70389811ae6178c550855d14a91ef60018b1716361eb436986cf165e38ec50e89428f6f17b432886308f230ffc34d46fb967a0a44147826305f22cec36f86fa8f13163c2ae89fc8efb014c12b475f80b618a44848e008ebb261c4da41eb83d6306a3a0ce07151a1c965978b4d1646000c58b8b1b0dae179c50e85c308b91c8676b8b3a8e270b3c15284668e1b1ae474c4707969227bc2ae89b106f6261c1c586288dfb0a946d943c1994e26f20ebcb4716960f042a88b6f0b7613840eb85928dc71eb43d58936883b21d4439841d1a391ade43a887301de10b435b841c8dbb21a4413886516862d0427882a51b66146a20ec41d0806138c1f589928d6f316c4938e7c80e72d1c0d080ef00e61472355cec11bb63dea354c34b077e2c7458c89210d72218c2008b428cd309dc334469b99ae10b2334c56f13aa18a232fcea908350c5e18b83028c730d2c1df8947128a3a0c5934627969606dc72384e08bef2d1c07e83ff12be192c21345f59d0a16ec27c439d92a61fc458e8b190f5a20841ce8d148bcb357458e8b1916862e4470089330d6e04aa2a9c5530a8e26f22ebc7ad0f523be22e5cb1d16320fbc1fb8b411bf224cc32d88628b2f077417c881282372c8c0018b171636046a12fc25f168115c67a58090884b2c8c0018b17163618a45968571084909b670d8b3516822d0c39a8b1d16321eb43d587a904d912ce5a28b1d163220843d585690ad62cec44884b31aa115064c085408adf09dc5a28873001215ec4ef86290fc615362838b34834b2d3459180031636208454681a48a83260c29c427784ee1fbc59a4539990a2cd2292c87300121dac2bd89de83c307845a445179692144c67186e318b513ee5a68b490c3a06dc2f144f7964e1cc4605848506f235d437c403996922d1c1a7819f0f5a1eac28980b719c639f427a8b351686102c332885b104620945a08b3f007231a2277cb49168e0d3c5b7853b1d610ebe5a48b47069e003433b872d075e13a608b8b2e89c71eb43d58403081639e2263c4031e8504f6597813d12ca1bfc38844bf9ac6119a259c7a510da28ba254cb3716662c9a242c8710ca6234a138cb2714ba1cd440f892d0fce2cd454f8b3a848f1cd4123411d823a2cea123cb4714e6091a0edc2710d721adc78b81db1c0112066b18b4088cf2d043d687a912d224fa232c1f9169510ae0038a108853077411c88128827104c5a6884716821eb43d4884d07122cbc32e89691096146c4118c948827211c5208f6d08c62cbc5a4819b0a21100658e8b191ac635946fc8b450d5233ca1f5cb43104e199470043899022066c7488ce483c30e245a082a51451041e5a68b37011607840838e811d0d0bd607e8a19169a381c2ae82f486a71b341a940b7816e2d221e7cb4b04160fe2125c3ff0a0e092c4af8b4a87971b343f1881e875f2d2403f86771ca214440178d2287432d2c10584c0872b2d243d687ab171214546de8e0887132d243d687ab0336136c5c48dbd0a2a2d0c59a84f50cca3b2a196c19b09be0f9c755851086573bec1da800f1e820362142cb4304e70cfc6b241f783ee26ba07ec3eb01f909b64c38f1710b62b8c7ae425f91aa3db2125cafb18c5091e58e8b19185e2d1a121c20b04063a8a110c3ff07d2350c27c40d990d6036210ecc89151507de438800914322d341f48e070aba178c3e289c883eb38c459341f1964e1b7c6ff41ef8fd21f8c6fd41e3966a065427987ad0f561dbc0c08857044a247406880070bad06ee2b38873001227b444489e2834b17b42e285c308cd05f659a8b47169a0fa443a88730f5a20843d587a91682219c4b589b5108e21240be8987131e23bc0258667195a23b20d1c6130c2e05ea0becb41168e2d341f487ad0f52211c424886d0cb623ba08ac115168103f61f383e901f905d60cd851482d32c8c0018b171636) (ReplayFast.packedGroup 6 0x1544616878d05e22cec0be840b0806138c5a18e1b130e20a459a8e010cd6016c68684ff090e05ec13b8857066105f658f8b4707862d2407e80ed164e38c41a584210b762d2c5a6855105e22cec59e84331df630b43c6849b091e192c3068733011e05f427f867f0cd610dc3f382770fc60b143f68b3489ff2c9c0f886f1166a1b3c0c78b2e886f2d342a88b3d0f5a1ea433d867f0ce620745ec87c5165e35cc1f68e071df10b1658f80ed07861a6c315858b030b27cc0c1c0b10166022404a417d963e2d1c1e18b4901fa03b45938e31069610842dd8b4b169a15441788b3b167a10cc77d8c2d0f1a10ec3068733011e0b145a2818302fa29743f3817f0661060e58f83c30b762d2c5a6855105e22cec59e8b2708662d2477d8c2d0f1a023c1288183030a2cd2178c56903e616620c1cb3d164e10cc58f8b491df630b43c6808f04a22cd40c18f1684a3261c59387331c361f8c0f886df0a063cd20c1cb49130e2cf45938433163e3bec616878d184638c424d848f169a154421e860d06961ccc07e80ed011e2c8c0018b1d16322cd428184ff168620a44878915136a1fb46758e070cda19ac02d8a8d1ae617b43fa8d0d08620bc410d80cb090e060c128417d967a2c9c5a48b4701fa2c7c07683c31c620d2c21084331df62d2c616878d0936123c5a685510c961834399817d0b1627cc05880b3011202542f685e90c56381c0ee816b04ee10d640e8c9d165d05f61628b45167a2c9c5a48b4701fa2c7c07683c31c620d2c21084331df62d2c616878d0936123c5a685510b76192c3068733011e21d44388873001220843d5859919c218c40f98277043e170c2e485c50b822cec49d8c0f181a05f413a867b110e0cae752869d112909d65938b1f168e03b41e18b2300062c5c58d81f10de22cd43678275165e36a40428249008610d20bec08f168e2d24593873301fa2c7c07683c31c620d2c210860d08663bec6168b3d0f1a09dc21d8b4d167605fc198832b02f90cc659e8b4d0fde2d220bfcb3d164e1e3439986830cfe219c40e8bd90de22d043e28b2f0da638ea0becb3d164e2d245a380fd163e03b41e18e31069610842198efb185a1e345a685510c1a1ccc047885702fe35cc703817d0cea19ec2eb87cb0de105f65a48b4d168e03f458f80ed07862c9c718834b084218346b98e07167a10cc77d8c2d0f1a154439987ad0f5220745ec87c1165e0fb45a08849108e19cc43c81f102f905fe59e8b270f1a10f4399808f163e3bec0ee881d0cf607c468686f1166a121c367805702fe2cbc0aa8430865730145ff8bf517da2cec59e82770f1a1ccc58d8b1d162e2c644638bb116462c944418885110e3b9c3bc86af0d7e222c59a42c5967a2c9c5a48b4701fa2c7c07683c31c620d2c21084331df62d2c616878d0936123c5a68551088e16ec3068733011e0cac2b3859903e615041628f25086e338419882770fdf26bc40d8e070f8a35ca21bcb49164e38c43998b4701fa2c7c07683c3069610842238b3d0a822cec2b3832b08663bec616878d169a15443068987136a381c5468d730bda10dc78b8b35063619ac0f84437898a186c59e81dd130e2cec58f8e3106562d1c1a5873301da3bec3f7888d111e3b9c59a85030fda2d0c02d8663121e10c406d843710991fbe438887310ea002449d8c0f181a30145ff8bf517da2cf42258443168e0d2c58f80ed07862c6c58e8b171632231c5d88b230f5a1eac59288bd1686216c336805b0cc62074218891d0fba10dc3448a5686632cec2b38b1f164e38c41958b4701fa03b41e1834b084210cc77d8c2d167a2d3422184470c962c8c43a887100062c5c4398b1b00121eb4670863104ee087c2e185c50b82117c49d8c0f181a1fbc42b82b3059e0aa415289bd05da01441984857967a2c7c77d87ad0f562d0c70088570cda016c333899b17b210c472185d6917b2c7c5918003162e2c6c1598a07059e0aa44de47ef980a2ffc5fa8bed167a09dc59d8b27168e03f458f80ed078638c41a5842108663bec616878d0c1a1ccc58d8b1d162e2c644638bb116462c94443867b0d5e1afc3f781f1111a223c59a8779111709d439e8a56910f2d342a88b3d16462c9458d8b1d162e2c644638bb1186a2f045e58bd317b2207459787c50f6235cc1f68c751c0e2fac4238bf110da300c5fe47ef96362c7458b8b19118e2ec45918b250cf61abc35f81f1123a2cd4002827514ad15065a48b1f065629745ab854113610b165a58b1f16922d1c07e80ed07862c9c718834b084216ec5a685510ace16640f98b3b065610cc77d8c2d0f1a1834399808f03761fbc4c389b51c0e2a342f684c5058a222c4438ee71e2e2cd23f7cb4b03762c7c5a380fd01da0f0c5938e31069610842dd85510ace16640f98b3b08663bec616878d0936123c223864b16362c7458b8b19118e2ec4591887510e2000c4398009164a338431882770b86170449d8c0f181a30145ff8bf517da0b1444588871dce1de459a873d190a09d46d480cb14ae1aec33186c0858b2d1c07e8b1f01da0f0c5938e31069610842198efb0ca62d2c616849b091e2c8c0018b17163622f441880c7058e0b1436986cf1cc62cbc04f80af0fde26f237ec6fd168123b643a88730f5a1eac20b841116860fac4c9885690ef2c8c0018b1716362b241648877059523a61ff8ea891c3))) ((.seq (ReplayFast.packedGroup 6 0x2d1c58f8efb0866257459b878f0c1a1cd407683c30b1a115421b867f0cd61f9c13b87e3098e2cd2181c06716922d1c07e8b1f01da0f0c0478b4b0922127422a867f0cd63d1433f8b4d1696154458f820f16922cf439a80fd01da0f0c77d88210f56183432584330b7627cc05880b3185a30dc0a382f101122d142b58b3b012a1a5c448877f086e17b42058a4b04ee381c3ae862a82ff179c2f681dd0aba206c3a887651409019e5a48b4701fa2c7c07683c3011e3bec5938e310e660d2c2108433088a110c03387f102fe252459b8317052e1e4c5308811135e2d0433f886b10520a940248b43059e0c0c18c83db033210c218bcb491c6203f43f8834b0e662c7c1e18efb130e31244be886710522d045a182a500920c5c1674297963e2d2477d8b4701fa03b41e18b271c620d2c2108433088a1fc40bf8b4b041602c40468089016627cc4a48b37088616ec32584410e660a5c3c687811a6e2cec59a81eb04c615a470d836d05220f4c0358a4f1302389a14bcb1f1696082c59b8b2701da0f0c5a48b2300062c5c58d8297167607ac1318569013a025c2a885571daa2cbc0cc8ca3044e30ec3e780d314d228c41ea8a3713710a5e58f820b16922c9c718834b0e6603b41e18efb052e34dc59a8e1b0dbe15340f88d03187619fc339826304d2024415282cf005a0acc054454d964e066427f8b2f0ce60bda14bcb49164e1ccc53487c3135e1a7434188b682ff2d1c5a48b271c620d2c3998b1f07863bec59e8a690f4e26bc4dc8b410d0620a44c38b43080605f459b8c2d1ab22d2c3cb8b211d7e1a720bec7c30f1a345a033cb49168e03f458f80ed07862c9c718834b084214ec221843d0876111c22285bb0866192c30684410e66023c77d8b4d02fa252459b817f0f260a5c4c3854d16761fbc13181e90cfe19543e280b1016632ac3e98089012e384414a8e07165e08a442f80668a9b261c59387930e66094420f826b04ce2cd40f886df1e69107e59387790f961f143e386f684a329bc128854c852f2c9c58f8b491df6252459b8793169a38c41a5873301fa023c20f829704d6099c131825d04d22cd459d8e1b03e21b7c201867f0ce61bdc62682f90da61b3c59781991c76175c70385e70dae05842e187bd0653017c1944297964e2c7c5a48efb12922cdc3c98b4d0e6603b41e1808f0e162cec0f489f3016202cc044809d012e1fbc33f88491c36100c405862b13020a5a405cb2300062c5c58d880a90932c7c59d81e9164e2cd455081930dee0be462147ef963e2cec0f48b270e66023c4708ca307b51c2e5938b1f16923bec4a48b370f262d34718834b0e6603f4076808f0e161de433f86730f961bdc24386df166a064c790817b047208fc02f8b2f08ce1c3c1528f668f970be43678f6905251f1e24386df1e611f16335867f0d3d1de647084ff05251c2e5938b1f16923bec4a48b370f261ccc0478a6f0d5e2d5c76e8b430d3626dc4d78f310cfe2a1468646af969229bc5938b1f1df6252459b87931c620d2c07e80ed07861a7434d89fd140a226c4eb879116891a765a48b270e6621d443989b9135e19fc41481f1131d1a6e5a6855d163e3bec4a48b37164e1ccc07e80ed0786381c17a85e30512238417c80b10cf61bdc0468f59103d107e5938b1f12922cdc3c98b4d0786023c5918003162e2c6c1058551091e126c20f89f304ce098c1348b35167636a436f85e905f21bda0bfcb1f1df6252459b8b4d164e1ccc71880fd01da0f0c0478b4b04161544247849b13e602c405981eb01122cec04a87810bda17a470388e1047208fc17c86731bb905f65a48b270e66023c59e817d0f2a29bc0bf8987195626e451f86830cfe3a3c409417f96922cf40be8a6f164e1e545a68b4701fa2c7c07683c31c620d2c210853b087a10ec22384330c961834399808f164621c40018653162e21cc58d800902fe09dc40a881b0cf61a0c0ee8d0d0de226bc3e38e070e160bd46b985e70bc62cbc25889fd140a185c30f85590da6226c5a289df09fe07c413a8161143a2cd423d803f1cc6027c4e5417f96922cf45378b270f2a2d34718834b0e66023c58f8efb0f5a1eac20f817f07fe102c2018b451686386c72e882910ba26bc3368663102a204c6ae82f50ffa07de4e98a0482ff2d2459e8a6f164e1e545a687331c62023c438800902fe15045a289cd13fe2814451855d13921a6c0fb86830cfe32c46b8469b8f2a3afc3f3867b0d36206a0bfcb49167a29bc5938795169a1ccc0478b1f1df618a431585c70b86114465f8c0918022fe45f7817f167631642be8b37140a07dc341867f10261a6e3a486f083ef2cec5a48b3d14de2c9c3ca8733011e32ac4d782f51036204c74e8f3882ff2d2459e8a6f164e1e545a68733011e21c400489d713fe2814440855d139205fc27f867b0cfe07dc409417f967a2d245938733011e1a6c0bf81f710351a6e59e8b49164e1ccc0478b2310ea21cc59287e30fca1f745f28c71179a2f1434d89b9135e20a44c7469b966a2cf45938733011e2c6c58e8b171632231c5d88e0705ea0bcc33d86bf1a1a1bc424386d30d9e05ec597805318f5107e1a58b1f01da0f0c2c68591091e126c4f980b10166022404a862f0c66107c2018e5c82fb2cf45a68b49168e03f458f80ed07862c9c718834b084210f42dd84330c1a1ccc0478efb1696) ((.seq (ReplayFast.packedGroup 6 0xf0c07680fd00ce0b142208433088a03844ae8b37015a29844e08303033a081400982c11e3e26bc4358b3f01b22d140fb8b3b056e1e3c08cc11913f907de3c181f686bf34dc59a42c1811e2d242568455167e1b1c33f8d3480272c7c5a48efb08660f0c076808f01fa11144ae8b37060608140588089016606742258b2300062c5c58d89670fe225944b18b3f1c162cbc5a088a9008e0d1c5a2843105f60bfc1ff809f08da0d7c00982c1097211e423d83a285832cfc0478e0b11522d145918003162e2c6c3d5858d09220e8c18c82c086072d245308b3d18321cd43c789af15d21fc451040ad811e2d245a380fd058a038422384450b7610cc325844100ce2c7c07683c31df62d2c24884ad08aa083c70584af0d8e19fc4f980b1016602446258089068e134c1b8896712ca258c0568b2f1676011c18181ea86e306745a48987163e2d2c10780ed07862c8c0018b17163626bc67c8a691a6e0a4459a826304ba09a470d89850806098405480d30ace051c31885cf0aa509860118260815b2d1c1a38b1f1df610cc1e180ed1696083c0588089016611142dd80fd1646000c58b8b1b12ce25944b18b2f188e011c00d806105f602b41b8836d117e07ac0a383991da5134e5a3806716922d2c22a867f011e03f416280e1095a12bc0488347163e3bec21983c301da083c058867b0d8e257459b84450b762cf453487c30f4e26bc6b782f312ce2cbc59d804705e20c0e1b682fa858b2c7c5a380ed07861eb43d5842118ee109c040834b1686102c70c8f2e81c32c7c03380e1040a06745a68b49168e03f407683c3011e3bec5918003162e2c6c220860d0c9610cc4ae89f3016202cc59b8089058a10bc1818b3b04c6385404e80970522310c5a2873514de1e3c11f82290276034c2f683fb1c0e377c4d789870d0618ac524881e86072d2458f8b470786019c5a680e1040a10cc0768efb016602c404482c5085e27cc22184450c1a11040ce80fd011e2c8c0018b1716361d7469b8e1105222cd4597826304ba09a43948e1b068214fc2338303130e11dc27e87d310be381c54685ed0ab20db422e82e306090c0e5a48b4708862c7c0768efb0786019c0708205086602cc0588089033a11043ae829104c609a469b8b351c3614fc20183410e5209745a68e11165e0a3c162895d166e1e0c217808d13e610e422284490c96183407e83030f2e05142ae89c509a617b229fc341163e03b41e18efb10ce21ac5a08b3f01b20a9401680a889a711a42ae8b4901fa2c7c1e1808f1646000c4d7846719f227bc4f284d30c623bac23c82a506f614fc1c684d188ae16020a2c23f166a2cdc3c18b1f040a06740478efb1646000c58b8b1b1db629543a786310fb611e40a286e5004213423cbc08f0b1a1154318867f132d0c0e58f8089169a023c5918003162e2c6c7038969151a0c0c2f68b410ab215741b6830514aa0b8c17289890c611d761628b47163e2d2477d80670866257459b8783011e1cd4537875d130e141c6558a3f166a1a0c3df83ca8ebb2d241628a6f0e6a2d1c58f8efb00ce10cc4ae8b370f060f0c5a680e1040a03b405980b1011210bc4f9864b0c1a03f4047887510e61d747038ddf135e1a0c43388291682139c59787bf0796207c3f3898e8ebb0c0c18b442f963e3bec4f9842f167e3bac4548b450e17276423fc09f101510be58f8493093e025218bca6f169a023c2f685e70aba04ec1408a55165a2d12181cb4d163e163c248849d012a17b2162cb1f16923bec03380e1040a2d1c1e180ed086602c404480b313e616ec325860d169a03f404788210f562d2c6278c37093a12b422a8551168a025425786c70cfe07ac0a385ed0bd22cec2b58e070d2e26bc67c89b50bae224453a8987068e102c14082c481c32d245a380fd163e03b41e1830301c21084213834b1bd60ffc23f8b3e81c32d2459e830314de1cd45a68067168e03f458f80ed0786023c77d860d0866257459b878f01c22cec0f689f3016202cc1dc8089013a025c5a2880b027617b42f48e0703ba26bc34188128277163c2ae87890233226c50240e1968e2c7c5a48efb00ce10cc4ae8b37167a0c0c537808f01c2261c4dc842f195503861818b3d168e2c7c5a48efb00ce10cc4ae8b370f1e29bc39a808f10ea21cc07089af13721a0c4148ebf15be263a070c317167a2d1c58f8efb0866257459b878f089610ec3068a6f0e6a2d3407e80ed0786023c7038a8d085e046413b881b102a077417a87bf1442178c2f389fd140a2cbc249849f0c2e187c2e3889b032e04e45a2813b0e4a1c8c070854d86c20e7a217cb4d1c0e2cf443a88710d06219c58989748233023c5a3860d0c962cf458f8efb0866257459b878f062e05fc2a68b3514de1cd407683c30232288479788130cd60bd421784c68233023c3068b3d163e3bec219895d166e1e3c0bf80fd169a381c5468a6f0e6a03b41e18493093e046409c417f967a29bc39a8a550fce0bd440d4119967a2c7c77d843312ba2cdc3c7864b0c1a023c2a6811882732cf459b878f169a2c7c4f980b101660224046809502fd046659a8191093e124c09c813b0231153659e8a6f0e6a386c3f18403103618a417a842f93ae281208cc43d0c962c7c59180030ca62c5c58d8b35023205ec02f805b00ae014c700840b0c56170c6d489bd010a0aa42174317967a) (ReplayFast.packedGroup 6 0x23a4072404f96922d34009800f030629b40478b3d0e6a26bc7038a5b130e1b146f08b1f1df62c9c3ca8dd304ee292424e85f10ca2191c3b483a50aba013a1d2cb2d0c5e18ac5a288a70749013e0478b490026060c5368b3d0e6a296c3628b4d001e26bc7038b270f2a30ac6e98987149209dc24e8651163e3bec6f085f10c8e1da40838d5d16462c942e385c3009e11444088cbf178a30245e68c0118e22fe45f78be4820f2c9c58f8b3b1d3a1bdc3a4810690232c7c6f083c913e61f9437a89d9168a229c639404f9692004c007818314da2cf439a808f14b6261c3628b270f2a374c52489af169a381c13b849d0ca22c7c77d8de10be2191c3b48c2b009e2cec5908e9d1e662cda027cb23164a2d2459e87350026060c53686c5164e1e546ae8b4d0b8e170c2288cbf181230045fc8bef17ca31c45e68bc51ba62c7c3f2804f01ce03a437a4769964e1e540478a0513fa226c056404f96462c945a48b3d0e6a004c0c18a6d0d8a2c9c3ca8d5d169a171c2e18451197e30246008bf917de2f946388bcd178a170458f8efb011e378452d89871ba609dc524800f135e381c24e85f10ca2191c2fd8e9f10ea00043298b1710e62c6c58e8b1916561f9459a898f0ed20aa423682a5096e119c23e8479165e18a40c7870f02f62edc0274769967a1f945918b250b8e170c2288cbf181230045fc8bef17ca31c45e68bc50b8a182458f8de107922c7458c87ad10421da437a80cb010a3b044318373119623223b4cb3d16562cd43f286510c1209dc3ca8b1f1bc20f2438780530cd2168450289ff015e22041b9470f967a1b1458e8b19082a10245a288a717691bd658d8b1d162e2c644638bb1109a1a246a944b7811e2c8c0018461096d191e58f83c91646000c58b8b1b0b1a1644247849b0c5e162e4f9883f0309127659e86c50f2a357474f8b4d185607740478de110ea21c44398009163a2c643d688210bc61b5c2c7855b0aba04ec59b8a05168a33ec2bd89df12ea2cac5f48b3508b3233432388c883072d345a48b4b030611543b48b4b030612b459f8013011e382c4528b45163e162c1058b491df60f340758b4d186e168c059809f016202244ec8491093a06144f9864f0ace15443f787e9001e2c8c0018b17163617b42f48e07045226d467c80d3130e103c3184183963e2d2477d8013169a2d2c2a8858b01d6082c3f783cd001e2c8c0018b1716362c9c718848f0936060c1f783f707ea119c4238b2f1c0e066411c85eb030a36a414e82690531060e5a58b49164e38c424d848f0e662c7c77d8013169a15442c580eb04161fbc1e6800f011e060c70389af136a29cc37685e9030a0a742d18459052906160c28b1e8ddb2c9c11f823905f22cbc38a870f0ce61bb437a871b15411fbe58f8b4b079a20843d585f10c2202cc17885991676159c2b58b450f971a5c3cbc8911132224a0c1cb270e6638c458f8b4b041603ac5a68551079a3bec5918003162e2c6c54685ed0bc6171c2e185c5047a08fc11c82f908ba2cbc1348467054a0d140c1830b0b460bc42cc8b3b0c2a1bb407286731ece1c3a072c0cd163e017c020809501c9060e0c18b1e8b172d345a58551163e0f345a48013001e023c77d8b2300062c5c58d8b3d0e6a296c53989af1c0e162c2568455041e124424e8b3f1c1622945a28c370c22168c4f989d91b5217b43b4c3ef07ee24422c5cb4d1c0e261c59e8a730d8a1cd45a5800f163e3bec43a8873163a2c645938e31091e126c2c580fd07de0fdc1fa8b411bf224bc499865b1132291c5a284170ed22cec3c28adf1aba218c4c747699696159c2a88b1f079a2c8c0018b1716360bc40f9864f0b46276478e458b967a1b145a68b4b0aa22c7c1e6858b0be2168c2f182f103ba0bcc59d458b964e2cf43628b4d1696154458f83cd011e21d443988210f56198c0ee85e30bf2184432882f116761e145cf8adf102a263c2c585990ace15ac5a288fd11221a5c3b480b30f361bdc0348075166e1b4c3678e888b172cf43628785102a09dc5cf8d5d1d3e2c7c43a8871163a2c643d688210b16080c1ea8629166e242467d8be912ea1d7646688c88cc72cf43628b1f16960f34439800910421eac1798813102e2cec13b8a4905e215a442886b10e12193c3148b451206224229fcb1f01d61e3c3c1829104c62cea27ecb1f01d6261c593873311c208fc11c82f909fa19cc59787170dee34dc38d8b3489fb2c9c399827f11c20a1c11f823905f219cc59787170dee119c243871b054a0d1459a84d39ece017c0bd40d9964e2c7c77d808f1bc20f240758405166e1e4c5a68e0714da036459d81e90be627cc05880b3168a022404e8097027612e640585ec81b31b1458f8efb169a381c06c8b27011e37841e480eb080a2cdc3c9873314da2c8c0018b1716360c5c2e385c501c227cc05880b30112023416085e302762d144ec874685832cdc593823f05f2207c15bcf590ded03863628b270f262d34703873314da003c047887510e22c7458c82890506178c2ae813b140a3b745a2857b015a18a4709881f082e10444ba893316863804466866319d503665938b1f011e37841e480eb080a2cdc3c98b4d0b1e1644247849b13e602c40598089012a17b42f583ef07ee244447040ad968a2c9c3ca808f0cd21494033c41708223c646864013811e2c7c5a48efb168e))))))))))) ((.seq ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x60c0078dc31c0e339c4c38b1f009e03ac0478de1079229b477d86010be217e42fd86050c0e10140e28b370f2613f41478f2103aa164459a8b3b0736386c48986df168a104437b8c9106531b4c36784148313010c5a48b4d00262c9c3998183001e370c7038ce7130e013c0478de114da21c432985c70b8617140c4826304d6099c134861f16762cd43c58e1b03e2244c36f833f0cd61bdc39382f90e0a178c59784b10bf2181c0cc86d30f7a0ca40b04189964e023c6f08b4d001e0a1c1198b370f26023c6f0800f04722cbc2338345054a2c9c17c823f130e1ccc58f80eb11c219cc37b8717090e1c6c59a819303120a44151831309a506265938733011e0be437b8239165e08fc47086730e2e1c6c5508de1001e119c1a282a51cce29b458f8efb0b220e6c5a28189015e3872143cb4d1c0e2c7c07585e30c0218140e2829283132c7c0f48b3b130e2c9c399800f1df621d4439823d047e08e447082f9050e2cbc33586730dee119c38b871b054a0d140c4898e8737229c4684189966a121c58f80eb015e380447b8909120e213404c8053031205ea057cb1f07921f1c15982df059d010e5a48b4d00262c9c3998183001e370c7038ce7130e013c58f808f1bc20f245368efb0f2a02bc2c7855d027628145a28a350af6010c06c88b901c3104431840d9963e03ac5a686510c6e179c1448afd1e09010e0478183164e1e545a680af0aba2d240098a6d0b1e281409d8b450af6003c3998a350ab62cdc3628dc31c0e339c4c38b1f009e03ac58d8b1d162e2c644638bb1164621d44388b250b8e170c2e485c50bb6114465f8c0918022fe45f780430ca202b4709881f165e25d43d887c117ca02146388bb9179a2f0c5e28c5f17aa2f745f68bf517fe301c35081c10dea09a43144043830602bc2c78b4d0a9615642e184b708f611f42ed85c50b8e21cc004808f1692004c5368b270f2a04ec00787330aba281451a8b450af6277c2ad8b370d8a339c4c38dc3163e013c0758de107923bec02180d904c609ac133861f103e2cd436f86f70e8a1dec053839b016503660478b270f2a29b45028b450af61b145a68e070e662c7c075800f01ba384c59781990532324c14e864107fe036206ec8730012023c5938795140a2d142bd89df0fc63cec22c404390e600240478b4d14da2c9c3ca813b0aba163c5028b450af6277c2ad8b370d8a381c3998e67163e03ac6f083c9001e3bec5918003162e2c6c146828308b2384c40f8b2f0f82038431b863f0c86192403282cf05520d741b6856d0e46027c069804301b90196032833f1c3605ec59a40e1850603841ff862888b321cc004808f164e1e545028b450af6277c39987690a4a1f8c31e863f0dee2cd436986cf02f61056597805f02c102be59381830f2a004c3628b49169a1ccc0078dc31c0e339c4c38b1f009e03ac0478de1079229b477d887516322c940d285e30be2181c3288405166e02bc1158e13103e1ec41be83a504c6099c1418b3b166a02cc0f886df0cd61bdc39387450e0629ec3bd437d9bc22d240d68e1d08221502057cb490026003c04781831bc2013c59387331b862d347038a6d19ce1b143ca81a50bc618140e286070be218044c38b1f01d60f2477d80af13e602c405980890532099c134861f166a202c70d89130046006c19f8326838b06645978467054a315a057cb4d0b86114465f85c50b92171c58f8b491df6013c009808f030637841e480eb164e1ccc0078dc31c0e29b467386c50f2a06942f185f1080a2cdc328898716362c7458b8b19118e2ec4591887510e200043d68821164a0a0c0f480af1c26207c59789750f621f040428bb91786317c5ea8bdd17da2fd45ff8c070d4223340e08d5711ea218c5a2869911f22cec3ca887510e618a44eb8ee7131d021658f80850086147a0e0c7ad1042233447d8d56815f2c7c02781e916760a0c14681830b222d342e18451197e30246008bf917de17042e38b491df6004c0478de1079203ac5938733001e370c7038a6d19ce1b143ca81a50bc617c42028b370ca218242fd8987164621d44398b2514921f943f187dd0ed22cd44c78be5138a31c45e68bc5015e0dcc23684b708fa11e4798875f02f502be58f8085015e1bd402985a11212102420a8c99114e2d120d2cb270e662c7c07583c91df600045928289046608fc11c8597166e207c59786f708ce121c3738761054a0b04348808d01620e0c1b9404f8026023c0c18de1169229b45a6800f10ea21c458e8b190f5a208459e873514b61b144d78e07009e12b4249849f034a156c2ae8b370f1e2fdc6ae8c2b0276281413b8a490f7e2d142bf8e9f12ea15ec59d8b2b17d22cd40688458834b2d347038987167a1b1439a8b1f079229b40d285ed0be217f4328822b1ba62fdc40b87990f0e2cdc0ee8b3b011606d440287b5038207140d6862e845709dc52483a4834b2c7c1e48b4d1df62c8c0018b17163606942f8858b169a17142e48e07130e2cf4362873514da2c7c43a887110e62c7458c87ad10421e640f681ff1aba30ac6e98b3b166e292459587bf0f822fa44c7897510c61d720d2cb4d0b8217142e18e07167a1b1439a8b1f079229b40078efb1646000c58b8b1b0bc6077461588170f1e1e6413b8b37011609041158245165e039c23380b1054a0d141858383160a0df47b388af034a) (ReplayFast.packedGroup 6 0x10c08a800f011e2c7c77d80e500fe19bc39a87330e5e1ca43638b3d164e2cbc59a83c901d612b4249849f040a011c13387ed1a6e30fc5a5829d0c8238740b9c185074903965a4801300860454533800f011e2c7c77d8c21136226bc597898712ce286c51380e501d6066411c81831bc20f243f882a5068a0c4c302864506160c3c18a84051c762cdc2378241035e06e413385ef166a04ec3c48e1b168a22cc0b94241963e083429f41b98b82170c5a48013008604540478de1068a0a946108b2f0472066458f80eb001e299c4d78a27143626c44c381af04d606e414786c5103d06e658f808f1bc20f245a48efb0b2208144fe84b7116611ec16741af963e03ac533800f05320a4c2c882050d8a2bfc3b4881e83072cbc11c8199163e03ac5a583cd0aa2082c3f785ef03060a3c14c8ca30d8a09ac30b8b3b103e16643bf85a30313101459b41839696154458f83cd165e0a7415085af13e602c40598e3b0b32022423784790129039608a8b2f008e289c5128967130e299c0078b1f167a345436282f3102e2cec13b8a490d6203946f087950f1e1fc45938b37061e1ba2072cb3b163e21cc00488210f562d2c38483cd0aa20bc42b4864f0c523bdc070cb4508362242021cb490026003c0478b1f1df62c8c43a8003162e2c6c00487ad0f522d340c18a6d1bc20f2402180fd07de0fdc1f1838107ea16f45a08467108e244442589b1165e381c33a804b0cb6261c4978933114e291c5a280e101d6066411c80e50312284c2f5814d0c0217c414c80b10166276412e80890e8d039611c8199163e03ac10680e51c9a0c7a0c4cb4d0b922d2404780130306010c1c083f50b7a0fbc1fb8911001e29b44d88467165e211c7038b410f5a1ea442586750096196c07e8933125e229c5a280e1082e291c4c38b1f1bc20f2477d8b2300062c5c58d814d0312098c133826916762cd40f88493093e36a20c4cb2f0472066458f80eb19260a6423c829d054206142378160829b2cbc11c8199163e03ac1fb83ef16821eb43d4884b0cea24cc523804b122216f443a8873040a07a40fd8b270de21bcc59d8b370da6121c36f8161166a263c150818d04ce06042e58f21029e1ec43ee873d0f5d03864c38de114da2d3459e804f01ca374c070822b0ca217aa072cb1f0f2a1e643c78787164e2cdc59d808b0f6a06e40d740e18b86114465f8c0918022fe45f785c7167a105c5238987163e2c6c58e8b171632231c5d88b2310ea21cc5928d5d1ba62f9443186b918e22d0c4c78bcd067e1c7c5e28dff1b5e1bd40cb80551949013e21482411ba9010e58f8013011e060c6f083c9169a2d240078efb1646000c58b8b1b009e03ac0218493093e067410280e10cde1cbc3948f1f165e2cd414e82a30c0208e413387ed030a02c43f485e70112152c26a811b0299038658f804f008608140ce8013011e060c6f084ad01d62d245368b4d001e26c44d789871c0e03942ad855d166e06241d485e70c02181c328828f053214fc1be82670276281459a8b450af6038470d43a983122d34072855b166e152c58f804f008608140ce8013011e060c6f0849f092603ac1e48b4914da3bec2e18185053a0b641d382990a7e099c30f861702761e2459a8b4511660d7670d833f117906265a680e50ab62cdc5a48013001e060c536808f1362261c58f804f008608140ce80eb1df6176c0c4853f0f060a743208b3b063e098c174c1ad07490626009808f030637845a4800f009e2d3411c8b2f08ce0d1415280e50bb608fc2ae855b14da26c44c38b1f008608140ce84ad07923bec439800902761e245028b45116628d42bd89df0312099c59a8e1b0566104416786430c61062659b8b1f01d60e943208637052202c4362881f011a3c8a072cb49169a004c007818314da023c4d78e071362261c58f804f008608140ce8de1093e124c25680eb07923bec5918003162e2c6c07285e30c0217c4303860b053210144f980b10166098c133825d04d22cdc0448b3b166a14fc1cd8e1b12262d1419f82b30822027c6e4832f01a60ba44de40e596922d34009800f030629b404789af1c0e26c44c38b1f009e010c102819d1bc2127c24984ad07923bec11e823304722cdc597846718aa0a941a2803d0bda180430286070ca214fc17d805f01ca098c1338b3b166a0e6c70d891319362d12072cb490026003c536808f1362261c58f80eb05220df41d2403d963e03ac5918003162e2c6c3d685c1030a36a4185826905f60c1407284190079010e0278013011e060c6f08b4d1692003c59387331b86010c0c4878b0f262cec59b82630466156c1434189882a2d245a68013164e1ccc0c1800f1b86381c0278a6d011e21cc00481890bda179c2c7855b0aba04ec11f82f9166e28145a286f70ea628d42bd876713bd06265a48b4d00262c9c3998183001e370c7038415151a010c67389871cce013c58f808f1bc20f245368efb000221cc00485c70b8617140c4858f0ab615642ae813b0bb62cdc25b8a05168a11f423c847b146a277c236845904ce09a430f8b351c36244c36f833f004e1bdc36986cf165e134c16782a906ba202c1d183a91439134e19c82dd0f7a0cba236cb1f07923bec03c8199038a2cbc18a871288b32c7c0758293054619043148411082e386c7008b3500b605ea20ac04316922d340098b270e66))) ((.seq (ReplayFast.packedGroup 6 0x52e16c87b4826f2cf443a8873163a2c643cc8d2517222cdc4c7810396562c8206acb3d0d8a261c5978a67001e2c7c77d8b2300062c5c58d8b4b0ace039409b81bd0b32193c2d185a70b563bdc31889d904ee087c06a8bf7102e2cdc3e7808b0f361ed441e80b1013e09e40818075029504de59e86c5169603946e98d2504ee2cdc31485551739039658f8211048501765a4801300860454533800f011e2c7c77d8b1d1632039402e807f0cde1cd4399872f0e521b1c59e8b27165e2cd41e480eb095a081402382670fda2d2c78f829d0626190461f84050fe22d0c70e8e01166e23dc48383a513821ee4095873a80bb2d240098043022a299c007808f163e3bec5918003162e2c6c6108c9f136226bc597898712ce011c02e80eb033204dc6f083c9054a0d143f88c7d0626191418583150676016c2028b37138209040d381a900c202cc4f980b1052234dc00d808904c6097459a80590152034c48982b3028e0b8c19741a99692004c0218115011e37841a282a5163e0f240078a671362261c77d859103d227f45028b3b114e22cc51a89d7168a0b3c0a382b31e1218a20d3c08f002601745a4804318422cbc0cc8137001e299c4d78de10fe20c4c58f8efb079203ac1858405166e09044e0833b0c8a26c44c38c9f022a1b143e1837d04f6207c1d281a7038e163430a86691409069e58f8591040a1da209bcb49011e010c0098c21165e01740cc8b1f01d60454023800f14ce26c44c389af193e3bec59180030ca62c5c58d8b4b079a082c09b85550b12151c59b81b303d61dfc3c68b3b164e098c2568455167e382c33588a5168a051c2f980a3191e0a7431b81d9183a31fc0e98025194618a40d48217154a069a0d9cb4b1692023c0098043193e003c53389af1362261c08a8c21165e011c02e8199026e162458f820b079a03ac4b3824f167e38c47058f2f114a2c9c3358b450922051c168829d06160e9c148828f1a6e09a411b8b351c360cf450382fb055a06ca168cb1f04160f340758efb1646000c58b8b1b016627cc05889d9013e02241b683610aa60b44133825d166a034c70d80d105c6173c19e83df06090b4614883130c820bf42648632849f2d2404780130086327c0078a67135e26c44c3811518422cbc023805d033204dc58f8b4b04160f3407589671df62c8c0018b1716360a941a287f1091e31f4189830b00c20a4469b80b313e602c4131825d166a006c04483611c36154c06980a905ca173c068840f07bd07ae5a5808f130e04540238199026e155459b8589163e082c1e680eb12ce299c0078efb1646000c58b8b1b0d8a1f0c13d881f1492071c59f8e311c163cbc4528b270cd62d142488147192618a411b82270c6e191405980b113b2027c044836d0aa6034c17382fc838f066458f80eb008e259c77d8b2300062c5c58d82a5068a1fc463e83130c8a0c2c030829907aa02cc4f980b1044e06e600d844c826f2c7c5a5820b079a03ac4b3811514ce003c77d8137167e382c79788a5115a19ec3358b450ace051c2cc85af0c9e168c2db85b3080a02cc4f983bd13b227e459b809f167606cc3bf818283672c7c0758b2300062c5c58d82911a6e097459a80d31c360b8c19e82fe83071f0c13d88b70c5104de58f8b4b04160f3407589671df60a941a287f118fa0c2c2d98061016602c40f58599003602242b380a880bb2d240098043022a023c6108b2f008e003c53389af12ce26c44c38c9f01ca2c7c77d8b230006194c58b8b1b167a01746f083c9054a1fc4322830b070e0c34187831106760df409b858f138611ac0c1878f0f2a1e643c38b37164e320459d808b0a9e124c0cb880501ea047c0e38167060e26f426583a483072cf43628115165e011c533800f1a2a374c69287cf0ed2319c59b4137967a2c7c09b878f0f2a1e643c38b37164e2cec045880501ea06cc6404137967a2c7c3298b1d10421ea468a8d250f9a288c50c8b3701161a3c1b988af10f9017659e86c5022a2cbc0238967130e299c007808f163e2d2c1e68183042206f40dc805d167e38c47058f2f114a2c9c3358b45032e159c0a385990c9e169c2d686310c6604dc3f98f70837b2c7c10883cd167a1b144c38a67001e023c2aa8589166e2fdc0be877f04ee29245938b3b095a115459f8e0b0cd622945a280a3028e18a431b86490a9a02d20a3c4170822380202ecb4b163e08441e68b3d0d8a0454597804712ce299c047805d03722cfc7188e0b114a2c9c5a28567028e169c2d68137032e058209bcb3d163e03d409b8b3717ee1dfc13b8b55167506e658f8b4b079a1fc425685b3036b2c9c17881af8f0a2cea02ecb1f16960f3459e86c5130e299c77d8b1716361f3c10d82f3102e2cec13b8a4905e215a432785a30b660f544f987f1167e382c4528b450f6a276402e824e83072d2c59e86c5022a2cbc0238a6717b6003c0478b1f0ca62c7458c8d151ba6349412184850f9e1f345118a190cc22cdc5ad808b0aaa1a3c5d28b5f17e62d945b58b75172e060c0cb818f164e1bdc38f8b3483072d2c59b8555165e011c4b38b1f16f22df40c18e31164e03d441e81bd02c1060e5a58b370aaa2c7c04583cd165e011c4b38003162e1eb43d587a9054a0d143f8848f09362e045c5830b0b660c3c1888b87170a1e6c168816502c206d426680230206020a072cb490026) (ReplayFast.packedGroup 6 0x243c5eb401596962d342a88b49168e03f458f83cd002600542c985bb084e0b144cf84e2802b2d2c5a6855116922d1c07e8b1f01da0f3459e8735002608441078203164e2cdc718834b12c217d430685bb08862d142ce80bd0aca010c02e801504ee185c2f685e91c0e07740b5843480bb2d240098e3100862d3458f8efb130e184c2f685e91c0e05ac4da8b2f129612fa021cb1f1df6219c4358480802b110c3258b49163e083c5938e3106962cf452e8b4d079a004c77d8b2300062c5c58d80151296267c4d38d630592138c2eb82a9054e18ac33385c307821a7a00ac44316922c7c1078b271c62080c59b81f3167608441e68b3d0e6a004c77d8015165e393c2338df30caa358a00acb490c1a014459a843d164e38c41a58b4d0aa203f458f80ed079a2cf439a8efb0086017400a89b50032381c218817102aa178a02ec443089218345a48e3106962d3407e8b1f01da004c77d8b2300062c5c58d8d63054a0fb402384e71e4a22841698249086227e400f80530459014659e87350fc610dc0f84043967a1cd40c784ff166a1f8c21b401980b61a7c02b831b166900565a08b3d14ba1cd458f8efb10ea21cc58e8b191336175c4238675009619cc333865b03e213fc59a898f0862015c700886d122a1fd2009cb1f16923bec0478013001e010c533811500ba03f447282b107e20f8400a868100fe19bc39a87330e5e1ca4363892f12662cf45938b2f166a0f241a2889901d612b4102804704ce1fb469b8c3f168a2d2c14e82e11c3a05a40a880b3059e0e5c06a40159692004c021811500ba0f841f882b111ca03f4533800f011e2c7c77d8c21193e26c44d78b2f130e259c02380bf01d6066400a8de107920d1406080190216054406b826304ce09741348b3b166a386c4898051168a0e6c3c58783164e2cdc1178b5280a32c7c1e48b2300062c5c58d816905663294167805105b2034c04480b082a31eac3d488b302c624ba085c0190182004c04780151bc22d24021805d1842003c53389b1135e259c05f8987193e04541f083f10562239407e84ad164e399c06b826304d6099c59d8b350f1607c436f867b125e24cc45389ed1e921dd206bc345163e0f24597819901d6011c77d8b2300062c5c58d87ad05220a7415082a305c20c4c14d80b101660b3c180805b00c2022400d831905de034c70d805905d605441138a14803303045a480130086045404780151bc20d1458f83c918422cbc02e800f14ce26c44d78967017e06640758047130e327c1f083f105620fbc47280fd1df62c8c0018653162e2c6c58e8591040a07a40fd820d164e2cec59b8e6718820e6c4e08dbb115e2d1452a857b15b605a406b826704ba09a459a8e1b12261b7c1598ca500a21bdc16780d30216022400c40d781ae18a20b4c147082e19b449940d7868a2c7c1e4819901d6011c77d887500062c5c58d80090f5a1904321864505aa0a4c167830100b608ec11382b3145e386c7008007166a284402984c904ad03065a480130086045404780151bc20d1458f83c900ba30840078a67136226bc4b380bf01d62cbc023898707c20fc415888e501fa3bec3628d111266229c4598a47168a105c06080d702d2098c1338b3b166a325c70d8b37056605e4202416983322c7c07580d50af615e459d8787140a270459b8405045e04de14e829881af010c5a4801314ce023c610800f1362261c4d78967022a2cbc023805d017e005436288e501fa24cc5238d11114e2d1420b80c11bc20d1458f83c907c20fc477d88710ca616344fd84ad164e0354131826704f62cec59a84b11c7d03560cc8b1f01d62c8c0018b171636324c31482270c6e0b5405880b313b206e2060cb2f0332023c58f87990b220a2410281e903f60a0c5938b3b166e36ec65486d31a9900565a4808f0086004c6108b2f00ba003c53389b1135e259c05f8199163e03ac08a8047130e239407e8efb16960f3410580150d8a34440b48933148e22645a28567082e04dc46a862916760a043c2877f164e2d4c59b4015963e2d2477d801300ba010c0478c21001e299c4d889af12ce02fc0758b4b041603540d983cd165e066408a8047130e327c1f083f105620fbc4728b2300062c5c58d828f052234dc11d822704c609a459a8e411c36244c19e81a9037a00542cc846b0a8e0da422e80b105ca0c2c1804015968a0cf459d8b1b162e035c58f83cd1646000c2b08623038e0c2c060830100a20b940698ed308ba02242378014838f2c7c05880b3011202a4011801b066906f658f8b4b079a2c8c0018b171636159c20881370b3218c42ab846b0a8e28bc2e8845c81ab2c7c5a583cd10421eac14e80d50166159c2b4856b168a1f2c59d41b3891e12440fa41a9963e2c8c0018b171636168c19980b100a2113206acb1f16960f3414e85af01a905a658f8b4b04160f3407588e50d8a34444998a4711322d142b381371dee09ec59b8bc9080904de58f8b4b079a18dc32780d581620da42cc40bf822a2cbc023898707c20fc415888e501fa299c007808f163e3bec3298b3d0d8a344449983d1148e22645a2841701aa37844598137034e1e3c3ca8787166e2c9c59d808b01ea1ed42bc8637029202fc3148c81023e05a20d3c115068a2cf43628a67001e2c7c77d887510e62c7458c8dd31a4a2e442f28b37131e0acc59582cf1676))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x17407e8b3d002a29cc362800f1696004c58f87ad0f522d341f7855107ee2d042338847109624bc4998b2f1c0e012c44c8b450766169c0418081166e1ba409381af164d02060418b491696005459e8a7300ba03f400786c5169a0fdc49983ef16821eb43d4884b0cb624bc44c8b450102004c2a883b30c9e159c39a8bf7025209dc52589b1130e3bda041cb1f16923bec5a583cd002a017407e8b3d0d8a29cc0078b4d07ee24bc4998899168a004c2a883b30b460fbc5a087ad0f52212c32d808113b216e432786110ace105c4238e0708ce2cbc1fa83e30e6a2c8c4388003162e2c6c58e8b191ba6357421482771496218c2f58ef71686171c2e185c10a02281c22e880b055e0422040c567167a29cc3628735163e084410781f31ba61cdc5938b3b04ee292c7188adf1e99017659e8b49002a29cc3628b1f16960f3439a80131df6020408a80e501aa020c59b859b011615542d185a50b6216cc058807501c2058c3cf805d1c61058e58f8b3701162cf436282f30f0a158c3e784a9165d03865a4800f163e3bec4d78c210fe22cbc7188e75164d020e0098015010203545a48b3d0d8a2d2c072811514e6003c58f83cd0e6a3bec591887100062c5c4398b1b00122c7458c817d17ee1dfc5938277167607e42b486b10c9e168c2d285ad0b6627cc05e8b351c361d5c3f587df067a1c2409580e112aa042c41689d9014610441dc8ef700d201d405a81d30c5a24bc4c38501098a00ac04482230a8a22944d9808301a6258c15583d681c32d2400789af0a0a1fc477b810b167d03565a48b3d0d8a2d2c0728115163e0f3439a8efb1a2a347c69287cf165e2cdc2cd808b0aaa168c2d885b3016201d42548e310fe2358c4a585488103005458f8b4b079a2cf40098b491df621cc00488210f562d3404084c10b4603540708129166e022c3cd80b100de058c59d80a5057e1c243cb8b4482c72c7c5a48efb01022d2c1e68013169a13042d180d501c204a459b808b0162039c03a879b13e616943088551167a005453986c50e6a0bcc3c281dd164e08046c485e902ab00844054129963e2d2477d8b4b079a004c26085a313e616943278b3d002a29cc362873510e221cc0048bf70f1a1dfc05e8277164e255459d8b350ad21ac470d875713c2042c41689d90146104405a862d00ea0224015880a821720843d58b45114a224a070cb1f16923bec0408b4b079a004c5a684c10b4627cc2d585a90c22154459e801514e61b1400787351646000c58b8b1b164a204c6e98d5d03ba09dc2f185e913e2381c2e385c30b8226cc2288987197e30246008bf917de2f946388bcd178a038459b883d011611c4058806300ea039c37a845d0fd61f9459a817b02522cea070cb1b163a2c5c58c88c717622c8c59287bf0f822cbc5dc84e717862d044238c5f119a2f546038bdd17fe2fd45f640d59696004c58f8b4d010213042d285a30c22154459e8b49002a29cc362800f079a1cd477d8873001220843d589b1135e261c70385e303ba0bcc40b866310262cec13b8a490f3e02f438485690d622cd46328e1b08220382040c08116962d342a88b3d1692005453986c5163e0f3439a80131df62c7458c8211041e07cc10188131ba635745938b3b166e07743df8e3111562fa456f87e5165e3a7c060894b02162d0406a88cd067e1eec5a1410b89ce3a546b140d5969a2c7c77d87ad10422d0446688471aae1eec7038b430bc6180c20040c1966a2d345a48a730d8a003c39a887510e221cc4d889af0a0e263c70387bb119a25d2040cb49002a003c0408f4f068224ac4908e010cd6385a040cb3d1692005453987350d8a2d2c58f8efb00262d3404084c10b4630b45fb85bb0b4a154407687ef001e0f3458e8b19085a358470d8e1d0e1a2cd405e88131aba07743df8ceb1d3e178c59781c109ce2d0205ec78d0efe378c59d4081963e03b45a68b3d14e61b145a583cd0e6a2c7458c87ad10421eac108820f03e6080c4098dd31aba2c9c59d8b370fce3a7c7188be9069603441108b450a862324495832a802b2c7c5a583cd16922d1c07680fd002a02f42108c77084e0d1c20580810ae102f659e8015017a2d245348b1f168e03b45a583cd0e6a004c77d84330b7602cc61681f9098216541fc89c70f862cec5a282f30efe1a5c35f84b3103502fe5a48b4701fa2c7c0768b4b079a004c77d82c5135e1e9c21985bb088a259c4b28b410162164c597834706da249205ecb4914d22d1c07e8b1f01da2d2c1e6873500263bec1088f5b041e07cc0728b27167619b434182651c621f8c1a38b3512c21fb4221829700bb252c6b1401596922d1c07e8b1f01da2d2c1e68013169a154400a85930b76108463b84271ad60b1404084e30816266444f8e00802b00545a58b4d0aa22d245a380fd163e03b41e68b3d0e6a004c77d8b2300062c5c58d8211041e07cc1018b2716762cdc718834b12c217d430685bb0886167405e80430aca15ac02e80511296358c164846705520a9c59780bf1366381c2f685e30b8610a44de866d194e1a7a05fcb4112962d1458f8b4b079a2cf439a887510e62c7458c89990bae211c33a8ae315be2fa45cf8ea5131e21bc42088ba80a32d145938b4d0aa22d2407e8b3d0e6a21d44398b1d163220843d5833100a226c44d78a490fba263c70385e303ba204c33d8da30de6) (ReplayFast.packedGroup 6 0xf0c5918003162e2c6c2f8860d0ca2021405880b3085a08ac044809d012e0fec40441098aa235cc2b486110b3d03e658f81f303da2c9c37b874901bf28144fe889b0afd017659e86c510ea21cc58e8b190f5a20845958be9131e23344318d56800b2d2459e801514de1cd40098b1f1df62d1c1e180fd010610cc222844300860144002805d166e257459380819c62251c3f889ae80bb2d2407e8b3d0e6a2c7c77d805c80a32c7c3c787991b422cda002cb4d1692004c58f8b470786005407e80830886010c02884490866183459e8a6f0e6a3bec4388653010219b433a867b0d7e1aec5108005135e037c7038b37011636844ae855b18de2c846ff8df303ba12c440d84670ed60a946b189ff11620dca002cb4706962d345a48013163e0f0c07e80830886010c3068efb164621c400180010ca62c5c4398b1b00122c7458c87ad0f522c944a28d8505960b245a085d710960aa41538e0713322a3434f893b194e0ad45ef8be7137a32fc2e18c090bda30041b78bf911de2fbc00280c281bf020433d8b4d1692004c58f8b470786005407e80830886010c02884330c1a03b459e8a6f0e6a3bec65589af1c0e037c59d80f91bfe07b44f980b101660ee4044809d012e2d1440585ed0aba046207ccb3b167a29bc39a887300123a74550881b13020bd450289fd01c315f444d89de81bf002400a8b49168e03f4041860d169a2cf4537873500262c7c1e18443008626bc7038a8d12762c8c59280810d7e2c6c58e8b171632231c5d886bb07622f0c62f8bd514420d2c3368051086603b477d80010ca605fc07085e30bda037c0ee85c3016202cc40d8451011209dc3ee87e3197e2cd460484c71802275c0e78bf913fe03545f788a901862d1404f8bde81c32d2400a8b4701fa020c3068051167a29bc39a8013163e0f0c2218043135e05fc65589870696112c3258efb10ea21c443985590aba07dc5028b4513ae0ffc33486311036171c2e187b117ba2fb45fa8bff180a303460782b91b8e0b4a06fcb49002a2d1c07e80830c1a014459e8a6f0e6a004c58f83c30886010c4d7817f00122d347038a8d12762c8c59280810d7e2c6c58e8b171632231c5d886bb07622f0c62f8bd514420d2c33684490c9603b477d887510e221cc2f185ed03ba171c2e1881b04ee1f743f18bdd166a2fb42638bf513ae06fc30a8bff13fe281460289c501aa22a45a28575181e3034153870705a50356591800305960b2443b8483054e1342040cb4d1692004c58f8b470786005407e80830886010c2198b3d14de1cd477d881303ba035459b895d0ab62c9c4a3808081ab2d3459e8b490e6a0054537881303ba004c58f8b47078603f40418443008610cc30680ed1df6037c4f980b10166022406a8b3b013a025c40585e90bce0db470389af128a379c1648b3e81ab2c7c5a48efb002a2d1c07e808308660f0c07680130886010c06f80b101122cf439a8a6f10261efc597881504ee2d340ee843915be035459a8947128a379c0c78b27027e2cfc16480f906da0422021c86b00862cfa06fcb4d167a2d2439a801514de204c0ee8815168e03f4041844308662c7c07683c300263bec06f8b3b03da02ac59380b91c62251c1a58cab01023a741b68d030591037e59e8b490e6a005453788130f7e2cbc40a8277169a07745a380fd0106110c2198b1f01da0f0c0098efb163a2c643d688210f561ea456f8ebf166a063c06a8947128a379c5938b3f1b0a0b2c16481ed16820aa415380e1168a274c084836d0172008c34b80a91122037c57184310096212a084cb27166a063c5a6801516922d1c07e8083087a10e43068b3d0e6a004c58f8efb0bd2178c2e185c11c0e046c3e98143130e054c0c040e1969200544a28b3f163e2d1c1e1801301fa020c2218efb1bce0b2415382a90596361459e873514de205413b864b0c720ffc56482b904da109206acb49167a1cd400a8ebf14de20544098051168e03f4041864b0c1a26bc17a8a0503ee15bc1ff8b4480a300545a48b4701fa020c221844508662cf439a8013163e3bec616878f00a201761818ae9128a379c5108d8504c9014659e8015168e2c7c5a48efb01fa020c2198c2d0f1e110c2dd860d01da0f0c537873500261eb441087ab0f522d342a8805d0cea1a0c35f8a2106960144059859f0ace160c2b48b4516761a5c449889113ee22a41988d851d822d04436884a80a30174341867b167a00545a38b1f16923bec07e8083086630b43c7860d078629bc39a820f03e62c9c6838b3b128e32ac1988251149209dc3b585f700a101765a68551167a00545a38b1f16923bec07e8083086630b43c785bb0c1a03b41e18a6f0e6a004c02e881313e602c4059859f03ba1efc04485651ae617a459784e50129020e58f8b4701da0f0c2108de7058902065a68b49168e03f459e801514de1cd416289af0c1a3c2a02ecb4d0aa22d245a380fd167a00545378735163e1e6410781f310262c9c59d81dd128e2e7c16282510c1a3c2c34e401596922cf439a8013163e3bec5a583cd002a003c3628a7300ba03f404080e511ca34444998899168a0fe420b85670c9e168c2d285b9010603540518b3b0efe1e142b18ee9166d03565a2835b163d020e5a58567082e2cf43628b1f163a2c6468a83791a4a2e4c13b85e5166e18a4093850316762b7c59a40819692))) ((.seq (ReplayFast.packedGroup 6 0x2d341d085a30162023404485b1008602cc4f985af1e3e16ec2d286110aa200cc59b8871002a1b14539805d00d22cfc7188b27033a230c77e80210fb60334042823f15721d34456887b125d02165a68b1f01d617a40428298819b2d2c5a68551166e21c4568800b04a617a46b6808584d2202a034c013000a2d2458f80eb1696082c5a683a10b5e3c7c1e685bb0b62010c00a805d14e61b1477d85a30162023404480b313e61694308855100662cdc4388b1d163201a40428ab7129620bc5938207125e33640ce88c30fb621b4010800b19d6094c066880b0bd102165a48013163e0f34021800501d6082c78f8b4d0aa23bec5918003162e2c6c6b18467165e10a40cc85e913e20a642e3826704d2034c59a8ca71c3501a658f83cd169a2d240098043002a00140758efb10421eac53e834b157a0c842168d63168a102c42c892b112901765a48a730d8a2c7c77d80eb16960f341058b4d0742168c058808d0b62010c2d286110aa200cc59b887114b626bc70385e3047e08e41458b2f00ba2cfc7188e0b1dfa0d9c456800a80bb2c7c5a583cd00862d3411c8b2f08ce0a2c11f8551166e082c77d8871034a358c55b8a8715720d9c77e4015963e00140758b490f5a1ea45a38c77084e0b146b584e308162d044cc8f3d1c0100160098b1f16923bec59e8015000a003c07a805d022a01a43c78787166e2cec04280fd1a2227d445388b302123782042c015167a004c002805d00d21e1c59d878f166e1e643ca8b49022a03d4362800f14de1cd458f8efb163a2c64042811d128a27d408d8b3f1ac61b0c4978b2f05b6233c3e48de312ee2cd208ecb2716922c7c6108c9f0a92378459787e1061a2a2a034cb49022a03d459e86c5001e29bc39a8c2b1ba6349468f839d166e2cbc023811b0a92296c6f08a23130e0a9403480fd1a2224cc0a888a7034e2d12034cb49022a37841a282a50a92288c4b38c9f01ea003c58f8efb00d205446c0411b81ea2c7c77d8947128a2c9c10e8b3e80d32d2408a834701ea2c7c77d8c9f0a9237844b387e114320a941858d81185a22cc695405d9692005407a8b3d000a1b140078a6f0e6a004c58f8efb169a01743c787950f32013c597846707de01a207acb1f076e0f24775406980ba02145a48005001e2c7c77d8013167a1cd400a8a6f0d8a2d343c787950f32013c5978467166e022c3c38b3b02022c7458c80f5102e01a44a289f5167e358c06f892f05b610346f2406984ee2cbc5a4800f14de1cd43d587a914b626bc6f08a491c0e01a44598cd910761ae433987170e3a2632027cb370ab62c7c0458b27009e0472034cb1f16923bec2338c55054a0d146b18d8105b201a405840f5969a1e3c59b855b163e022c3c38b3b0f2a2c9c3cc86c51692003c53787351df6077407a8e07135e25144fa811b0f662cbc08ec1970951046e59f8b37001e2c7c77d8b1d163203e448081099ac6052c5a240f5969a077459b855b163e022c3628b1d1632178c74385f101ea1ed45978b450f66229c4804085802a2cf43c38b3b0f321e540098b1f16923bec1e180ed00a205242198de3166a386c1a08d6080bb2d3459e80050d8a2d24007801514de1cd40098b1f1df630ac6ae81dd00ba2cdc07c83ef010a091c1e888b3115e037a07cc7ad0f522d0423387d90d5a196c42540df967e2c7c1528d63070a2c12042cb4d166e156c58f808b167a2d2439a8c2b03ba003c5378efb078603b40428b3b164231644b985f105b231bc7038dc3135e2c9c4a28de701ea037c59f4085969a2cdc2ad8b1f01162cf45a48735185607740078a6f1df62cac59a8085128e25146f38b27167e06444ae81ff09520b6406fcb2f1b0a119a042cb1f01da0f0c5a68b370ab62d240078efb135e3784703834b0bc617c43068c2d10660e6c5a2405d96922cf439a801514de00143628d5d169a003c0098b1f1df6021412383d1114e22cc5a28b3f00ba0fdc2e5816916860acc19f82cb06720eb44788b3516562bb459d405d800a005459e86c51692021412388b3167e229c5a28b1f07a21cd45378d5d1ba630ac5a6800f00263bec02e8947164e037c59d8579014607b408e8b351c360acc208833f1c89037e59f8b3d0f7e2cbc3628b1d16322cac5f487e5166a037c19f834516862d0446687ba81bf2cfc08488cd12661eec5a184010566140c19c86c880bb00540028b3d0d8a2d240428247114e2d1458f83d10e6a30ac3e087bf1ba629bc6ae814304ee2d340ee800f00263bec43a887114b626bc4c38a491c0e25d402e8b3b1d3a03e42bf85790146037c502855d020e178c2f885ff0ca2201c4ec80b503a208ac044811f1015037e2a88c5c810b2cf400a800516921cd461587bf165e1f043628dd314de35740a18b4d001e004c58f8efb078603f40428947128a379c084811b01be04a459d414394763a7a094c7bf165e2c9c0cb87c1163e2c7458c8ddb19d6076c59a411b963e3bec5a68b3d0f7e2cbc1e180fd02121f043628735163a2c644558be91d3e037a084cb3f16820a940238d8281bf2cfc58f80ed07861eb441081c1119a10b46ab84430d5102165a480fd163e0f0c59e8015000a1cd461587bf165e1f045a681dd14de1b146ae8dd3001e004c77d887510e2296c4d78de1130e2924703834b1d3e25d402e8b3b1d3a03e4084808505ea037a042cb1f01da) ((.seq (ReplayFast.packedGroup 6 0x271c59d856b168a042434b869301660a740a482d9086634dc0e48b35114a386c7928ea5067a358459388f50d8606743518efd0fb62932084cb4510421eac3cb40cd80162c7c5a583cd000a03ac0098b49168e017407e886b019a00145a58013163e2d2477d83cd00662cdc085810903f22cec3c08b27033a1d0c10583f9168a16542b5801501d6110421984391a6e0a440598141166a09ac34b86e50ee5042e00a8b1f000a2d2c10583cd01d62d242d785bb1a6e02fc730410996922d1c07e8015163e00145a5820b079a03ac0098efb03f216541fc8b3b0ad62d14084834712c2110421984391a6e02cc59a8697021638c4593819d17f60a44135877482172d2c58f83cd0026001410585950ad60fe45a288210f5607e459d8b491df603ac5a380fd02120d1c4b0843301661a5c44980b1011200542208d37166a27cc78f8447088a192c2b2805d10d6002c418882f0fe207c41b8897c8213004c5a58b1f000a082c1fc8b45079a16542b581f916762d2477d8033166e002c4e3805d10d62d1c07e801501d6194c58e8b1910421eac5a0825f1eda119c47388eb165e2b6c0cc86a30d26224420586b9084e1dd422084391e5a0d7a00ac00b1696004c58f8b491df600141e68033166e082c0758873001200543bf8b3b03f220b42b485a30b4a16c42dd8b45016602f40528b351c3602fc08a81c9114a042c44e89e0817f31dc5a3401580162d2c0098b1f16923bec00283cd00662cdc3e18a690e6a082c0758001163a005407e8c39168e1b1408a88e51a2209ec40f83f11266226435c8a4b168a1a641e7882d0ace06ec32785a30b622cec77b80b103921f8c4c3808d1892052c3bb401580162d2c0098b1f16923bec00283cd00662cdc3e18a690e6a082c0758009163a2c9400a80bf0d8a045413d881f0212046c7188b27033a021408f81290c9e168c2d280b113e602cc4618efd04e2022404680210fb61d543d0814302962cec0e1873e82971e84362800f14d22c7458c87e30fca1d943b18b350256042c49985671dee140c3f68b430cce1ad44314143963e00140758b4900122c745928347085a2a8c44b84090e7e2aa405441299692002c08a86c5001e29a458f80051696082c1e680eb00262c7458c81f90b2a0fe459d856b168a1f943ee88a502563a94497840b068e10b208fc0bf00162d2453487351696004c58f8efb000a0f340198b370f861b1440f80150212046c00780eb14b63cbc70589870cd622945a283cf105a159c0a3864f03062cea08dc6c51692003c0058a690e6a2c7c5a583cd000a004c77d8abd0236252c4178b270d863364497886d0d563b042d281f91675046e5a4800b022a0d1458f80051696082c1e680eb00263bec6108549165e1fc40238199061616cc18480b1016607e41fc80610036022405441099692002c08a8b4b00262c7c77d8005079a00cc59b87c314d2082c0758b1d163220843d58b3f03920b642d88315016607e42ca83f9138e1fc459d856b168a28ac51886971122238c3d240bf800a004c5a4805d10d62d24009800500ba2d1c0058b4b163e3bec1e68033166e1f0c5348735041603ac05f894b164e067404280cd995e109c63b8347081615c2042cb27166e2c7c1e684330b7610e405889c71dfa02343ed874c80bb2d1c58f8b4b04160f340758efb167e0f1c1a584330b76110c16480b106da164a00ac00b1696004c58f8b491df600141e68033166e1f0c5348735041603ac58c8b25074216bc2d185a50b6216ec0588043011a0054362811504f6207c0e48ac51c622c9c0ce8efd05322a0c11c874d165e286c4d98715153a1e8a005cb4b00262c7c5a48efb000a0f340198b37041603ac5918003162e2c6c5a683a10b5e168c2d285b1016202cc0218089001601747088d37165e2cd423381c9010a252c593879d033a230c5fd8efd0042073400b8135089e04ba042cb1f16960f345a6800500260e842dd8b490b62010c2d7820b01d601747088b2f08ce0fbc00a8efb039234dc59a800b0b4602cc78f85a500662cdc72080691c62382c593879d114a06743a18bfb168a0a442f980a7037609ac3b9405d80162c7c5a48efb000a03ac5a583cd0416004c5a683a10b4602c404485b1008602cc4f985a50c2216bc2a88033166e2c8c0018b1716361e343bf8b271676067413181e7012e3bf414c811310161f6c11c8229021a2cbc069847108ce0f942f6400b963e2d2477d800501d62d2c1e6820b00262d341d085a3016202242d88043016627cc2d286110b5e15440198b371646000c58b8b1b00ba3844597846707de0724005894b164e067446182911dfa00841348017101611c42f6400b963e2d2477d801316960f340028b4d074216c402185af041603ac02e8e11165e119c0e485bb07de00542d180b1011a16942a88033166e21c40348e311c162c9c456819d1dfa0a3c36a823f001501a658f8b491df6004c1e685b103920014075820b0b5e34dc59a8e1b067a168c0588089008602cc15282d300460acc5a288a51e4a2c9c0ce829104c609a4054405d963e2d2477d800501d62d2c1e6820b00262d341d085a3016202242d88043016627cc2d78f1f0c22154402e80fd07de0fdc5a38467108e1b145398b2f1c0e24bc4998429033217ac44c8299168a09a423f405d963e2d2477d800501d62d2c1e6820b0026) (ReplayFast.packedGroup 6 0x1cd40078dc31c0e09447338e3103f62cdc141828d051203d40098efb003a17c40b7818705b22a342f381c90b86119c43b8b2f00da01940b08cff02171b4c37b401d9692002c58f8005040a2c9c4a3801514da1e6410581e916760e6c5a28b4d0e6a003c6e18e0704a2399c0fd8b3705060a2407a80131df621d4438801d0216072430186430672178c1be855d140a275c314814702d219ac4218dcf1729042e00e8b4900162c7c0028205164e251c00a8a6d0f32082c0f48b3b07362d145a68735001e370c703825103f62cdc14182890d8a2c7458c8b410216180c32183390bc6179c1be855d0b9228144eb8629028e05a420881c10cd6199c46f8b430d7a3b04719410b9692002c58f8005040a2c9c4a3801514da1e6410581e916760e6c5a28e671c6203d40098efb0216046e1398e1a82172d2400a800f08ce2cbc5a0801d00162c7c0028205164e251c5368799041607a459d839b168a2d3439a8dc31c0e09447338e3103f62cdc141828d05122c7458c8b350216046c036833f1686387406086d9023e00545a48b271c620cfc70e800b128e29b459d839b168a2d340078dc31c0e17e431e818d0bc601942ae8cff140a37fc4eb866b028e18a208dcb4d002a2d2400580f500262c7c77d82cb1aca0e5c1c98e1d0c52194454685e70b8621da085cb35169200540078467165e2d0400e800b163e00141028b27128e29b43cc820b03d22cec1cd8b45169a1cd46e18e0704a2399c71881fb166e0a0c146828901ea03ac77d8b1d163202e4403810b00da0cfc5a18e1d01821b6408d811f82ca05840a786d3172a19ac4888e0111be218c7608f3682372c7c044801500162d24536839b168a2d3407a80131df62c8c0018b17163617e431e85e30aba0db450282cd13ae0aec4e5410b963e02245a680151692002c07a80131df62c8c0018b1716360b241658ac91aca0a9c1b682b91c3a178c32884250722272a00ecb4900162c7c0028205164e251c00a8a6d0f32082c0f48b3b07362d141288e31050603d4575834b0d5e183444b40159692002c07a8b1f000a03ac0098efb168e03f404184410866111421c8443080a010c59b8015003a27040348b27033a0814148828f1dfa02c413187d50fb60336046874f167501a65a48a610e6601a200ec015163e2d2477d8005001603d40758b4701fa020c2198405166e004c2218043087211045918003162e2c6c5a6801d1e3e02c44f980b31a6e38440448b35165e386c2338403039225140668b27033a0504148802104c6097413480a901a6202c06883dc819b2c7c07587930d9e1954378819d0df500765a68015163e2d2477d8005001603d40758b4701fa020c2198405166e004c2218043088208140f4820d164e2cec71889470e66020432a83bf08ce3da400e4081963e03ac3bc81f11e0d00765a38b49163e00141028b271c620d2c399800b128e07a459d820d169a005477d80f501d603f40418433080a2cdc0098443008610ec306844108ce2cbc11c8f2105262cd412e82691c361b7c0f88d030dee19cc16482cb0da6175c15382b50e81005658f8b491df6001400580f501d62d1c07e80830866101459b80130886010c21c84450e6a29bc02880150162023400e89c10f861d340348b27033a1f6c77e406981022d2200ecb1f16923bec5a3800b01fa020c21980510e6a001407a80eb080a2cdc0098443008600745978467039225140348e310d9e195454386f080d3002c5a48b4701fa020c3068b4d14de1cd400980f50886010c58f8efb003a2cbc23381c9128a26bc7038a8d000a03ac21980150162023404480b313e6101459b843908922c8c0018b1716362084593819d02823bf401087db06ae005c5b8855908e627142f6837b0b8a202c4ec8354803b2d3458f8b491df60014075800b01ea2d1c07e8083086600540588089016627cc5378735088610e42208013033208e414c8ca304d6099c12e826916762cd470d8f2d08060d04626801d128e25145938b3f0ffe337a00ecb4d1692004c00580f50886010c223860d1646000c58b8b1b135e141470382610abd005658f8b491df62d1c00580fd010610cc0288a6f0e6a004c07a8443008611143068005041608140f48283164e2cec7188947135e09443f886af0d362952005cb1f000a03ac0098b491df62c8c0018653162e2c6c5a583cd041600cc59b800b002a033408a806903f216541fc8b3b0aca15ac5a281090d2e1a4c08587810eb61d640598b27053a052416c8337033a050478f8d3703920a441478efd166a313445286230c421f543ed8e1b1d4a0cf447a801d025e04d463f8b2f12ca1c42085c01316962c7c002820b00d20fe45a283cd03f22cec06685950ad604243498b491df600cc59b800b138e164c08a8a6701d6194c58e8b1902160dac07e836915b602c416c81c9114a1b0c45a86a280d32d2400580cd022a005458f80051696082c1e680eb00263bec5918003162e2c6c2d785a30b4a16d469b80b113e602cc59a80891c360cf40348b27033a0504148802104d6097413480d305c6098c078c00316362c5c5918021026a2cd470d8b1f1df62cec5fd8c4d015203c42078501057a0cba034cb491696002c0668115002a01a4718410b9692002c0668115001e00545a58013163e3bec00283cd00662cdc10580eb163a2c640fc859507f2))))))))) ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x8e58f8005041600540058b4914da08340f48b3b040a2c9c4a3839b168a1ccc0078dc31cce38c4011819308da017e59a82b31c35008e0118b1f000a082c00a800b169229b410681e916760814593894707362d145a68733001e370c7038ce7130e399c71881fb166e03d40098efb00da099c59a8e1b0dbe244c19f84110dee359436786d306720b74597816100be3242036c023163e0014105801500162d24536820d03d22cec1028b27128e0e6c5a2800f0e66339c4c38dc31c6200745a680eb050e0a4c2ae8641140a29544eb84590c5233fc0a3866b1bfd008e00a8b49163e00141028b270e66002c0078dc319ce399c4a38e31041a00745a680f500263bec11c8b2f08ce0724170831505be13f200ecb4d1692002c00a8a6d001e03d458f800501d6004c77d86c5003a008c07e83ef07ee0e042338911108e24bc59780cf1c0e229c459819904722d14036829d0be20b6414c85eb04ce170c2e08b3510ee0cfc70d406d801600543628b49004603f4536800f169a0fdc49788a7168a00141f78467165e08e40cc88471c0e0fd41c083e3003a03d458f80eb1df62c8c0018b17163602c405989d90112027c40580d30bd609743008298804700745a68b49001603d458f800501d63bec0368b27033a008c3c78787166e2cec202823304c604da011c00500da2c9c0ce801d002a1b145a48735169a002c536800f01ea2c7c07580131df61eac3d48023053a052416c8efd02362cec13184eb05322cd4119825304722cdc40f8b2f0fb6119c0e488b3128a20ec52d86731865046e009801d163e2d2477d806d000a2c9c0ce80230292050416c829d169a0054007800b01ea03ac08d8945167e07242338b2f0472328c14c8267166a386c796833f0ffd046e01183370c6e17c400e80150d8a2d2439a8b4d001629b400780051bc226bc1be8e07018222cc55e8ac3146627fc66c839b0aba2aec2b78f110bc5008e002806d164e067400e80150d8a2d2439a8b4d001629b407a8b1f01d6004c77d8009163a2c6441087ab164a101405889f301662cdc044808d00462cec13180a3013a025c0528b45035a202c08488a70afa22542a188f51206207c316863b02823bf435581c30fb61a1c39f875480472c7c5a48efb000a03ac00580f5003a02c40448405166e02cc4f9806d164e067439a8b4d002a29b400780131646000c58b8b1b0046251406c80a313b2027c053880b026a046c0548e070fa6261c08f82e10c06190c16d829904560504133825d166a034c7968981081e04bc3ba8577106d047e59f86c5163a2c640e48b41108e175c46688df0cce3b0440f8ceb0d82241c142411b963e3bec07580b10112000c58d8b17164602cc04f811313b22cfc0468405166e27cc593819d0d8a1cd40078b1d1632094c1148239103e034c59787e50fba03441a884670d4607241528dab11b60e1416d837b1dfa15643ed810c81b320843d58b45114e3b12054cb3f163e2d2477d800501d6002c07a80b1011202cc4f98b4d0026276404f880b0bce1804301829904ce046c59a4023963e2d2477d800501d6002c07a801d0162022405989f30e6a2d3400a8a6d001e296c6f089af130e381c01188b3158e2af456189fd13fe3364639855d13ae2aec5a2870b0f6d008e5a48b4d001600545368735001e26bc7038a5b130e378458f8efb000a03ac07a801d016202242028b3700da2c9c0ce86c500262c8c43a80030002194c58b887316361eb432c8023165e1efc2338c55103e0f2c0e48345054a360413b87e7166a263c321831505b6012c67783a5060a1a1417785c30b8a2154175406d803a2d2439a8b4d00160054536800f01ea2c7c00280eb1df638c44a38e6719ce370c3ca89871c0e030405889f3016601b40448a911526036459d82630146027404b8b451016229c1d280a913f90366002800b003a2d247188947002a399c39a800f1b861e54060806d15222c7c77d80eb01ea02c40448405166e02cc4f98b4d1c0e339c4c386c514da004c1cd8b4513b2027c4058023165e119c70981c90c8608aa011cb4d000a08e401140c196922d34703800b002a29b400780f5163e001407580131df60a742f882d9061607240e28467165e08e465182990bc62cec1338551166a0e6c70d8273168901b65a48b4d002a1cd4005800f1b86381c67389870f2a007407a8b1f000a03ac77d80b113e602cc044806d1676098c051809d012e06b440583a501b202a632880958aba17b2036cb1f16923bec00280eb001603d400e80b1011a101459b8b4d002a1cd40078dc31c0e339c4c387951cce251c71886c514da0b040118b2f0f7e1b3c15b8e1280472c7c5a48efb000a03ac00580f50162022405989f3169a004c5918003162e21cc58d819900da0b8430182990bc61b5c2f3825d04d215640698617012a008c010847480db00140cc8b1f16923bec075800b01ea02c404480b313e6004c032860119460a641338269166a386c19f8ca71aca02a2032cb1f01122d345a4800b002a29b407a80131df6178c2f385510ab20db404a839b059a0ae45a2401d802a1b145a48735169a002c536800f000a2c7c3cc820503d22c9c59d894719ce370c1288e07003a03f41f783f708ce244449981f1148e053406086d8803b2d240058b1f000a08145938947002a29b43cc820b03d22cec1cd8b45169a) (ReplayFast.packedGroup 6 0x1b145398d5d1026077400985e31ae60fbc1fb8b4108ce03e4423884b12662cbc4d484af0a86066c1a68b450ace189a009c005167a1cd40f28b4b09763a4458f83cd0c1e18442cd81f90ee22cdc59d8b271d9a38c41a6851c80172cf439a81e5169612ec58f8efb079a2d1c1a780ed01fa25840eb84330a762cec6168ecd0a39001658f8b491df6004c00280eb001603d400a801d022a008c07e88e500c2072400d82d9080a2cdc3c7879301010186536800f128a054200dcb49002600140058015003a008c003811507e20f84158800f01ea2c7c0758efb1646000c58b8b1b167e0724040834505b2251c3998ce71b86308464f898707fa2cbc0cc804705ae019405880b301ae0184044801b04ba034a032cb49002a007408a8013000a002c011800701021ccc4a38c21165e011c0cc8b1f1df603d407581c905b2101459b89c1001e370c1fe8ce7130e0b7432188e501fa29b4105820503d227f46dd8b3b114e28d44eb8b4502d218a4133827f166a058436f810a800f04541f883e105620fbc47280fd14da003c07a8b1f01d63bec43a80030ca62c5c58d8009163a1eb439a86c51a2224cc45388b3115e2d1459f81c902d20d1416c8315080a17cc59b8b3b13821f0c0ac8adb079628bc40f88b707fa25944b18b35000e1f9459781931422246c02385d10baa2b3c16b877d0601008e00e8b49002a003c005800500261eac3d48023164e0674032806d010222cc4a28eeb107619f469a811d0fe22cdc189824080db008c5a4811501ea2c7c0758efb0e6a1e3c59b8405023a0b644a281c880cb2c7c00280130016005400e8023164e08140ce8b4914da003c07a80eb1df61eac3d48065010222cc4a28eeb107619f40368d351842047477e87f1165e2cdc189830b01f62704148828f016227f41318ab30199020658f8005164e08140ce8b49002a007408a800b01ea03ac0098efb1646000c58b8b1b167e07241a282e105b20ce416d82911a6e02c44f980b3028209ac131825d04d22cd4044802101810196009800b002a00740118b27169229b40028b1f1df61cd4362806500d2233c471806d0d562d4440f8b2f0f862a2c59b406d9692045400780f5163e3bec18682db039222cc69a87f11dd501a6362811514da003c03488b31dd62af4497406981ea2c7c0758efb167e072416c8315080a1fc40ac8b3680cb00543628b490e6a2c7c0028013001600740118b27040a067408a8a6d001e03d477d8aff159a01a459f81c900ca190c18a82810bc21f847b083a480d322cc5628eea80cb2b5458f80eb0392037c1708b3704f60a62011cb49022a003c07a8b1f1df6399c0368068803b2d24005801514da003c07a8b1f000a03ac77d87ad0f522d3400e80230132019407e83ef07ee0e041fa8b4108ce211c4258b2f1c0e19d411c8e11125e0a7430088a7016202cc2f58b450112020204cc023003a2d345a4800b01ea2c7c00280eb1df602a459d826301320a440ef819d166e1e4c59340a9963e03ac3c1878b166e2c9c2028233033a3932032c023003a2d345a48015001e002c58f800501d6004c0328b3b04c602641488f1f1c220a540ce8b2f164e119c4a3819d164e2d24536800f01ea2c7c77d8de1135e23840e283150caa072204cc00504c6008c5a680151692002c07a8b1f01d63bec41087ab053a190405889f3016617cc044809d012e02945a281ad0212202c453857d112a106c3164065804600745a68b49002a003c00580f5163e001407580131df62c8c0018b17163601944a38945164e2cfc0ce80f1051e0a7414f82e10c0202c44f980b31dfa072404480d9013e026423380a910162cbc71285e90a960db43eb82b9059903c60028b27033a2cfc011801d169a2d2400a800f001603d458f80eb00263bec5918003162e2c6c11e822904722cbc23381c9068a0b8416c833905b60a4469b80b101660504135826304d22cd404480d9013e030670d80d305c603c2032cb4900160054536800f01ea00140098b1f1df63784032807f033a06644d78b27165e0714733846700db0c540e44065804600745a68b4900160054536800f01ea2c7c00280eb1df61eac3d48065116620ec33d867d16c226bc5b98e0716ee2dec036828f053a180405889f30166179c04480d90103027c04c880a80db2d245a6800b002a29b400788b30f521eac41d867d135e381c7338b271bc2008c00e80f5163e001407580131df608f41148239165e119c62a8345054a2dfc5c18081053a052416c830b052234dc0a082d304d22cd4012806c81032d24005801514da003c45987a90f5620ec33e89b10cf6008c5a68bdb174e2e8407a8b1f000a03ac0098efb164621d40018b171636002441080b10166022406c809f013223a440580d306a22e345b68b6716d2291c5f98a1316b1019600580151bc2008c00e8b4d169229b400780f5163e001407580131df60204147829d05c2180405889f3016607240328e07135e19dc2eb4081801600546f08023003a2d345a48a6d001e03d458f800501d6004c77d822904722cbc397846718aa26bc0e48e0701820b8418a80b31a6e036404f8099166a01b60228e1a804700745a68b49002a003c0058005163e1eb43d4820503d207ec1068b2716762cdc4a387331b86381c01183ef07ee2d04233891110962cbc04086f111c213fc02582a11e55))) ((.seq (ReplayFast.packedGroup 6 0xfc20985311ac900fe5a284bb07562c9c3788dff0e9214945024023800a2d3459e873503ca004c5378b1f16362c7458b8b19118e2ec45918b25004630ac3628dd303ba357413b806b00da00fc59d80790bc61b5c2f3855b0b8e170c59b84510f7e1f0465f8b2f18120e242918c0117722fe45e18bef18be2f945ea8c7117ba2f345f68bc517ea2ffc60386a10dea0f1470d8e1d0ff901e600780f5000a3a4458f8efb0c06183c28e8389033e2cbc59384671cce072201fcb3d04ee2d340ee80050e6a07947488b1f1df62c6c58e8b171632231c5d88b2310ea21c4000865310e600245928b2b0fca2cd40ca851d0c1e14ac54685e30bce24ec2ad85590b8e170c59b84510f7e1f0465f8b2f076230242918bc31802317c5fc8bd517de2f740618be517da31c45fa8bcd17fe2f146028daf0dea30340298c0f00f605ec096803f17bd01b659e86c5069e0d3412388b3167d01ae59e873500461b146e98277169a004c61581dd000a07945378e91163e2c8c0018b171636023c25d8de1092e122c03580990bc601b432880e701d201f403c40999676023c43980090aba04ec50280818afa290c4ef406d80d62cec0098023011e378459e87350d8a374c13b8b4d18560774007800503ca03d47488b1f1df6178c2f886070ca201b412388a7168a15e40518807010238746138b0f082214e2040c005011e3784245849707562c9c5918003162e2c6c1d286290e1e36a2036cb4d000a1cd40f281dd0bc61944306850d075612ec04786c5001e004c53780f51d222c442168769020e138a035c0050026008c0478de10916125c59e87350d8a374c13b8b4d185607740f28e91163e2c8c0018b1716363afc03685e300d6194407380e900f336a41d2406d967a1cd400980230d8a3afc00283ab164e143c25d808f1ba609dc5a68c2b03ba003c0f28a6f1d22156c2ae8b37140a1da43df876b0ca218f45978d0d0dee127433986d31c76175a035c01300462cf43628b4d0e6a30ac0ee8dd304ee3afc00284bb14de023c1cd8b4500d6091c4578de10916125c1d58b27001e079407a8e91163e3bec5918871000600242f185f10ca21da41d28b8f1392170c0c287490e9609f437b876d042501ae002850d0976023c5a6873503ca004c53780f51d222c7c07687911066275c3068c611409008e0028b4d167a1cd40f2801301ea3a4458f8efb168e020c1a78445088614ec01180430a3a0e24035819f165e2c9c2338e3103920a9458082fa8047004c041844b0866183458f8b4701da00145a68b3d0e6a079453780f51df6023c25d802310d601e459d806d03ba178c2ae813b140a2d142be83ff01460e7c1b080b880db2cf45378735000a204c51084970916129c0364079800a12ec04780130106192c3068b1f168e03b41a78b4d167a1cd40f28a6f01ea3a4403c81dd0bc631bc2f385590aba04ec59b8a0514aa2d144eb83ff0f2207bc40a867b1442122c253827480f3008c43580050976023c5a68b3d0e6a079400980830c1a2a3422484330c962c7c5a380ed14de03d47488efb1646000c409881b14421f9c24b848b094e2c0c1638aad0ed22c142ae8139094a09f410940238026020c5a38b3d14de1cd45a68005167e125c24584a700462cec03c81dd10261a0c0364079800a2cfc24584970976023c0098083089610cc3068b1f168e03b45a6873503ca29bc07a8efb0bc6179c2ae8789027606145028b45118202ac2be83ff06c60e7a036c433163e3bec59d8c59166e2c9c002850f011e10ec32580ed167a1cd40f28e911646000c58b8b1b1026206c336867b0d7609dc68686f11d3a35d436786d309c61a7c1ed8a1d0c56305c6d440238026020c21e864b167a29bc39a8b4d00da07744098683004501b60028b3f094e122c24b84bb011e2d3459e873503ca004c041860d151a10cc58f8b4701da29bc07a8efb1646000c2f18c6f0bce1e2409d81390b86230413e8aaf0425008e0028b3f094e2c9c25d808f167a29bc39a80f51d222c7458c8813103619b433d86bf04ee1f9c3f18d0d1aa21da459a84890ed61dbc4ff8b431c02220448788c080272d340028b1f1696004c032802301d6068400a86e3036e007401285bf074100565a58551163e0f340028b4709de0d3c5b7808f094216ec29d86c705e2005459d4065969a18741f48b468047004c5a58b4d000a006c37181b7003a008c012c51b00f21462011cb4d0026006c0118869000a2d2c00e8b3d0d8a06dc3718551163e0f3443a88730c1e14842df84fb0bda0bc4270877109f2077459d856b0c2e186430a8b27168a0d4c0848731114a264c34b86930dd63a9400c803711ea038c403884c804700145a58b4d0026006c00e8b3d0d8a06dc3718551163e0f345918003162e2c6c59f834d006e146c30785bf0a5614c427d85ed05e2166c27082c90596077459d8b370aca0aa415383531d9a1a9c59a8025003e068a00ec4a107e621a459f401b967a2d2c2a88b1f079a00145a3834f01da25841d785bb0a760bc459d801509de166c7668b36802b023c25184a107e62cfc33f894103e23b42009cb1f16960f345a680051d2212ec00980eb0342082c1d085af0b6216fc78f804303ca14741a183491c36119c59a8b2f04ce08e46d64013800a2d2c25d8e91169a154458f83cd163a2c643d687a9167a1cd40f2800b001e) ((.seq (ReplayFast.packedGroup 6 0x17a42a281f108be2cd41768a38805b2d34009802300ca0154041853b0c1a00145a3834f167a36f42f185e718de00b42ac8b370f7e00fc597847702e90156041853b0c9600145a3834f167a39440ee802d09e636f47328e050bba1a0c5a18c0b103a100c13b862a805b020c29d8445086600145a3834f167a39440478b1f166a00b40f084a7004e2cec02a803718b101565938b2f166a2cf459b83db0d9e19ec33981fd0ded00b658f8b4701da0f0c59e8005167e28842578e0b11520d4c605881d168a2cec13b83ff0af2338427884f516861f144154027967a07c433d83528047004c5a68005163e3bec74880f500460684016800f14da06dc013805501fa0fbc1fb891100c237e442380cf0cea199c4ce834d125e1a7c28e88a70a62287a02ac027169a001401681b70046068458f80eb002603d47488efb00aa399c459803d164e3bac102834d161201e428e8a330a5e1484293855d052227cc05880b3028217b4134808902a901565a68005036e003c0d08b1f01d603d47488efb167e0d3403c851d151a148429881c90592119c59782390bc6179c1b685c3017202c443b81e90083036459d403d957e25146f04027969a001401681b7001e008c0d08b1f01d63bec0098b2310e2000c3298b171636023c1d5850d1bc22c9c24b848b0e66009c1f783f707020fd423389111bf2211c59788e10de2012c333899d09621a7c36981610bf205b42f580551b51009e016800507562c9c3998013011e378424584970a1a12ec5a681b714da008c0d08b1f01d603d47488efb007a01ac59d839b00822d1401385e70c0217c42fc860705263c84202826b166a2cdc70d86df189a0acc208832706521bda013c013005a29b400284bb011e2c7c77d80f500462d340db8de1092e122c01e806b16760e6c5a2804107562c9c733800f034203ac2e185c1004e178c30086030c160a4c79086170c3e0d7459a402790e2001424b887310ea122c2e180090b8224ec6078c0d180a2ffc5fa8bed00062c8c06485c50b8e2cec59387330a1a12ec04781a101ea3a4458f8efb0002194c58b8b1b163a2c642ad855d166e295450289d700ce09ac13382690c3e2cd46d48e1b0dbe313406582b30dee04cc01380c509a62efc5ef4067964e00140d08b1f01d63a4414984590c82121c033862880d72c7c0758b4d000a098c0f48dad053a18040c285e6808300b43628023000a2be41d58b270e66004c0478de10916125c25d8a6d1d222d345918b2516362c7458b8b19118e2ec461a8bc117962f4c43a887110e600241cd8b45008217c4328806b103e0f2c13b87e50fba2cd41d28b8f04de170c2e2893b18ea303c5f58c0d17e230145fe8bff18062fd43448bed064a0ec2035cb1f1df603d40758405166e00145558af907562c9c399808f1bc2122c24b8e91100200fc1d2826705062cd405986df14fe1fdc37b403f90ea21c443980090b8e170c2e285c1175e00fa020c013005a29b400284bb011e0e6c5a2802315561b1457c8b4d007a0eac59387331bc2122c24b81b7001e2c7c07580f51d223bec591887510e2000c4398009151a178c36b85e71276156c2ae85c70b862cdc50280c9181e303401f881f04ee03743b587650ed204c43a88637013e29e405c403f980a2ffc5fa8bed16462c9458d8b1d162e2c644638bb1186a2f045e58bd30f621f0463a8bdd17d62f545f88c5f17fa2f0c63c8c02807b00141d58b270e66023c6f0848b092e143425d81b714da003c0d08b1f01d603d47488efb047a08cc11f823911c20be40358b37165e19ec33586730dee1c5c4ce896908ce1a7c152803f00822cec13181e91a8200f414e86410be60ba2020ce671bc20e6c0578b44807f1ccc43a8b19164a384c54d87190e0100b658f802301d6004c07a80051d222d345a3834f01fa2584221802d00863994039402d963e3bec011801301ea03ac5a380fd000a0d3c4b08433080a2cdc21d860d088206845a6808f0a162a3401f802d051e178c2f3829303aa3c8410285590b8e09a459d8b35164e1ca436f8e310dee122c36986cf0e4900b601f8b1f004603ac00980f5168e03f4002834f12c218345a6850b151a12ec77d8433080a110c21c84450c9611040d08e91005a12ac253848d0932081459f80b1016606146a08d371152022404685ed168a15741ff807c805b08e4597872f0a16023c5918003162e2c6c59388e100d638c433f866b0caa26744b484970916119c34f82a505f600b418280411c5101f60a28b3a80d708e4597823f164e238417c8ede807f001428584bb011e2c7c01180eb002603d45a380fd069e2584219860d1d223bec5a68af915a629bc01f85e30bce15642ae8789027628145a288c115e22afc3c88e3105062c9c2468184807f023c0118013169a001401f867b1442129c470403f963e3bec01180eb002603d45a380fd000a0d3c4b08433051202c404480b304a62d3411e8a6f0e6a142c25d860d103e00fc59d8099013a025c25c403f963e3bec01180eb002603d45a380fd000a0d3c4b08433051202c40468089016629bc39a850b0976023c202864b0c1a3a445a682c1085e0c5a011c01301ea2c7c77d8b4d000a2cf439a8a6f004603f461c83ef07ee2d1c5a08467122201846fc884718561b146e9806d0cce196c4ce89a903ba357412389330fb21a7c4538a4b168a) (ReplayFast.packedGroup 6 0x2c7c009802300ca00b402980eb0342019c37181b70a3214bc30785210a622a3401f804103aa0a3c2f185e7167608142e18b271cce2cfc1a683c9006e21dc16480d906da02e2020c03f000a2d34009802300ca00b402981a100ce06dc37185190a4e1484307852f163e03ac11e8233045208fc59b8041167e37847338b27107208146a08efd02822cec3ed806b016201cc04685c5012a1d3a035cb1f076a024c06c80ba80832d340298239165e08cc59b803f000a004c0118065005a068403381b70dc614643078a8d0a4e14843268029163e03ac5918003162e2c6c1e48037008217b41d285590aba098c13f8b3b016202cc06c808d013e3c1400b8cda80832c7c01b83c9047a00140d08067036e1b8c28c85210a5e03ac2e18041040a0a446a080b1016609a459d80891016027c06c4041800a068403381b70dc61464298834d00fa2c7c1e486dd006e08e45978233166e08fc295852f0052194c58e8b190f5a1ea4593806b1cce0be43958d630dfa21dc32e87171096233446b88df0d1a1d3439c89e70d4604243598ea4807f2d3400280130046019401680530342019c0db86e30a32183c54685270a5e2c7c0758b2300062c5c58d8a710d8a01042f186d70bce156c2ac85c7166e020c59f85871cce2c9c41c82051b5a3bf40a0826b04d2207c3df803f165e049429180f68107170c2ae85590aa200140d080670d8a29c40db86e30a3214c4293853b0a4200a458f80eb069a0f2401b86dd00fa280c35b89310cbe020c7338ac1164e3474102826913e602c40c28141011204944054083963e00dc1e480eb059221dc1b68b450162274c2294041969a004c0118065005a001402981a100ce1b1453881b70dc614643078a8d0a4e14843268029163e03ac438823d046608a411f823905120a0459b8b2f074a1cb42e2881f00822cfc6f08e67116621a45938dc1107219cc77e81410fb6231403983c3126224bc43688df0d5501ce59b8b1f1646000c58b8b1b016202cc044808d00421d3406989e713b2026c0844041847e00140d0806714e21b1411c8b2f0e5a207c01481b70dc614643268281074a170c144823d0a6214ec2908b1f01d60d341e480370dba01f405986b7126224bc35c886d109a276404b804080cf0014041853b1d5e0182029c02d004601940098b4d000a2c7c58d8b1d162e2c644638bb116462c9459e80670dc606dc53886c5004a183c29d8a8d00e607742f186d70bce15442ad85590aba171c2e18b3708a21efc3d887c1007e32fc5978c090a4630045dc8bf917862fbc62f8be517aa31c45ee8bcd17da2f145fa8bff180e1a846a98daf00a62cfc2c388b310d22eac1e1834f081210b2029c005165e066c37180250a622cf45388b1f069a0f2401b86dd00fa280c2bb80990e621b3412c8b27166a014c6504099967a1b143718b1d163220545d582771486107203ecb1f006e0f2445388b310ee2d12039c005169a004c0118065005a2cf403386e3036e009429986c514e22c7c43a88710f5a1ea46158819001a19dc398872d0b0e1b345938b2f12f209641a68b35008e0a9417d8ae7109e2cec46f88cd1d81019e0028b1f168e020c1e1834f01da10cc29d83af071202dc01c8b2f166a2c9c0308e651c0a250426e867916862cfc56b8037166e30440458da118b22d1405c8b2113a6096a030cb47000a0d3c288802509e2316c5a1882510462cfc6298b40805b008c0328013169a001458f8b2300062c5c58d808f005a03ac0d0802900c21b8c0db83ab1bc22c9c1a683c9006e125c24583950a5e183c290852b080a2cdc033806b03aa0a4c79085e7167609a459a8da90d961b7c2918e210ded01ae593800503422c7c07588e105f219f437b806b1a6e3504390406b91c219f459382f90dee2c7c075887510e607a413f8b3b083e1b7c4c94067969a01840118005036e00b40d08013011e37841a683950a421934307848b092e2c7c01b83c9003a1b8c01480eb00ca29c403385e30bce01ac2ae813b030a2cec5028b450506275c476862880cf00143718b1f01d60a24140817280c32c7c01680eb011e008c0328013169a00145a38083078610cc0308e651282136c33f800d00e50186033801300460194041853b0c1a11040028b47069e00b40d08b1f01d62d3428a80610bce186c14940678026008c032808308662c7c5a383c3005a03ac0478b4d000a39440338e651282136c33f8073967e2cbc01b84a7080a34a2033cb4d004600b40098029168e0194041864b0a76019c728860d088200141a781a1163e03ac0478be3171214542f38b3509ea186c3e28dad040a07a40f88b3a80cf001443a8873050201842848e050bba18ac4ca84e280c300141a781a1011e2f8c5c48515166a2d0c27a86650f8a1a7c4708055904a129c59f402d811e008c0328013169a001458f8b3d1ca200b437181b71bc229c461586c5069a0f2401b8497091620540ee827700aa179c30786511b7a0e940828b3480ab2d3459e81dd000a06dc0118065002600fc59b855b0bc617c430783951b7a01d459a8103030900b659e8e51011e008c0328013169a001458f8b2300062c5c3d68b4701060d3c3068433088e10fc02a802d08d214242678e651c0a13644a084db09ba19e433f8b43167e2cbc20180370916129c59386f115ae1b4459b808b1b42156c0d88b2113e2))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x2d2c1e68005168e008c21985bb0a7600540138b27094600e2013c00b163e2d2c1e6878d0f0a2cdc59d855505e1005658f8b4b079a3bec25d8c2d08ca1dfc59d400b963e2d2c1e68005002a1b8c00e800b004e03ac0d0820b00bb014c29085bf079e16545a2856b02120174232803719162cea02ecb3f114a1baa029c513004a0d2410a4027801600145a58015003a1b8c58f83cd00262cf40208b2f0316009401385bf08ca2cea020c72d1a3d009e5a58b1f002600547728b3d0d8a29ac0058005003a1b8c1e6887110e61eac3d480250b7e14c42cd83f9166e2d146928b13001a19f4398812304b2256401b8d63114a20ea005c0051696005400e8b1f079a009c07581a1041601040058b3b1a8216bc0fc400b963e2d2c013820b000a06840758015002604541a48efb003a1b8c1e6800b0a3a14842df80b3079e16545a2856b0d2e0422005cb1f1df62d2c1e68005002a00740138033166e082c0d080eb002604545918003162e2c6c0c584d7165e013c593800b0b46169405980b11dfa050401080168017004c58f8efb16960f340028015003a009c0198b3703162cbc3e884ed0416299c0058653163a2c641e78595138e2d142b58a2b0212233c47188d90d262b6c351404f800a062c597872f166e2c7c1058013022a003c77d801d079a194c58e8e31010e19cc3338657009e2a5454b81c90d1a16c44e38ed4809f1b3c3978b1f1df6031c6f986f9183e07244d0848905be3cc434f4041963e3bec5a583cd000a005400e802700662cdc0d080eb002604541a48a67001e1b8c0058b1d16322be457286c50e6a1f0c40f803f0fca1f74018812b09da24cc497851d113216fc1e78b44807f00145a5801d00ce2c7a018c6c515ca299c007887500122c7458c87e50fba04ac4998a2d15ea10aa013c005002a004c08a8349169600743718b1f167a1b1439a8c251a4a2cbc59b819b0316391c2cd4015963e2d2c1e68005168e0d3c0768023088216ec29d80150342082c013802b08ca02dc67185950072144c59d8b3516862c9c27a86210d96199418d829080572c7c105800503420f34011843d08822d1c076808f07e61284251867f001a2cfc59388f31bfe20945a08b4307ce13c420187c71676098c6a0856900623382013cb1f16960054105800503420f3401184390b7610cc2208b4701da3bec25d805d006630b405983cf08ca16545a28b3b0ad61a5c01382911a6e09ac59a8f2d0ee9009e00284bb163e3bec10581a100262afc3e18e310109005658f8b4b079a008c29d85bb168e03b4002834f002621c44398b3d002a0ebc00d859b08ca00e405b8b3716762cd43e18ecd0a2e256c0134023963e2d1c0768005069e004c05f842108462d0c1f3840b1682208c2b8401b967a2c7c5a380ed079a004c002808f07e6128425186830cfe2cfc59386f106f213dc6ff8825090a09dc2448b4309e202fc1e9843d0ad22cec1a98d26802b2cf458f8b4701da00141a78b4b079a004c77d8e91097603fc39a84330b7610e429d8c2d08ca1f0c59d8d171d9a19d4132851d09da137c5978c3105ee0d9c7278efc8017004c0028b1f0046002c0d083a10b7e005437181b7004a14741a48114802b2c7c011800b074216ec00281a101d62d2c1e680ff0029002e0118b4b0026001458f800b0dc606dc00d80250b7e13041618ee51675006e59e800b0d8a008c5a58013000a2c7c0728115184a13041a48b2f0b7e0e22005c005168e0fa400d8e910015008e5a58005163e12ec00e8b4701da0fa400a81a10035004e0028b1f00022c745a680130046010437181b7007e0d640158b3d01d6083402783b707920ed404980f51c162d1401289eb0a42042405d806b0d2a03ca027cb1f002600ac59e820d000a06840758041007e0d643718b4d01522cec1318d41053a190405980b1063e27cc04b809d011206b440583a48057004c020803f06b22d3400281b70dc6008c5918003162e2c6c3cc878f0f0e1e5459b8b3b164e156c0cf804f00ca00943078527094a2a34088802b19ee048477e404f800a004c01f8795164e067c5a6878f166e156c58f808b0f0e2cec3cc80410d8a29c41ac81b70dc6008c5918003162e2c6c07a800f0e6a013c597846706920fbc03c851d0bda178c29085270b8e171412280b5005633dc60a403f969a001402081b70dc6008c0098b1f169600fc1e682110b5e168c2d285bf004a3bec02980b101162cdc03981a10a3a0d0c70d8b35017a34da039cb1f000a01043718023169a06dc009803f0b7e009477d8b4b0422168c1e680530162022c59b8b3d0d8a1cd4539877f17ee019e59d86b100a220b4084405380ea01dc28e405196962cec2b488730012290c4f040418046004c5a68005163e2d1c1e1834f01da0fa44b08441086616ec01f802d167a068410680671a823bec0548b3a805b00b458f403f963e2d2c10884c08047004c5a68005163e023c01183ab003a2c9c5a587930f160d643ca8de1166e2cec59e83c9046603ac0d08405053a0752011c013169a001458f8b4707860d3c07683e912c211040118b3d034208341478d4104662cec59b87810f062c9c2518b4a80472c7c5a380ed07862d341f48005069e25842198013004600b60288795006a2c9a011cb1f168e03b41e18b4d07d200141a789610b76004c5a58551094606d2009cb4d000a) (ReplayFast.packedGroup 6 0x15c3e3843115ba012c02480db02ba004422d4045964e07c436f867f0ce61bdc08b8e208067004c0058015163e2d1c1e18023086603ac047843d005e101459b89c10056112c222864b000a0d3c5918003162e2c6c748850b14c203f452a89fd140a07dc4eb8b4507fe1e44318826704ba09a459a8e1b140e00cc2468499040a02c44f9808901a6173c2e689bc8067386c5a380fd163e0f0c59381f11c6219fc3398655008a024458588c08057005400284bb0055006e58f8b470786008c21e8433002a03ac047800b002600143d687ab14ca39440178405166e1f0c00d84f109e613d45a18b350cca3adc1e5402f963e1eac3d4803b006e00d459f8835164e37fc41287c71685006e0098005002a06845a3834f00362c7c1e180230a761454231802b001600a47288a650c96023c58e8b1913821f0c50281f713ae2d141ff81830c621afc35d85df0f723114351401b9ca2002c0098a65163e2d1c1e180230866192c00a80eb011e001477d8e9109762b4c2028b37138227f450281f715e22d1446083ff157e28840c14015811e002c0098005163e2c6c58e8b171632231c5d88b23164a2cf45328e51002a006c37183ab1bc21b14593834d079200dc3ca8d251a2a01041bc8d5d166e12143e787cd165e09dc1ce808b1be61bdc0cd818b0cfe19cc244851501221934290852b0a52011c1d28165044a132c2288cbf181230045fc8bef17ca31c45e68bc5005e2c845508ba3016100be59e887510e62cac59a8993003205ea00dcb3d1ca2023c0058013163e2d1c1e18023086600b400d802f1676009459b803f18b1009659d8b3d14ca21cc0048024805f2d1c59e800b163e0f0c0118433005a004c5328005005e13c427984f516862cd43328adf0d061a7a017cb3d1ca22d1c0058b1f0786008c219802d0036192c00a801314ca023c43a8873005e2cdc01f895d0066009c4e786690fc6264c271403f967a2c7c4388653007600dc01a8df3144225ec2584033963e023c59e8e51168e002c1e18023086600b400d802f166e022c29d843d088e192c0768005069e00540098b2310ea000c4398c5912ba02e4593802704ee1f9c3f187e5166a264c0ca8be309c611a40f7862b08f2177c29e84c308c2115c2ec80c9096a1604642809f073222240f1402f963e03b4002834f0786002c0098b3d14ca27045748c190f86281476e81f70cea206c4eb8b45005e09dc3c84015967a3944005801314ca023c002887300123a4425d801507561b140078b270f2a34541bc8485073a1bdc0198b3b1d3a26ec50c89fd140a229c2be89de80672cf43628a6506f20e7468a87cd1aba003c43a8873163a2c643d6882116561f946a8876b025603445028a19142e26ec4648b91131d005600284bb001603d458f8efb167a39440098a65011e21cc0048b47004610cc01680151676316459b802593821f0c4fe8a051036226c0404015968e2cf400580f5004610cc01684490c9603f458f80ed000a12ec7488efb1ca2004c532808f00062c6c41087ab002a2cdc0458c5912ba02e45938e310916009c13b87e7004a2d144e98c730d2e22444518a050816270c0f7862b06ee14f41ec83550b0a1602012cb47001603d40118433005a192c0028e910026299404783ff0cd20092013cb3d10e2194c1bc8b390cf6255a012cb47163e3bec00580f5004610cc4ae8b271c6203b404580b9089203f4002850d0976023c00989ff140a270c4df8d3906ee0b1c1c788c0802b2d1c59e800b01ea008c219802d0c96001425d8e911ca2004c532808f13822ba460c87c3140a29540fb8a211036129c056400b800a2c7c5a583cd0016084401280eb03420054371801d00ba00145a58015003a00940d08b1f01d6002c10883cd10e6002477d80271676098c0fc882d0b5e168c14880b315f202943848108804f00945a58b1f079a001400a801d1df600cc59b8013022a0d2437181a101d6002c1088b2300062c5c58d877f0f022c9c01385af0b4616942df828f016602c477e81410a3a11c40ad8021002f005c5974027804a2d2c58f83cd000a005400e8efb00662cdc0058781164e1dfc00981150692299c37181a101d608441d083cf0b2a271c5a2856b02121a5c34980b3053a05242908d37051e3bf428e8b350faa1f6c0ad84ed027a28aa00ac005004a068458f80eb1696002c10883cd168e008c00a834f088210cc2dd84390a760a4469b8d4104d62cd459d8027079e166c2ca8b45166e15ac31087430a263bec0598f2d0d2e1dca013cb1f16960f340118441004a03ac00281a10016084400a8d41167634dc59a829104d616ec439808f09760fcc25084a30d8e19c459f8b27104a1e0436f8b37080e15543128598804b2c7c5a583cd0026001459e80150dc6007453586c500a2009c59d81f90b7e0094029818b00e201d403f8b2f007e387a013c051000a2d2c59e8015003a1b8c0058013163e1dfc0138b3700fe166c2df805280a32cf400a86c5002629ac0028b4b003a2c7c0058211079a3bec00781150e6a009c59d81f90b6207240288bf7166e1e7c0938f25114a2d12028cb1f16960f340028015003a2cec0fc85a50b46193c2b48efb0dc6002c1088277007e0144358806f021218a442884111d4d009e59e86c514d6007458f877f0f0a158c1798b37164e2cbc3e78555033e028200ac00b163e))) ((.seq (ReplayFast.packedGroup 6 0x1458f808f002a03ac0d080110756378459383c9006e006c10687950f261e2c59b8b3b080a0a746a0401b80562c7c047800b0022378401b83c9000a0eac593801314c600743718015034203ac41087ab00362cec13181e9006200a401d8b37080a0a7431b8d411b5a1b143e7881f0d6201245a28109114e19a420d88948093005458f808f001600446f08037079203ac0098005003a298c1d58b270056006c018802900762cdc202863716761b8c47688d480772cec43980091b7603846204031963e0054015801b167607a4131808f001600446f08037079200141d58b270026298c00e86e3034203ac0078115054a00c459b808b080a0a7431b83831a8236b470186c515f22b4c3e7822f074a207c5978af50ed225945168aef15b20dca018cb3b163e378401b8a6310e600246dd8c410afa226c5a289df1c3a10441dd402b963e023c00580111bc200dc002834d07562c9c3718015034203ac009887510e6003433b872b0e661b2c0488b2f00522cd44c9818b008e21843fd85148037023c008800b000a00740098a6307362d141d58b271cce2c7c6f0803707920d343718015034203ac3298873163a2c6400d802b005200c459b808b03f6101414e82d90a423c3469b8291051e14545978b3504d608c411a8233042a118c36f81f1054a19ec3358673059e1c9c20382b30dfe0fac483886302561ad451589bf0d1500c6008802b011e002c002801d0026298c1cd8b450dc6005401488ed00360eac5938e67163e378401b83c9069a0684075887510e22c5c58d89c11b76275c01886df03e2011437b867f0cd619cc28a86cf0da6024432685290a622cbc15286290c622b840238237044e0b3c13382690bc21f5403d82bb056625c42e9804c806300540058029000a023c0088de1069a0eac59386e303422c7c0758013166a099c31486410c7e19347908515010e19cc028402b8036023c008800b000a00740098a6307362d14018802b166d00c6047800b002237840098115054a00141d58b271cce2c7c01b83c9069a005407581fb080a0a7416c8d3700be0b3a015c08f0022002c002801d0026298c1cd8b4500560eac5938c41115e36ec4eb89c114aa003c3718015163e194c58e8adb0062012459a803b04ce19b433d89230c52341c700863f0f8d0126005800500220074047801314c60eac5938dbb13ae270452a8de1022a0a94285839b168a399c2458497163e00dc1e4834d0dc600540d08b2300062c5c58d86df1c361bdc15986cf0da60b3c597864305ba0eb402381670c5218c45708dc9074608642658269046e0d9201dc0130022002c531808f000a00741cd8b45001e00ac58e89c107562c9c62088af0ca62c7c56d80311b76275c52a8de1022a0a9400d8e67006e0f241a686e3002a06840758b3504ce18a4320863f0c860a4c16787d5056600ec33587c51c022674376891f145500ee59a8b27163e194c58e8d0709121d9c0bd875100b61a34352868480632c7458c814702d21044335866702561af45a1402b811e002c0088de10026045415280050a162c7c1e4834d07562c9c00a889707ce2c3422287f100920bea00dc08f0022002c002801d0026298c1cd8b4507562c9c7338b1f1bc200dc1e4834d0dc600540d080eb0d8a006c01488ed00562cdc04584050c6e0b641c185210a2a062c10a8b2f054a2d44167866903de27fc502838b115e270c1ba402b8022006c047800b000a00740098a6307362d143718015005223b43628de1069a0eac59381a10f8636ec40f876b0cd237fc3268673010e145200dc0110d8a023c0058005003a004c531839b168a0eac5938e67163e378401b83c9069a00540758af715f20454152801b166e07ec202829d05b20b3c1598e1b166a099c6d687cf045e207c59789650061006e0088013022a003c00a800515f22bdc3628b1f011e002c6f08037069a0eac5938a63003a1b8c0d080eb13822a9c3e18ca9103e1b3c0188769165e2674023801905a90046002801503422c7c075800b168e0f0c011844108660044016820d1a822cec3c58783164e2cdc01a895c8023006c58f8b470786008c2198441000a00540d080eb011e002c00987ab0f5200ac0088b3b03d235045328033007600dc77d8b3f1c1620d41bf8029115220945a08b4516860f9c27880ee80672c7c1e180eb080a385459b8b451382046200dcb1f168e0f0c011853b000a0d3c00a81a10016004c00686770b0e02442538b270e561ccc62d88d28023023c002801109e213cc27a8b430f8a2cd433281f100aa1a7a008c015001600cc0148013163e2d1c1e18023086603ac047843d005e101459b89c1003600ac29d8441000a0d3c0d08b2310ea000c58b8b1b001214542318011094e081459f80b113e602cc6a08291051e2504044808d04d6097413487d50e9e1d4402e84ab11521cf44f48a2b14622d144378a11013e209a02ec653166e1f6c58f8b2310e2000c58b8b1b164a28044548b45013e029c12a8775049a1bbc0af86da8023001400a81a1168e0d3c0198b1f0786008c29d851508d2002c014843301d6023c21e802f080a2cdc00d864b0882004c43a8873008a2cd44c982671a6e3c8402884e30c5218ac0f487c508f214f4261801080a32cd45938dff1be61224367818102ae2cba008cb35164e118c21e8b1f01d62c8c0018b171e62) ((.seq (ReplayFast.packedGroup 6 0x68407580110016004c5a3802707863bec5308023088210cc21c8d411b5a36840588af30f9e2cdc046803313821d344a38a811df900260008b3b0022002c0098005163e2cf400486e30082006c597819b00a6148400a8d25001a00dc01a8019007d0056008800b000a2c7c2c387310d9a0d345938ae71669003659e86c514ca2c7c58e8b1910421eac6928c2b06f22cdc3e686b10f6a31645a288a7116a1b8444a40098016004c59e8a6500022cec0088005163e2d1c1e1834f01da008c21984430a76002401c80b7004e0ebc5938b3500e2066c62c8b2f166e25ec33d820880132c7c1e18b3d16763bec39a8c59166e2ba451082651ac625145848024800300440058013000a2c7c00a80eb03420024371802100a6148429985310002003433b858701220d341e48037054a358c2028e6711662cdc01d872d157a2ad45448b2e800300140048011002a0684371802100a614ac0058b1f000200dc01a802f00332cfc4a88b26800300140048011002a0684371802100a6148458f80eb001600041e4806b167e081431a4001800a0024008801503421b8c01080530a621484297800b00522c7c07580130f5a1ea42028b371382006401d8e67167e07241a68b41042a211416482cb10ca2374425865b05522444025866700f600c436f80010da62d7414780b10faa00aa000cb190002194c58e8b1b162e007c5ef8b2f0026002c4e080050022068437180530a5219340148a631646000c4398b2516c605840b387d5046e28bc5dd8bc5179a31c45f08bed17ea2ffc0bb8043074a09ac134840706460162021c4cb141a174c429403190ea21cc59a899300ae1a7a00ccb1f0a4203ac2028b371382149c0148a63034221d44398b1d16321b143e183cb103e264c3f287dd025600645938205027e00c4058402b811a1d3a00cc5311cce2cfc0e4834d168237e4432804b003201ea010c009000a00540d08b1f01d6004400580131df60454010802b0e661cbc39489a5164e2cbc59a8861040a011c61e8d3680570014009800b002200540048021022a0d2400780f5163e3bec37181a101d61eac3d4802b166e07ec202829d05b214841478f0d0392147411a8b2f1cce22cc4a284ed02023b7c41d402b800a004c0058011002a00240108115069203d458f8efb14c61b8c0d080eb0ca62c744e0802b164e081401d851d1bae13b40c58b2f0fa228ac47188d90d1a010c202829d02920a3c0d5813e8087004c59787d1163e2c9c102800b138200140d080eb00222c8c0018b1716361d3c3ed813f053e0524148828f016227cc059825d01120364126809f04a900ee58f8b27040a004c00589c1000a068407580110a5e1484293828f080a02c409f87d5006302343ed874e8057004c00589c1000a002408a834901ea2c7c77d8a630dc600540d080eb0022194c58e89471cce072416c8531080a14740c58087009e2cbc32b8c411daa22bc3464021822a0d2407a8b1f1df62c7458c8af70d8a00f40038acb00d22cfc0e488cf11c60a9418a8d51145214da004c005002a06840088b1f168e0f0c1a78023088210cc21c853b004e3bec74880090a3a1ccc39a8020804f2c7c5a383c3004614ec2218005069e00442898ce318b62d0c28b8823167e2d0401b81c880132c7c5a383c3004614ec221843908661104002834f002a068407580110016004c77d8e910086101428e8e65166e13b44e080090042251c0138b1514a9008658f80eb080a2cdc5918003162e2c6c5938205016202cc09f8141051e02243ed847102b604340108112804f0014009800b002a2c7c5a383c3004610cc0758efb080a0684008853b069e3a4428e8443008639942768009166e270453089471c6221fc0138b35008a2a6454a8a97188207dc46040278016251c58f8b470786008c21980eb1df6101459b80110886010c0098a610882099c69b84c70416275c6dd4009966e27045308b1f10ea194c0048b1d15f22b4c3e18adb1462311478140158022002c0098005163e2cf453280150dc601043628b2f0336062c00d80530a6614c4013800d0b0e09641a683c9006e0a9402381c90ae622cc497893901da102c1964027800a00540088b3d00260104597819b0dc6006c02985290a5614d4326818b00162cac59a86c514ca2c7c5918003162e2c6c58e8b190f5a20846928c2b06f2357475f8b370f9e1f3413b87e502561a8c1d28a1501a22834464822509962e4447d88f50c522d142ba83b5190a14b400ec635167d006e0028b3d00260104597818b03361b14371801100162c7c77d80f500da1cd408a8d170a3a349402387cf0a5214c459b87f90c6a072200ac00b00262cf45328011000a2c7c5a383c3069e03b4011853b002a0ebc03080b7166a2b7c3f186750d062ce42744015963e2d1c1e180230a76110c222843301da00141a7800b00262cf4532801110ea21cc58e8b1910421eac77d8e910e6a03f40218015166e30b4045895d18b202e459389471c62009c3f887dd0fce1f8c3f289bb166a263c00d8b4513a61a5c448890f19ea368c68b401b800a06540088b1f168e0f0c011853b069e274413b843301da02e422184490c96002c0098a65165a0ffc3c8824b098619a429e838d01aa281445889c306ed005659e87351d22299458e8b1915d23b343e186bf1442099440d8d510fe2375c62240118016) (ReplayFast.packedGroup 5 0x2c7c00280130016004400080030dc6298c1ac800701d60684106800900a614bc2908527001a350459d878300d60622006cb1f01d608341ac831f168a229c0148873101a200c407878f0f0e1e540168b37167612f46f18a8f080a2cd420383c90ce2043a004cb1f0002001c1068005034203ac005800306b21b8c00880130f561ea407a800f022a0d24004800d053a0b642908f1f051e35040e4851d1676399c459894509da062c3c18eeb10762cbc0808ab11dbd0036002800b00220004001800700260454004834901ea2c7c10681a101d60d6437188210f560c7c0598b45035a03644538b3b1dd6350413180a5054a0b843208109112a0b242be8b070c51002607a8b1f01d60d643c7803d166e072416c8404800f0004005800306b2004c53180050dc6004458f8b1d16322cf43cc878f0f0e1e5459b810116762c9c0cf800700a6005429085270a6200b43da8de315162d1459a8b2f114e12543e48d4b10d22d0459f83c90391001e59e8795164e1e3c0808b3706b22c7c3d587a901ea003c08a8735000e052416c8a8b03922cbc61888b3128a19cc41d4007967a1cd400780f5163e1e3c59b808b0f2a2c9c3c38b3b0f320d645318b1d163200b43da80b1168a018c453849512de2cd2001c0010016001458f8b47078603b40118441086600b459e81a1041a009c6a08efb167610143c18b368003002c58f800d000200dc01a801c8003000459d8007163e00240f480eb000a068400680110dc6014c2978d41002a004c0058a630d8a098c6d687cf103e149c2908029163a2c640018e67116621a459384eb02822cd43f587df025624bc1e1834f03961072001cb1f00022cec003800903d203ac00281a1001a004437180530a5e350400a80130016298c36282631b5a1f3c40f86b1005219341d2821b0a6214845918003162e2c6c59f834d079217cc05982c90212027404b8bd10afa0f52003c005001a1b8c58f8001167600240f48263034203ac008800b00262c8c0018b1716363bec07a81150692001c148829d053e0b8429780b3080a02c40e4851d013a2cdc733818b09ae005c77e4007800a003400981150692002c07a8b1f1df61b8c0008b3b001207a413180eb00222c8c0018b1716362bdc57c803d000e2b2c59f81c9054a0b8432182d9062a36b41d289f3016610140588a290f9e086c04e80890639003658f8001167600240f48263000a))))))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
theorem cert :
    (ReplayFast.runProg 6 (ReplayFast.evenMask 16) (ReplayFast.fromStore2 store, ReplayFast.get4 (ReplayFast.fromStore2 store) 0) prog).2 = 0 := by decide +kernel
end C6R7LiteralCase0

/- Direct consequences of the no-triangle fork hypotheses at five and
   six crossings. The final theorems specialize their fourth-port tests.
   No private replay modules or assumed exclusions. -/

namespace Wedge
def adjacent (p x: Nat): Bool:= [1,2,4,8,16,32].contains (p ^^^ x)
def odd6 (x: Nat): Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)

abbrev Word (n : Nat) := Fin n → Bool
def FlipAt {n : Nat} (x y : Word n) (i : Fin n) : Prop :=
  x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
def wordAdj {n : Nat} (x y : Word n) : Prop := ∃ i, FlipAt x y i
def singleFlip (n x y : Nat) := (List.range n).any (fun i => x ^^^ (1 <<< i) == y)

def pack {n : Nat} (w : Word n) : Nat := (BitVec.ofBoolListLE (List.ofFn w)).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt {n : Nat} (w : Word n) : pack w < 2^n := by
  simpa only [pack,List.length_ofFn] using (BitVec.ofBoolListLE (List.ofFn w)).isLt

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_bit {n : Nat} (w : Word n) (i : Fin n) : (pack w).testBit i.val = w i := by
  change (BitVec.ofBoolListLE (List.ofFn w)).getLsbD i.val = w i
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getD_getElem?]
  rw [dif_pos (by simp [i.isLt]),List.getElem_ofFn]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective {n : Nat} : Function.Injective (@pack n) := by
  intro a b he
  funext i
  rw [←pack_bit a i,←pack_bit b i,he]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip_pack {n : Nat} {a b : Word n} {i : Fin n} :
    FlipAt a b i ↔ pack a ^^^ 2^i.val = pack b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases hk : k < n
    · let j : Fin n := ⟨k,hk⟩
      change ((pack a).testBit j.val ^^ decide (i.val=j.val)) = (pack b).testBit j.val
      rw [pack_bit a j,pack_bit b j]
      by_cases eq : i.val=j.val
      · have eql : i=j := Fin.ext eq
        subst j
        have ne := h.1
        cases ha : a i <;> cases hb : b i <;> simp_all
      · have ne : j≠i := fun e => eq (congrArg Fin.val e).symm
        simp [eq,h.2 j ne]
    · have le : 2^n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      have ha := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt a) le)
      have hb := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt b) le)
      have ne : i.val ≠ k := by have h := i.isLt; omega
      simp [ha,hb,ne]
  · intro he
    constructor
    · have e := congrArg (fun v : Nat => v.testBit i.val) he
      simp only [Nat.testBit_xor,Nat.testBit_two_pow,decide_true,pack_bit] at e
      intro same
      rw [same] at e
      cases b i <;> simp_all
    · intro j neq
      have ne : i.val≠j.val := fun h => neq (Fin.ext h.symm)
      have e := congrArg (fun v : Nat => v.testBit j.val) he
      simpa only [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false ne,Bool.xor_false,pack_bit] using e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem packAdj {n : Nat} (a b : Word n) :
    singleFlip n (pack a) (pack b) = true ↔ wordAdj a b := by
  rw [singleFlip,List.any_eq_true]
  constructor
  · rintro ⟨j,mem,e⟩
    have h := List.mem_range.mp mem
    refine ⟨⟨j,h⟩,flip_pack.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using beq_iff_eq.mp e
  · rintro ⟨i,h⟩
    refine ⟨i.val,List.mem_range.mpr i.isLt,beq_iff_eq.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using flip_pack.mp h



abbrev Path := Fin 52 → Bool × Word 6
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧
  ∀ i j, (((p i).1 = (p j).1 ∧ wordAdj (p i).2 (p j).2) ∨
    ((p i).1 ≠ (p j).1 ∧ (p i).2 = (p j).2)) ↔ i.val+1=j.val ∨ j.val+1=i.val

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Word 6) : adjacent (pack x) (pack y) ↔ wordAdj x y := by
  rw [← packAdj, adjacent, List.contains_iff_mem, singleFlip, List.any_eq_true]
  have h : [1,2,4,8,16,32] = (List.range 6).map (fun i => 1 <<< i : Nat → Nat) := by decide
  rw [h,List.mem_map]
  apply exists_congr
  intro i
  rw [beq_iff_eq]
  constructor
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [← e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩


def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1


def changes : Bool → List Bool → Nat
  | _, [] => 0
  | s, t :: xs => (if s = t then 0 else 1) + changes t xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

def bit (x : Nat) := if odd6 x then 1 else 0
def tailSides (p : Path) (i : Fin 52) (n : Nat) (h : i.val+n=51) :=
  List.ofFn fun j : Fin n => (p ⟨i.val+j.val+1,by omega⟩).1
def Starts (p : Path) (x : Nat) (u : Nat) :=
  ∃ i j : Fin 52, u ≤ i.val ∧ i.val+1=j.val ∧ col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem close {p : Path} (g : Good p) {i j : Fin 52} (eq : col p i = col p j) :
    i = j ∨ i.val+1=j.val ∨ j.val+1=i.val := by
  by_cases h : (p i).1 = (p j).1
  · exact .inl (g.1 (Prod.ext h (pack_injective eq)))
  exact .inr ((g.2 i j).mp (.inr ⟨h,pack_injective eq⟩))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projectAux (p : Path) (g : Good p) (n : Nat) (i : Fin 52) (h : i.val+n=51) :
    ∃ w d : List Nat, w.Nodup ∧ d.Nodup ∧
      (∀ x, x ∈ w ↔ ∃ j : Fin 52, i.val ≤ j.val ∧ col p j = x) ∧
      (∀ x, x ∈ d ↔ Starts p x i.val) ∧
      d.length = changes (p i).1 (tailSides p i n h) ∧
      w.length + d.length = n+1 ∧
      2*w.countP odd6 + 1 = w.length + bit (col p i) + bit (col p 51) := by
  induction n generalizing i with
  | zero =>
    have e : i=51 := Fin.ext (by omega)
    subst i
    refine ⟨[col p 51],[],by simp,by simp,?_,?_,by simp [tailSides,changes],rfl,?_⟩
    · intro x
      simp only [List.mem_singleton]
      exact ⟨fun eq => ⟨51,Nat.le_refl _,eq.symm⟩,fun ⟨j,hj,c⟩ => c.symm.trans (congrArg (col p) (Fin.ext (by omega)))⟩
    · intro x
      simp only [List.not_mem_nil,false_iff]
      rintro ⟨a,b,ha,hb,_⟩
      omega
    · simp [bit]; split <;> omega
  | succ n ih =>
    let j : Fin 52 := ⟨i.val+1,by omega⟩
    have ij : i.val+1=j.val := rfl
    have hj : j.val+n=51 := by omega
    obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := ih j hj
    have ts : tailSides p i (n+1) h = (p j).1 :: tailSides p j n hj := by
      unfold tailSides
      rw [List.ofFn_succ]
      congr 1
      apply congrArg List.ofFn
      funext a
      exact congrArg (fun l => (p l).1) (Fin.ext (by simp; omega))
    rw [ts, changes]
    have sm (x) : Starts p x i.val ↔
        (col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1) ∨ Starts p x j.val := by
      constructor
      · rintro ⟨a,b,ha,hb,r⟩
        by_cases e : i=a
        · have f : j=b := Fin.ext (by omega)
          exact .inl (e.symm ▸ f.symm ▸ r)
        exact .inr ⟨a,b,by omega,hb,r⟩
      · rintro (r|⟨a,b,ha,hb,r⟩)
        · exact ⟨i,j,Nat.le_refl _,ij,r⟩
        exact ⟨a,b,by omega,hb,r⟩
    have wm (x) : (∃ a : Fin 52, i.val ≤ a.val ∧ col p a=x) ↔ x=col p i ∨ x ∈ w := by
      rw [mw]
      constructor
      · rintro ⟨a,ha,rfl⟩
        by_cases e : a=i
        · exact .inl (congrArg _ e)
        exact .inr ⟨a,by omega,rfl⟩
      · rintro (rfl|⟨a,ha,rfl⟩)
        · exact ⟨i,Nat.le_refl _,rfl⟩
        exact ⟨a,by omega,rfl⟩
    rcases (g.2 i j).mpr (.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have f := flip (col p i) (col p j) (pack_lt (p i).2) ((adj_pack _ _).mpr a)
      have ne : col p i ≠ col p j := by intro e; rw [e] at f; simp at f
      refine ⟨col p i :: w,d,List.nodup_cons.mpr ⟨?_,nw⟩,nd,fun x => List.mem_cons.trans (wm x).symm,?_,by simp [s,sz],by simp; omega,?_⟩
      · rw [mw]
        rintro ⟨b,hb,e⟩
        have := close g e
        exact ne (e.symm.trans (congrArg _ (Fin.ext (by omega))))
      · intro x
        simp [sm,s,md]
      · simp only [List.countP_cons,List.length_cons,bit] at bal ⊢
        cases u : odd6 (col p i) <;> cases v : odd6 (col p j) <;> simp [u,v] at f bal ⊢ <;> omega
    · have eq : col p i = col p j := congrArg pack a
      refine ⟨w,col p i :: d,nw,List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_,by simp [s,sz,Nat.add_comm],by simp; omega,by rwa [eq]⟩
      · rw [md]
        rintro ⟨a,b,ha,hb,_,e,_⟩
        have := close g e
        omega
      · intro x
        rw [wm]
        exact ⟨Or.inr,fun z => z.elim (fun ex => (mw x).mpr ⟨j,Nat.le_refl _,eq.symm.trans ex.symm⟩) id⟩
      · intro x
        simp [sm,eq,s,md,eq_comm]

structure Sheet (p : Path) (k : Nat) (w d : List Nat) : Prop where
  good : Good p
  nd : w.Nodup
  distinct : d.Nodup
  seen : ∀ x, x ∈ w ↔ ∃ j, col p j = x
  ports : ∀ x, x ∈ d ↔ Double p x
  size : d.length = k
  area : w.length + k = 52
  balance : 2*w.countP odd6 + 1 = w.length + bit (col p 0) + bit (col p 51)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projection (p : Path) (ord : Good p) :
    ∃ w d, Sheet p (changes (p 0).1 (tailSides p 0 51 rfl)) w d := by
  obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := projectAux p ord 51 0 rfl
  refine ⟨w,d,ord,nw,nd,?_,?_,sz,by omega,bal⟩
  · simp [mw]
  · simp [md,Starts,Double]

variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.bound (h : Sheet p k w d) : ∀ x ∈ w, x < 64 := by
  intro x hx
  obtain ⟨i,rfl⟩ := (h.seen x).mp hx
  exact pack_lt _
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.degree (h : Sheet p k w d) (x : Nat) (hx : x ∈ d) :
    w.countP (adjacent x) ≤ 2 := by
  have dbl := (h.ports x).mp hx
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : w.filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.seen y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.good.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]


def cube := List.range 64
def emptyCols (w : List Nat) := cube.filter fun x => !w.contains x
def shade (b : Bool) (x : Nat) := odd6 x == b
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.split (h : Sheet p k w d) (f : Nat → Bool) :
    w.countP f + (emptyCols w).countP f = cube.countP f := by
  have a := partition cube w f
  have eq : (cube.filter w.contains).countP f = w.countP f := by
    apply Nat.le_antisymm (subsetCount cube w f List.nodup_range)
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset (h.nd.sublist List.filter_sublist)
    intro x hx
    simp only [cube,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
    exact ⟨⟨h.bound x hx.1,hx.1⟩,hx.2⟩
  rwa [eq] at a

def cap (k : Nat) := (13+k)/2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.capacity (h : Sheet p k w d) :
    (emptyCols w).length = 12+k ∧
    ∀ b, (12+k)/2 ≤ (emptyCols w).countP (shade b) ∧
         (emptyCols w).countP (shade b) ≤ cap k := by
  have ar := h.area
  have a := h.split (fun _ => true)
  have t (l : List Nat) : l.countP (fun _ => true) = l.length := by
    induction l <;> simp_all only [List.countP_cons, List.length_cons, ↓reduceIte, List.countP_nil,List.length_nil]
  rw [t,t,t,show cube.length = 64 by rfl] at a
  have b := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at b
  have c := h.balance
  have e (x) : bit x ≤ 1 := by unfold bit; split <;> decide
  have e0 := e (col p 0)
  have e1 := e (col p 51)
  have comp (l : List Nat) : l.countP (shade false) + l.countP odd6 = l.length := by
    induction l with
    | nil => rfl
    | cons x l ih => cases hx : odd6 x <;> simp [shade,hx] at * <;> omega
  refine ⟨by omega,?_⟩
  intro z
  have := comp (emptyCols w)
  unfold cap
  cases z
  · omega
  · rw [show shade true = odd6 by funext x; simp [shade]]
    omega

def near (s : List Nat) (x : Nat) := s.any fun y => adjacent y x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.union (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) :
    w.countP (near s) ≤ 2*s.length := by
  induction s with
  | nil => simp [near]
  | cons y s ih =>
    have add (l : List Nat) : l.countP (near (y::s)) ≤ l.countP (adjacent y) + l.countP (near s) := by
      induction l with
      | nil => simp
      | cons x l il =>
        simp only [List.countP_cons,show near (y::s) x = (adjacent y x || near s x) by simp [near]]
        cases adjacent y x <;> cases near s x <;> simp <;> omega
    have := add w
    have u := ih (fun x hx => sub (by simp [hx]))
    have v := h.degree y (sub (by simp))
    rw [List.length_cons]
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d)
    (b : Bool) (mono : ∀ y ∈ s, odd6 y = b) :
    cube.countP (near s) ≤ 2*s.length + cap k := by
  have a := h.split (near s)
  have c := (h.capacity.2 (!b)).2
  have u := h.union s sub
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP (shade (!b)) := by
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset
      ((List.nodup_range.sublist (show List.Sublist (emptyCols w) cube from List.filter_sublist)).sublist List.filter_sublist)
    intro x hx
    obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,ad⟩ := List.any_eq_true.mp ex
    obtain ⟨i,j,_,e,_⟩ := (h.ports y).mp (sub hy)
    have lt : y<64 := e ▸ (show col p i < 64 from pack_lt _)
    have f := flip y x lt ad
    rw [mono y hy] at f
    exact List.mem_filter.mpr ⟨hx,by cases b <;> cases z : odd6 x <;> simp [shade,z] at *⟩
  omega

end Wedge

namespace Wedge

set_option maxHeartbeats 1000000 in
theorem six (a : Nat) (ha : a < 64) : cube.countP (adjacent a) = 6 := by
  have uniform : ∀ x : Fin 64, cube.countP (adjacent x.val) = 6 := by decide
  exact uniform ⟨a,ha⟩

-- Translate by a. Only the nonzero displacement of the two centers matters.
theorem two (a b : Nat) (ha : a < 64) (hb : b < 64) (ab : a ≠ b) :
    cube.countP (fun x => adjacent a x && adjacent b x) ≤ 2 := by
  let axes : List Nat := [1,2,4,8,16,32]
  have small : ∀ d : Fin 64, d.val ≠ 0 → (axes.filter (adjacent d.val)).length ≤ 2 := by
    decide
  have nz : b ^^^ a ≠ 0 := by
    intro h
    apply ab
    have t := congrArg (fun z => b ^^^ z) h
    simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] using t
  have lt : b ^^^ a < 64 := Nat.xor_lt_two_pow (n := 6) hb ha
  rw [List.countP_eq_length_filter]
  let candidates := (axes.filter (adjacent (b ^^^ a))).map (fun i => a ^^^ i)
  have bound : candidates.length ≤ 2 := by
    unfold candidates
    rw [List.length_map]
    exact small ⟨_,lt⟩ nz
  refine Nat.le_trans ((List.nodup_range.sublist List.filter_sublist).length_le_of_subset ?_) bound
  intro x h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2
  refine List.mem_map.mpr ⟨a ^^^ x,List.mem_filter.mpr ⟨List.contains_iff_mem.mp h₁,?_⟩,?_⟩
  · rw [adjacent,Nat.xor_assoc,← Nat.xor_assoc a,Nat.xor_self,Nat.zero_xor]
    exact h₂
  · rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem triple (d : List Nat) (nd : d.Nodup) (sz : 5 ≤ d.length) (c : Nat → Bool) :
    ∃ a b z, a ∈ d ∧ b ∈ d ∧ z ∈ d ∧ a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ c a = c b ∧ c a = c z := by
  have split (xs : List Nat) :
      (xs.filter c).length + (xs.filter (fun x => !c x)).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases h : c x <;> simp [h] <;> omega
  have large : ∃ t : Bool, 3 ≤ (d.filter (fun x => c x == t)).length := by
    by_cases h : 3 ≤ (d.filter c).length
    · exact ⟨true, by simpa using h⟩
    · have h' : 3 ≤ (d.filter (fun x => !c x)).length := by
        have := split d
        omega
      exact ⟨false, by simpa using h'⟩
  obtain ⟨t,ht⟩ := large
  have hn : (d.filter (fun x => c x == t)).Nodup := nd.filter (fun x => c x == t)
  have hm (a : Nat) (h : a ∈ d.filter (fun x => c x == t)) : a ∈ d ∧ c a = t :=
    ⟨(List.mem_filter.mp h).1, eq_of_beq (List.mem_filter.mp h).2⟩
  generalize d.filter (fun x => c x == t) = xs at ht hn hm
  revert ht hn hm
  match xs with
  | a :: b :: z :: _ =>
    intro _ hn hm
    have ha := hm a (by simp)
    have hb := hm b (by simp)
    have hz := hm z (by simp)
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    exact ⟨a, b, z, ha.1, hb.1, hz.1, hn.1.1, hn.1.2.1, hn.2.1.1,
      ha.2.trans hb.2.symm, ha.2.trans hz.2.symm⟩
  | [] | [_] | [_, _] => simp


def overlap (a b : Nat) := cube.countP (fun x => adjacent a x && adjacent b x)

-- The first two terms of inclusion-exclusion suffice, even if a column
-- neighbors all three ports.
theorem coverBound (a b c : Nat) :
    cube.countP (adjacent a) + cube.countP (adjacent b) + cube.countP (adjacent c) ≤
    cube.countP (near [a,b,c]) + overlap a b + overlap a c + overlap b c := by
  unfold overlap
  generalize cube = l
  induction l with
  | nil => simp
  | cons x xs ih =>
    have eq : near [a,b,c] x = (adjacent a x || adjacent b x || adjacent c x) := by
      simp [near,Bool.or_assoc]
    simp only [List.countP_cons,eq]
    cases adjacent a x <;> cases adjacent b x <;> cases adjacent c x <;> simp <;> omega

theorem recover (x : Nat) (hx : x < 64) : ∃ u : Word 6, pack u = x := by
  have all : ∀ y : Fin 64, pack (fun i : Fin 6 => y.val.testBit i.val) = y.val := by decide
  exact ⟨_,all ⟨x,hx⟩⟩

def Port (p : Path) (u : Word 6) : Prop :=
  ∃ i j, (p i).1 ≠ (p j).1 ∧ (p i).2 = u ∧ (p j).2 = u
def Near (u v : Word 6) : Prop := u ≠ v ∧ ∃ x, wordAdj u x ∧ wordAdj v x
def Fork (p : Path) : Prop :=
  ∃ u v w, Port p u ∧ Port p v ∧ Port p w ∧ Near u v ∧ Near u w ∧ v ≠ w

theorem liftNear (u v : Word 6) (a b : Nat) (hu : pack u = a) (hv : pack v = b)
    (ab : a ≠ b) (pos : 0 < overlap a b) : Near u v := by
  refine ⟨fun e => ab (hu.symm.trans ((congrArg pack e).trans hv)), ?_⟩
  rw [overlap,List.countP_eq_length_filter] at pos
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  obtain ⟨mem,ex⟩ := List.mem_filter.mp hx
  obtain ⟨z,ez⟩ := recover x (List.mem_range.mp mem)
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ex
  exact ⟨z,(adj_pack _ _).mp (by rw [hu,ez]; exact ha),
           (adj_pack _ _).mp (by rw [hv,ez]; exact hb)⟩

variable {p : Path} {k : Nat} {w d : List Nat}
theorem Sheet.port (h : Sheet p k w d) (a : Nat) (ha : a ∈ d) :
    ∃ u, Port p u ∧ pack u = a := by
  obtain ⟨i,j,_,u,v,neq⟩ := (h.ports a).mp ha
  exact ⟨(p i).2,⟨i,j,neq,rfl,pack_injective (v.trans u.symm)⟩,u⟩

theorem Near.symm {u v} (h : Near u v) : Near v u := by
  obtain ⟨ne,x,hx,hy⟩ := h
  exact ⟨ne.symm,x,hy,hx⟩


end Wedge
namespace Wedge

def jumps : List Bool → Nat
  | [] => 0
  | x :: xs => changes x xs

theorem skipRun (b : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate n b ++ xs) = changes b xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,changes,ih]

theorem stepRun (b t : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate (n+1) t ++ xs) =
    (if b = t then 0 else 1) + changes t xs := by
  rw [List.replicate_succ,List.cons_append,changes,skipRun]

theorem lastRun (b t : Bool) (n : Nat) :
    changes b (List.replicate (n+1) t) = (if b = t then 0 else 1) := by
  simpa only [List.append_nil,changes,Nat.add_zero] using stepRun b t n []

theorem jumpsRun (b : Bool) (n : Nat) (xs : List Bool) :
    jumps (List.replicate (n+1) b ++ xs) = changes b xs := by
  rw [List.replicate_succ,List.cons_append,jumps,skipRun]


end Wedge
namespace Wedge

def Carries (s : Fin 52 → Bool) (q : Fin 52 → Word 6) (n : Nat) :=
  ∃ i j, s i ≠ s j ∧ q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)

theorem Carries.port {s : Fin 52 → Bool} {q : Fin 52 → Word 6} {k n : Nat}
    {w d : List Nat} (h : Carries s q n) (lt : n < 64)
    (sh : Sheet (fun i => (s i,q i)) k w d) : n ∈ d := by
  obtain ⟨i,j,ne,u,v⟩ := h
  have tab : ∀ x : Fin 64, pack (fun h : Fin 6 => x.val.testBit h.val) = x.val := by decide
  have eq := tab ⟨n,lt⟩
  have a : pack (q i) = n := (congrArg pack u).trans eq
  have b : pack (q j) = n := (congrArg pack v).trans eq
  apply (sh.ports n).mpr
  rcases (sh.good.2 i j).mp (Or.inr ⟨ne,u.trans v.symm⟩) with e|e
  · exact ⟨i,j,e,a,b,ne⟩
  · exact ⟨j,i,e,b,a,Ne.symm ne⟩

set_option maxHeartbeats 3000000 in
theorem narrowed (s : Fin 52 → Bool) (q : Fin 52 → Word 6)
    (inj : ∀ i j, s i = s j → q i = q j → i = j)
    (adj : ∀ i j, ((s i = s j ∧ wordAdj (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (count : jumps (List.ofFn s) ≤ 6)
    (p0 : Carries s q 0) (p12 : Carries s q 12) (p48 : Carries s q 48)
    (n : Nat) (hn : n ∈ [3,15,23,29,63]) (pn : Carries s q n) : False := by
  let p : Path := fun i => (s i, q i)
  have g : Good p := ⟨fun i j e => inj i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj⟩
  obtain ⟨w,d,h⟩ := projection p g
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [eq] at count
  have facts : n < 64 ∧ odd6 n = false ∧ 18 ≤ cube.countP (near [0,12,48,n]) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl <;> decide
  have sub : [0,12,48,n] ⊆ d := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact p0.port (by decide) h
    · exact p12.port (by decide) h
    · exact p48.port (by decide) h
    · exact pn.port facts.1 h
  have u := h.cut [0,12,48,n] sub false (by
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · exact facts.2.1)
  simp only [List.length_cons,List.length_nil,cap] at u
  omega

def Triangle (p : Path) : Prop :=
  ∃ u v z, Port p u ∧ Port p v ∧ Port p z ∧ Near u v ∧ Near u z ∧ Near v z

def square : List Nat := [0,12,48,60]

def outer : List Nat := [7,11,19,31,35,47,55,59,21,22,25,26,37,38,41,42]

theorem separate (s : Fin 52 → Bool) (q : Fin 52 → (Fin 6 → Bool))
    (rel : ∀ i j, ((s i=s j ∧ (∃ a, (q i) a ≠ (q j) a ∧ ∀ b, b ≠ a → (q i) b = (q j) b)) ∨ (s i ≠ s j ∧ q i=q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (x y : (Fin 6 → Bool))
    (px : ∃ i j, s i ≠ s j ∧ q i=x ∧ q j=x)
    (py : ∃ i j, s i ≠ s j ∧ q i=y ∧ q j=y) : ¬ (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j) := by
  intro e
  have both (z : (Fin 6 → Bool)) (h : ∃ i j, s i ≠ s j ∧ q i=z ∧ q j=z) (b : Bool) :
      ∃ i, s i=b ∧ q i=z := by
    obtain ⟨i,j,ne,a,c⟩ := h
    by_cases eq : s i=b
    · exact ⟨i,eq,a⟩
    exact ⟨j,by cases g : s i <;> cases f : s j <;> cases b <;> simp_all,c⟩
  obtain ⟨i,si,ix⟩ := both x px false
  obtain ⟨j,sj,jx⟩ := both x px true
  obtain ⟨l,sl,ly⟩ := both y py false
  obtain ⟨m,sm,my⟩ := both y py true
  have ij := (rel i j).mp (.inr ⟨by simp [si,sj],ix.trans jx.symm⟩)
  have lm := (rel l m).mp (.inr ⟨by simp [sl,sm],ly.trans my.symm⟩)
  have il := (rel i l).mp (.inl ⟨si.trans sl.symm,by rwa [ix,ly]⟩)
  have jm := (rel j m).mp (.inl ⟨sj.trans sm.symm,by rwa [jx,my]⟩)
  have im : i ≠ m := by rintro rfl; simp [si] at sm
  have jl : j ≠ l := by rintro rfl; simp [sj] at sl
  omega

variable {p : Path} {k : Nat} {w d : List Nat}
theorem Sheet.noThird (h : Sheet p k w d) (nt : ¬Triangle p)
    {a b x : Nat} (ha : a ∈ d) (hb : b ∈ d) (hx : x ∈ d)
    (ab : a ≠ b) (ax : x ≠ a) (bx : x ≠ b)
    (pos : 0 < overlap a b) : overlap a x = 0 ∨ overlap b x = 0 := by
  obtain ⟨u,pu,hu⟩ := h.port a ha
  obtain ⟨v,pv,hv⟩ := h.port b hb
  obtain ⟨z,pz,hz⟩ := h.port x hx
  apply Classical.byContradiction; intro no
  exact nt ⟨u,v,z,pu,pv,pz,liftNear _ _ _ _ hu hv ab pos,
    liftNear _ _ _ _ hu hz ax.symm (by omega),liftNear _ _ _ _ hv hz bx.symm (by omega)⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem squareData : ∀ t : Fin 64, t.val ∉ square → near square t.val = false →
    (overlap 0 t.val = 0 ∨ overlap 12 t.val = 0) →
    (overlap 0 t.val = 0 ∨ overlap 48 t.val = 0) →
    (overlap 60 t.val = 0 ∨ overlap 12 t.val = 0) →
    (overlap 60 t.val = 0 ∨ overlap 48 t.val = 0) →
    t.val ∈ outer ∨ (odd6 t.val = false ∧ 20 ≤ cube.countP (near [0,12,48,60,t.val])) := by decide

set_option maxHeartbeats 2000000 in
theorem Sheet.squareOuter (h : Sheet p k w d) (hi : k ≤ 6) (nt : ¬Triangle p)
    (sub : square ⊆ d) (x : Nat) (hx : x ∈ d) (nx : x ∉ square) : x ∈ outer := by
  obtain ⟨z,pz,hz⟩ := h.port x hx
  have lt : x < 64 := hz ▸ (show pack z < 64 from pack_lt _)
  have notAdj : near square x = false := by
    apply Classical.byContradiction; intro bad
    obtain ⟨a,ha,adj⟩ := List.any_eq_true.mp (show near square x = true from by cases t : near square x <;> simp [t] at bad ⊢)
    obtain ⟨u,pu,hu⟩ := h.port a (sub ha)
    exact separate (fun i => (p i).1) (fun i => (p i).2) h.good.2 u z pu pz
      ((adj_pack _ _).mp (by rw [hu,hz]; exact adj))
  have noThird (a b : Nat) (as : a ∈ square) (bs : b ∈ square)
      (ne : a ≠ b) (pos : 0 < overlap a b) :=
    h.noThird nt (sub as) (sub bs) hx ne (fun e => nx (e.symm ▸ as))
      (fun e => nx (e.symm ▸ bs)) pos
  rcases squareData ⟨x,lt⟩ nx notAdj
    (noThird 0 12 (by decide) (by decide) (by decide) (by decide))
    (noThird 0 48 (by decide) (by decide) (by decide) (by decide))
    (noThird 60 12 (by decide) (by decide) (by decide) (by decide))
    (noThird 60 48 (by decide) (by decide) (by decide) (by decide)) with fine|⟨mono,large⟩
  · exact fine
  have subs : [0,12,48,60,x] ⊆ d := by
    intro y hy
    by_cases e : y = x
    · exact e.symm ▸ hx
    · exact sub (by simpa [square,e] using hy)
  have u := h.cut [0,12,48,60,x] subs false (by
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · decide
    · exact mono)
  change 20 ≤ cube.countP (near [0,12,48,60,x]) at large
  simp only [List.length_cons,List.length_nil,cap] at u
  omega

def fringe (x : Nat) : Bool := [1,2,13,14,49,50,61,62].contains x
def common (x : Nat) : Bool := [4,8,16,32,28,44,52,56].contains x
def farOdd (x : Nat) : Bool := outer.contains x
def wt (f : Nat → Bool) (x : Nat) := if f x then 1 else 0

set_option maxHeartbeats 5000000 in
theorem squareCounts (l : List Nat) (bd : ∀ x ∈ l, x < 64) :
    l.countP fringe + l.countP common + l.countP farOdd = l.countP odd6 ∧
    l.countP fringe + 2*l.countP common =
      l.countP (adjacent 0) + l.countP (adjacent 12) +
      l.countP (adjacent 48) + l.countP (adjacent 60) := by
  have tab : ∀ x : Fin 64,
      wt fringe x.val + wt common x.val + wt farOdd x.val = wt odd6 x.val ∧
      wt fringe x.val + 2*wt common x.val =
        wt (adjacent 0) x.val + wt (adjacent 12) x.val +
        wt (adjacent 48) x.val + wt (adjacent 60) x.val := by decide
  induction l with
  | nil => decide
  | cons x xs ih =>
    have a := ih (by intro y hy; exact bd y (by simp [hy]))
    -- Identify the bounded entry with the head of this list.
    have t := tab ⟨x,bd x (by simp)⟩
    dsimp only at t
    have row (f : Nat → Bool) : (x :: xs).countP f = xs.countP f + wt f x := by
      cases h : f x <;> simp [wt,h]
    simp only [row]
    omega

set_option maxHeartbeats 2000000 in
theorem Sheet.saturation (h : Sheet p k w d) (hi : k ≤ 6) (sub : square ⊆ d) :
    6 ≤ w.countP fringe ∧ w.countP common ≤ 1 ∧ 15 ≤ w.countP farOdd ∧
    (24 ≤ w.countP odd6 → w.countP fringe = 8 ∧ w.countP common = 0 ∧ w.countP farOdd = 16) := by
  have o := h.split odd6
  have c := (h.capacity.2 true).2
  rw [show shade true = odd6 by funext x; simp [shade]] at c
  rw [show cube.countP odd6 = 32 by decide] at o
  unfold cap at c
  have outerSize := h.split farOdd
  rw [show cube.countP farOdd = 16 by decide] at outerSize
  have sums := squareCounts w h.bound
  have a := h.degree 0 (sub (by decide))
  have b := h.degree 12 (sub (by decide))
  have c12 := h.degree 48 (sub (by decide))
  have d12 := h.degree 60 (sub (by decide))
  omega

theorem flipInj (a b c : Bool) : (a != b) = (a != c) ↔ b = c := by
  cases a <;> cases b <;> cases c <;> decide

theorem isometry (u : (Fin 6 → Bool)) (r t : Fin 6 → Fin 6)
    (back : ∀ i, t (r i) = i) (forth : ∀ i, r (t i) = i) :
    let edge := fun x y : (Fin 6 → Bool) => (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j)
    let f := fun x : (Fin 6 → Bool) => fun j => u (r j) != x (r j)
    (∀ x y, f x = f y ↔ x=y) ∧ (∀ x y, edge (f x) (f y) ↔ edge x y) := by
  intro edge f
  have bit (x y : (Fin 6 → Bool)) (i : Fin 6) : f x i = f y i ↔ x (r i) = y (r i) := flipInj _ _ _
  constructor
  · intro x y
    refine ⟨fun e => ?_,congrArg f⟩
    funext j
    simpa only [forth] using (bit x y (t j)).mp (congrFun e _)
  intro x y
  constructor
  · rintro ⟨i,d,e⟩
    refine ⟨r i,fun same => d ((bit x y i).mpr same),fun j ji => ?_⟩
    have ne : t j ≠ i := fun eq => ji ((forth j).symm.trans (congrArg r eq))
    simpa only [forth] using (bit x y _).mp (e (t j) ne)
  · rintro ⟨i,d,e⟩
    refine ⟨t i,?_, fun j ji => (bit x y _).mpr (e _ ?_)⟩
    · intro same
      apply d
      simpa only [forth] using (bit x y _).mp same
    exact fun eq => ji ((back j).symm.trans (congrArg t eq))

theorem transport (s : Fin 52 → Bool) (q : Fin 52 → (Fin 6 → Bool))
    (inj : ∀ i j, s i=s j → q i=q j → i=j)
    (rel : ∀ i j, ((s i=s j ∧ (∃ a, (q i) a ≠ (q j) a ∧ ∀ b, b ≠ a → (q i) b = (q j) b)) ∨ (s i ≠ s j ∧ q i=q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (u : (Fin 6 → Bool)) (r t : Fin 6 → Fin 6)
    (back : ∀ i, t (r i) = i) (forth : ∀ i, r (t i)=i) :
    let edge := fun x y : (Fin 6 → Bool) => (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j)
    let f := fun x : (Fin 6 → Bool) => fun j => u (r j) != x (r j)
    let p := fun i => f (q i)
    let port := fun (z : Fin 52 → (Fin 6 → Bool)) (x : (Fin 6 → Bool)) => ∃ i j, s i ≠ s j ∧ z i=x ∧ z j=x
    let near := fun x y : (Fin 6 → Bool) => x ≠ y ∧ ∃ z, edge x z ∧ edge y z
    let triangle := fun z => ∃ x y w, port z x ∧ port z y ∧ port z w ∧
      near x y ∧ near x w ∧ near y w
    (∀ i j, s i=s j → p i=p j → i=j) ∧
    (∀ i j, ((s i=s j ∧ edge (p i) (p j)) ∨ (s i ≠ s j ∧ p i=p j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val) ∧
    (∀ x, port q x → port p (f x)) ∧ (¬triangle q → ¬triangle p) := by
  intro edge f p port near tri
  obtain ⟨iso,adj⟩ := isometry u r t back forth
  have eq (x y) : f x=f y ↔ x=y := iso _ _
  have ed (x y) : edge (f x) (f y) ↔ edge x y := adj _ _
  refine ⟨fun i j z e => inj i j z ((eq _ _).mp e),?_,?_,?_⟩
  · intro i j
    unfold p
    rw [eq,ed]
    exact rel i j
  · rintro x ⟨i,j,d,e,g⟩
    exact ⟨i,j,d,congrArg f e,congrArg f g⟩
  · intro nt h
    have surj (x : (Fin 6 → Bool)) : ∃ y, f y=x := by
      refine ⟨fun i => u i != x (t i),?_⟩
      funext j
      simp only [f,back]
      cases u (r j) <;> cases x j <;> rfl
    have lift (x) (hp : port p (f x)) : port q x := by
      obtain ⟨i,j,d,e,g⟩ := hp
      exact ⟨i,j,d,(eq _ _).mp e,(eq _ _).mp g⟩
    have liftEdge (x y) (h : near (f x) (f y)) : near x y := by
      obtain ⟨ne,z,a,b⟩ := h
      obtain ⟨z,rfl⟩ := surj z
      exact ⟨fun e => ne (congrArg f e),z,(ed _ _).mp a,(ed _ _).mp b⟩
    obtain ⟨a,b,c,x,y,z,h1,h2,h3⟩ := h
    obtain ⟨a,rfl⟩ := surj a
    obtain ⟨b,rfl⟩ := surj b
    obtain ⟨c,rfl⟩ := surj c
    exact nt ⟨a,b,c,lift _ x,lift _ y,lift _ z,liftEdge _ _ h1,liftEdge _ _ h2,liftEdge _ _ h3⟩

-- The stabilizer of the four even ports has two types of extra port.
-- A translation by a corner and a swap of coordinate pairs, or of the
-- first two coordinates, suffice to send these types to 31 and 21.
def bits (n : Nat) : Word 6 := fun i => n.testBit i.val
def pairSwap (x : Nat) := [7,11,55,59].contains x
def lowSwap (x : Nat) := [22,26,38,42].contains x
def destination (x : Nat) := if [7,11,19,31,35,47,55,59].contains x then 31 else 21
def trans (x : Nat) := x ^^^ (if pairSwap x then 55 else if lowSwap x then 22 else destination x)
def perm (x : Nat) (i : Fin 6) : Fin 6 :=
  if pairSwap x then ([0,1,4,5,2,3] : List (Fin 6))[i.val]'(by simp)
  else if lowSwap x then ([1,0,2,3,4,5] : List (Fin 6))[i.val]'(by simp)
  else i
def action (x : Nat) (z : Word 6) := fun i => bits (trans x) (perm x i) != z (perm x i)
def pre (x y : Nat) := trans x ^^^ (if pairSwap x then if y=12 then 48 else if y=48 then 12 else y else y)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem data : ∀ x : Fin 64, x.val ∈ outer →
    let n := x.val
    (∀ i, perm n (perm n i) = i) ∧
    (∀ y ∈ square, pre n y ∈ square ∧ ∀ i, action n (bits (pre n y)) i = bits y i) ∧
    destination n ∈ [21,31] ∧ (∀ i, action n (bits n) i = bits (destination n) i) := by decide

def Normal (s : Fin 52 → Bool) :=
  ∃ (q : Fin 52 → Word 6) (y : Nat),
      Good (fun i => (s i,q i)) ∧ ¬Triangle (fun i => (s i,q i)) ∧
      (∀ a ∈ square, Carries s q a) ∧ y ∈ [21,31] ∧ Carries s q y

set_option maxHeartbeats 4000000 in
theorem normalized (s : Fin 52 → Bool) (q : Fin 52 → Word 6)
    (inj : ∀ i j, s i = s j → q i = q j → i = j)
    (adj : ∀ i j, ((s i = s j ∧ wordAdj (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (count : 5 ≤ jumps (List.ofFn s) ∧ jumps (List.ofFn s) ≤ 6)
    (nt : ¬Triangle (fun i => (s i,q i)))
    (p0 : Carries s q 0) (p12 : Carries s q 12) (p48 : Carries s q 48)
    (p60 : Carries s q 60) : Normal s := by
  let p : Path := fun i => (s i, q i)
  have g : Good p := ⟨fun i j e => inj i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj⟩
  obtain ⟨w,d,h⟩ := projection p g
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [eq] at count
  have all : ∀ a ∈ square, Carries s q a := by
    intro a ha
    simp only [square,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> assumption
  have sub : square ⊆ d := by
    intro a ha
    exact (all a ha).port (by simp [square] at ha; omega) h
  obtain ⟨x,hx,out⟩ : ∃ x ∈ d, x ∉ square := by
    apply Classical.byContradiction
    intro no
    have small := h.distinct.length_le_of_subset (show d ⊆ square by
      intro a ha
      apply Classical.byContradiction; intro e; exact no ⟨a,ha,e⟩)
    rw [h.size,show square.length = 4 by rfl] at small
    omega
  have xx := h.squareOuter count.2 nt sub x hx out
  obtain ⟨z,pz,hz⟩ := h.port x hx
  have lt : x < 64 := hz ▸ (show pack z < 64 from pack_lt _)
  have ez : z = bits x := by
    funext i
    exact (pack_bit z i).symm.trans (congrArg (fun a : Nat => a.testBit i.val) hz)
  have px : Carries s q x := by rwa [ez] at pz
  obtain ⟨invol,kept,dest,toDest⟩ := data ⟨x,lt⟩ xx
  obtain ⟨inj',adj',lift,nt'⟩ := transport s q inj adj (bits (trans x)) (perm x) (perm x) invol invol
  let q' := fun i => action x (q i)
  have take (a b : Nat) (pa : Carries s q a) (toB : ∀ i, action x (bits a) i = bits b i) :
      Carries s q' b := by
    have pb := lift (bits a) pa
    change Port (fun i => (s i,q' i)) (action x (bits a)) at pb
    rw [funext toB] at pb
    exact pb
  refine ⟨q',destination x,⟨fun i j e => inj' i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj'⟩,
      nt' nt,?_,dest,take _ _ px toDest⟩
  intro y hy
  exact take _ _ (all _ (kept y hy).1) (kept y hy).2

end Wedge

-- Upstream parent SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1
theorem exclude5 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → ∀ n ∈ [3,15,23,29,63], has n → False := by
  intro edge s q inj adj a b c d e f _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 5 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun _ a₀ a₁ a₂ n hn pn =>
    Wedge.narrowed s q inj adj (by omega) a₀ a₁ a₂ n hn pn

theorem square5 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → has 60 → Wedge.Normal s := by
  intro edge s q inj adj a b c d e f _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 5 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun nt a₀ a₁ a₂ a₃ =>
    Wedge.normalized s q inj adj (by omega) nt a₀ a₁ a₂ a₃

-- Upstream parent SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1
theorem exclude6 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → ∀ n ∈ [3,15,23,29,63], has n → False := by
  intro edge s q inj adj a b c d e f g _ _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 6 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun _ a₀ a₁ a₂ n hn pn =>
    Wedge.narrowed s q inj adj (by omega) a₀ a₁ a₂ n hn pn

theorem square6 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → has 60 → Wedge.Normal s := by
  intro edge s q inj adj a b c d e f g _ _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 6 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun nt a₀ a₁ a₂ a₃ =>
    Wedge.normalized s q inj adj (by omega) nt a₀ a₁ a₂ a₃


namespace Higher
open Wedge

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def crossings (p : Path) := changes (p 0).1 (tailSides p 0 51 rfl)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sheetOf {p : Path} (g : Good p) : ∃ w d, Sheet p (crossings p) w d := projection p g
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem close {p : Path} (g : Good p) {i j : Fin 52} (eq : col p i = col p j) :
    i = j ∨ i.val+1=j.val ∨ j.val+1=i.val := Wedge.close g eq
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Banned (k : Nat) (s : List Nat) := ∀ p : Path, Good p → crossings p = k →
    (∀ x ∈ s, Double p x) → False
variable {k : Nat} {p : Path} {w d : List Nat}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem independent (g : Good p) {x y} (a : Double p x) (b : Double p y) :
    adjacent x y = false := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := a
  obtain ⟨u,v,uv,cu,cv,dif⟩ := b
  by_cases e : x=y
  · rw [e,adjacent,Nat.xor_self]; rfl
  have dis : j.val < u.val ∨ v.val < i.val := by
    have a : i ≠ u := fun q => e (ci.symm.trans (q.symm ▸ cu))
    have b : i ≠ v := fun q => e (ci.symm.trans (q.symm ▸ cv))
    have c : j ≠ u := fun q => e (cj.symm.trans (q.symm ▸ cu))
    omega
  apply Bool.eq_false_iff.mpr
  intro ad
  have edge (a b : Fin 52) (ca : col p a=x) (cb : col p b=y) (s : (p a).1=(p b).1) :
      a.val+1=b.val ∨ b.val+1=a.val := by
    rw [←ca,←cb] at ad
    exact (g.2 a b).mp (.inl ⟨s,(adj_pack _ _).mp ad⟩)
  rcases dis with h|h
  · by_cases s : (p i).1=(p u).1
    · have := edge i u ci cu s; omega
    have := edge i v ci cv (by rw [Bool.eq_not_of_ne s,Bool.eq_not_of_ne dif];simp)
    omega
  · by_cases s : (p j).1=(p u).1
    · have := edge j u cj cu s; omega
    have := edge j v cj cv (by rw [Bool.eq_not_of_ne s,Bool.eq_not_of_ne dif];simp)
    omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Compatible (k : Nat) (d : List Nat) :=
  d.length = k ∧ d.Nodup ∧ (∀ x ∈ d, x < 64) ∧ (∀ x ∈ d, ∀ y ∈ d, adjacent x y = false) ∧
  ∀ s ⊆ d, ∀ b, (∀ y ∈ s, odd6 y = b) → cube.countP (near s) ≤ 2*s.length + cap k

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem compatible (h : Sheet p k w d) : Compatible k d := by
  refine ⟨h.size,h.distinct,?_,?_,h.cut⟩
  · intro x hx
    obtain ⟨i,j,_,rfl,_⟩ := (h.ports x).mp hx
    exact pack_lt _
  intro x hx y hy
  exact independent h.good ((h.ports x).mp hx) ((h.ports y).mp hy)


end Higher

-- Tight
namespace Higher
open Wedge
open Wedge

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (near s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP odd6 := by
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset
      ((List.nodup_range.sublist (show List.Sublist (emptyCols w) cube from List.filter_sublist)).sublist List.filter_sublist)
    intro x hx
    obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,ad⟩ := List.any_eq_true.mp ex
    obtain ⟨i,j,_,e,_⟩ := (h.ports y).mp (sub hy)
    have lt : y<64 := e ▸ (show col p i < 64 from Wedge.pack_lt _)
    have f := flip y x lt ad
    rw [mono y hy] at f
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (near s)
  have b := (oddBudget h hk).2
  omega

end Higher

-- Slack
namespace Higher.Slack
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def mult (s : List Nat) (x : Nat) := s.countP (fun y => adjacent y x)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def demand (s l : List Nat) := ((l.map (mult s)).sum)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def outside (s : List Nat) (x : Nat) := decide (mult s x = 0)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def extra (s l : List Nat) := (l.map fun x => mult s x - 1).sum
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def pool (s l : List Nat) := l.countP fun x => decide (0 < mult s x)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def side (b : Bool) := cube.filter (shade b)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def losses (s w : List Nat) (b : Bool) :=
  ((side b).filter fun x => !w.contains x).countP (outside s) +
  extra s ((side b).filter w.contains)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem debit (s w l : List Nat) :
    pool s l + ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.filter fun x => !w.contains x).length + demand s (l.filter w.contains) := by
  induction l with
  | nil => simp [pool,extra,demand]
  | cons x l ih =>
    cases hx : w.contains x <;> by_cases hz : mult s x = 0 <;>
      simp only [pool,extra,demand,List.countP_cons,List.filter_cons,List.map_cons,List.sum_cons,
        hx,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons,
        outside,decide_eq_true_eq] at * <;> (repeat' split) <;> omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem countMore (x : Nat) (s l : List Nat) :
    demand (x::s) l = l.countP (adjacent x) + demand s l := by
  induction l with
  | nil => simp [demand]
  | cons z l ih =>
    simp only [demand,List.map_cons,List.sum_cons,List.countP_cons,mult] at *
    split <;> omega
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem paid (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    demand s ((side b).filter w.contains) ≤ 2*s.length := by
  induction s with
  | nil =>
    have zero (l : List Nat) : demand [] l = 0 := by
      induction l <;> simp_all only [demand,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        mult,List.countP_nil,Nat.zero_add]
    rw [zero]; simp
  | cons x s ih =>
    have nd : (side b).Nodup := List.nodup_range.sublist List.filter_sublist
    have one : ((side b).filter w.contains).countP (adjacent x) ≤ w.countP (adjacent x) := by
      simp only [List.countP_eq_length_filter]
      apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
      intro z hz
      simp only [List.mem_filter,List.contains_iff_mem] at hz ⊢
      exact ⟨hz.1.2,hz.2⟩
    have := h.degree x (sub (by simp))
    have := ih (fun _ hz => sub (List.mem_cons_of_mem _ hz))
    rw [countMore,List.length_cons]
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    pool s (side b) + losses s w b ≤ cap k + 2*s.length := by
  have a := (h.capacity.2 b).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side b).filter fun x => !w.contains x).length ≤ cap k := by
    simpa only [side,emptyCols,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  exact Nat.add_le_add bound (paid h s sub b)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem oddCut (h : Sheet p k w d) (hk : k%2=1) (s : List Nat) (sub : s ⊆ d) :
    pool s (side true) + losses s w true + bit (col p 0) ≤ cap k + 2*s.length := by
  have a := (oddBudget h hk).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side true).filter fun x => !w.contains x).length + bit (col p 0) = cap k := by
    simpa [side,emptyCols,shade,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  have := paid h s sub true
  omega

end Higher.Slack

-- RootBounds
namespace Higher.Slack
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge5_0 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge5_1 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true + bit (col p 0) ≤ 1 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge6_0 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true ≤ 2 := by
  have t := cut h _ sub true
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge6_1 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true ≤ 1 := by
  have t := cut h _ sub true
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_0 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 24, 40, 48] ⊆ d) :
    losses [0, 24, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 24, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_1 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 36, 40, 48] ⊆ d) :
    losses [0, 36, 40, 48] w true + bit (col p 0) ≤ 3 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 36, 40, 48] (side true) = 15 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_2 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 20, 40, 48] ⊆ d) :
    losses [0, 20, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 20, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_3 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 60, 12, 48] ⊆ d) :
    losses [0, 60, 12, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 60, 12, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega

end Higher.Slack

-- OneLoss
namespace Higher.Slack
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def penalty (s w : List Nat) (x : Nat) :=
  if w.contains x then mult s x - 1 else if mult s x = 0 then 1 else 0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sumLoss (s w l : List Nat) :
    ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp [extra]
  | cons x l ih =>
    cases a : w.contains x <;>
      simp only [List.filter_cons,a,penalty,extra,List.map_cons,List.sum_cons,Bool.not_true,
         Bool.not_false,Bool.false_eq_true,if_true,if_false,List.countP_cons,outside,decide_eq_true_eq] at *
    all_goals omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem point (s w l : List Nat) (x : Nat) (hx : x ∈ l) :
    penalty s w x ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    have := ih h
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pair (s w l : List Nat) (x y : Nat) (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) :
    penalty s w x + penalty s w y ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h <;> rcases List.mem_cons.mp hy with rfl|k
    · contradiction
    · have := point s w l y k; omega
    · have := point s w l x h; omega
    · have := ih h k; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def regular (s w : List Nat) (x : Nat) := penalty s w x = 0
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pairCut (h : Sheet p k w d) (hk : k=5 ∨ k=6) (sub : [0,12,48] ⊆ d)
    (x y : Nat) (hx : x ∈ side true) (hy : y ∈ side true) (ne : x ≠ y) :
    regular [0,12,48] w x ∨ regular [0,12,48] w y := by
  have a : losses [0,12,48] w true ≤ 1 := by
    rcases hk with rfl|rfl
    · have := charge5_1 h sub; omega
    exact charge6_1 h sub
  unfold losses at a
  rw [sumLoss] at a
  have := pair [0,12,48] w _ x y hx hy ne
  unfold regular; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem endCut (h : Sheet p 5 w d) (sub : [0,12,48] ⊆ d)
    (x : Nat) (hx : x ∈ side true) (odd : odd6 (col p 0)) :
    regular [0,12,48] w x := by
  have a := charge5_1 h sub
  unfold losses bit at a
  rw [sumLoss,if_pos odd] at a
  have := point [0,12,48] w _ x hx
  unfold regular; omega

end Higher.Slack

-- Glued
namespace Higher.Glued
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def pos (i : Nat) := 2^(2*i)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
abbrev Assignment := Nat → Bool
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def slot (x s : Nat) := 1+x+64*s
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def project (x : Nat) := (x-1)%64
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def sheet (x : Nat) := (x-1)/64
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

variable {p : Path}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
open scoped Classical
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def assign (p : Path) (n : Nat) : Bool := decide (Seen p ((n-1)%64) ((n-1)/64))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem forest (h : Good p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cycleC (m : Good p) (xs : List Nat) (h : cycleOK xs) : Valid (assign p) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest m xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

end Higher.Glued

-- Phase
namespace Higher.Glued
open Wedge
open Wedge
variable {p : Path} {x : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem edge (h : Good p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem inj (h : Good p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))


open scoped Classical
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def rank (p : Path) (x : Nat) : Nat :=
  if h : ∃ i, idAt p i = x then (Classical.choose h).val else 0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem rankAt (g : Good p) (i : Fin 52) : rank p (idAt p i) = i.val := by
  unfold rank
  have h : ∃ j, idAt p j = idAt p i := ⟨i,rfl⟩
  rw [dif_pos h]
  exact congrArg Fin.val (inj g (Classical.choose_spec h))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def turn (x y z : Nat) := inside x ∧ inside y ∧ inside z ∧ near y x ∧ near y z ∧ x ≠ z
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x y z) : Decidable (turn x y z) := by unfold turn; infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem twoSteps (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    rank p x + 2 = rank p z ∨ rank p z + 2 = rank p x := by
  obtain ⟨bx,byy,bz,xy,yz,ne⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  obtain ⟨k,rfl⟩ := (hit bz).mp c
  rw [rankAt g,rankAt g]
  have sep : i ≠ k := fun e => ne (congrArg _ e)
  have u := (edge g j i).mp xy
  have v := (edge g j k).mp yz
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def phase (p : Path) (x : Nat) := decide (rank p x / 2 % 2 = 1)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem opposite (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    phase p x ≠ phase p z := by
  have := twoSteps g t a b c
  unfold phase
  simp only [ne_eq,decide_eq_decide]
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def extended (p : Path) (start n : Nat) :=
  if n ≤ start then assign p n else phase p (n-start)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem phaseC (g : Good p) (start : Nat) (bound : 128 ≤ start) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (extended p start)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [start+x,start+z]) := by
  let f := extended p start
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f extended; rw [if_pos (Nat.le_trans bv.2 bound)]
  have ext (v : Nat) (bv : inside v) : f (start+v) = phase p v := by
    unfold inside at bv; unfold f extended
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=start+x) (by simp) (negOk h)
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+x) (by simp) (posOk h)
          · exact anyOk (x:=start+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Higher.Glued

-- Residue
namespace Higher.Glued
open Wedge
open Wedge
variable {p : Path} {x y z m i j : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def touches (x y : Nat) := inside x ∧ inside y ∧ near x y
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem oneStep (g : Good p) (t : touches x y) (a : assign p x) (b : assign p y) :
    rank p x + 1 = rank p y ∨ rank p y + 1 = rank p x := by
  obtain ⟨bx,byy,xy⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  rw [rankAt g,rankAt g]
  exact (edge g i j).mp xy
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def consecutive (m i j : Nat) := (i+1)%m=j ∨ (j+1)%m=i
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def label (p : Path) (m x i : Nat) := assign p x = true ∧ rank p x % m = i
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem neighborLabel (g : Good p) (t : touches x y)
    (a : label p m x i) (b : label p m y j) : consecutive m i j := by
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  rcases oneStep g t a b with e|e
  · left; rw [Nat.mod_add_mod,e]
  · right; rw [Nat.mod_add_mod,e]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem different (g : Good p) (t : turn x y z) (hm : m=3 ∨ m=5)
    (a : label p m x i) (b : assign p y) (c : label p m z i) : False := by
  have := twoSteps g t a.1 b c.1
  have u := a.2
  have v := c.2
  rcases hm with rfl|rfl <;> omega
variable (f : Assignment) (idx : Nat → Nat → Nat)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
structure Labels (p : Path) (m : Nat) : Prop where
  phys : ∀ v, inside v → f v = assign p v
  spec : ∀ v, inside v → ∀ i, i < m → (f (idx v i) = true ↔ label p m v i)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem chooseC (h : Labels f idx p m) (hm : Nat.lt 0 m) (hx : inside x) :
    Valid f (neg x ||| lits pos ((List.range m).map (idx x))) := by
  by_cases e : f x
  · rw [h.phys x hx] at e
    have l := Nat.mod_lt (rank p x) hm
    exact right (anyOk (List.mem_map.mpr ⟨_, List.mem_range.mpr l,rfl⟩)
      (posOk ((h.spec x hx _ l).mpr ⟨e,rfl⟩)))
  exact left (negOk e)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem adjacentC (h : Labels f idx p m) (g : Good p) (t : touches x y)
    (hi : Nat.lt i m) (hj : Nat.lt j m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : Nat.lt i m) :
    Valid f (neg (idx x i) ||| (neg y ||| neg (idx z i))) := by
  by_cases a : f (idx x i)
  · apply right
    by_cases b : f y
    · rw [h.phys y t.2.1] at b
      exact right (negOk (fun c => different g t hm ((h.spec x t.1 i hi).mp a) b
        ((h.spec z t.2.2.1 i hi).mp c)))
    exact left (negOk b)
  exact left (negOk a)

end Higher.Glued

-- Extend
namespace Higher.Glued
open Wedge
open Wedge
open scoped Classical
variable {p : Path} {f : Assignment} {n : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def ind (n x i : Nat) := n + 128*i + x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def fill (p : Path) (m n : Nat) (u : Nat) : Bool :=
  decide (label p m ((u-n-1)%128+1) ((u-n-1)/128))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def extend (p : Path) (f : Assignment) (n u : Nat) :=
  if u ≤ n then f u else if u ≤ n+384 then fill p 3 n u else fill p 5 (n+384) u
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem atInd (p : Path) (m n x i : Nat) (h : inside x) :
    fill p m n (ind n x i) = true ↔ label p m x i := by
  unfold inside at h
  unfold fill ind
  rw [decide_eq_true_eq,show (n+128*i+x-n-1)%128+1=x by omega,
      show (n+128*i+x-n-1)/128=i by omega]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem extendLabels (b : 128 ≤ n) (a : ∀ x, inside x → f x = assign p x) :
    (∀ u, u ≤ n → extend p f n u = f u) ∧
    Labels (extend p f n) (ind n) p 3 ∧ Labels (extend p f n) (ind (n+384)) p 5 := by
  have unchanged (u) (h : u ≤ n) : extend p f n u = f u := by simp [extend,h]
  have phys (v) (h : inside v) := (unchanged v (Nat.le_trans h.2 b)).trans (a v h)
  refine ⟨unchanged,⟨phys,?_⟩,⟨phys,?_⟩⟩
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_pos (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_neg (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv

end Higher.Glued

-- SixEnds
namespace Higher
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sideIff (p : Path) : crossings p % 2 = 1 ↔ (p 0).1 ≠ (p 51).1 := by
  have aux (n : Nat) (a : Nat) (h : a+n=51) :
      changes ((p ⟨a,by omega⟩).1) (List.ofFn fun j : Fin n => (p ⟨a+j.val+1,by omega⟩).1) % 2 = 1 ↔
      (p ⟨a,by omega⟩).1 ≠ (p 51).1 := by
    induction n generalizing a with
    | zero =>
      have e : (⟨a,by omega⟩ : Fin 52) = 51 := Fin.ext (by simp; omega)
      simp [e,changes]
    | succ n ih =>
      have t := ih (a+1) (by omega)
      rw [List.ofFn_succ,changes]
      have eq : (List.ofFn fun j : Fin n => (p ⟨a+j.succ.val+1,by omega⟩).1) =
          (List.ofFn fun j : Fin n => (p ⟨a+1+j.val+1,by omega⟩).1) := by
        apply congrArg List.ofFn
        funext j
        exact congrArg (fun x => (p x).1) (Fin.ext (by simp; omega))
      rw [eq]
      simp only [Fin.val_zero,Nat.add_zero]
      have step (x y z : Bool) (l : List Bool) (r : changes y l % 2 = 1 ↔ y ≠ z) :
          ((if x=y then 0 else 1) + changes y l) % 2 = 1 ↔ x ≠ z := by
        cases x <;> cases y <;> cases z <;> simp at r ⊢ <;> omega
      exact step _ _ _ _ t
  exact aux 51 0 rfl

variable {p : Path} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sixEnds (h : Sheet p 6 w d) (c : crossings p = 6) :
    Glued.layer p 51 = 0 ∧ bit (col p 0) + bit (col p 51) = 1 ∧
    ∀ b, (emptyCols w).countP (shade b) = 9 := by
  have e : (p 51).1 = (p 0).1 := by
    apply Eq.symm
    exact Classical.byContradiction (fun ne => by have := (sideIff p).mpr ne;omega)
  refine ⟨if_pos e,?_,fun b => Nat.le_antisymm (h.capacity.2 b).2 (h.capacity.2 b).1⟩
  have b := h.balance
  have a := h.area
  have f (x) : bit x ≤ 1 := by unfold bit;split <;>decide
  have := f (col p 0)
  have := f (col p 51)
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def isSixEnd (p : Path) (x : Nat) := x = col p 0 ∨ x = col p 51
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem singleByColor (h : Sheet p 6 w d) (c : crossings p = 6)
    {x y : Nat} (a : isSixEnd p x) (b : isSixEnd p y) (same : odd6 x = odd6 y) : x = y := by
  have z := (sixEnds h c).2.1
  have ne : odd6 (col p 0) ≠ odd6 (col p 51) := by
    intro e
    unfold bit at z
    rw [e] at z
    split at z <;> omega
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> first | rfl | exact False.elim (ne same) | exact False.elim (ne same.symm)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem twoHoles (h : Sheet p 6 w d) (sub : [0,12,48] ⊆ d) :
    ∀ x ∈ Slack.side true, ∀ y ∈ Slack.side true, x ≠ y →
    Slack.regular [0,12,48] w x ∨ Slack.regular [0,12,48] w y := by
  intro x hx y hy ne
  exact Slack.pairCut h (.inr rfl) sub x y hx hy ne

end Higher

-- SixPorts
namespace Higher
open Wedge
open Wedge
variable {p : Path} {w d r : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def sixChoices (r : List Nat) := cube.filter fun x =>
  !r.contains x && r.all fun y => !adjacent x y
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem exactExtras (h : Sheet p 6 w d) (sub : r ⊆ d) (nd : r.Nodup) (size : r.length=4) :
    ∃ x ∈ sixChoices r, ∃ y ∈ sixChoices r, x ≠ y ∧ d.Perm (x::y::r) := by
  have c := compatible h
  have extra (s : List Nat) (l : s.length < 6) : ∃ x ∈ d, x ∉ s := by
    apply Classical.byContradiction;intro no
    have sub' : d ⊆ s := fun x hx => Classical.byContradiction fun n => no ⟨x,hx,n⟩
    have := List.Nodup.length_le_of_subset h.distinct sub'
    have := h.size; omega
  have ok (x : Nat) (a : x ∈ d) (b : x ∉ r) : x ∈ sixChoices r := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (c.2.2.1 _ a),?_⟩
    simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true]
    refine ⟨by simp [b],fun y hy => ?_⟩
    simp [c.2.2.2.1 x a y (sub hy)]
  obtain ⟨y,hy,ny⟩ := extra r (by omega)
  obtain ⟨x,hx,nx⟩ := extra (y::r) (by simp [size])
  rw [List.mem_cons,not_or] at nx
  refine ⟨x,ok x hx nx.2,y,ok y hy ny,nx.1,?_⟩
  have distinct : (x::y::r).Nodup := by simp [nx.1,nx.2,ny,nd]
  have s : x::y::r ⊆ d := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl|m
    · exact hx
    rcases List.mem_cons.mp m with rfl|k
    · exact hy
    exact sub k
  have back : d ⊆ x::y::r := by
    intro z hz
    apply Classical.byContradiction;intro bad
    have n : (z::x::y::r).Nodup := List.nodup_cons.mpr ⟨bad,distinct⟩
    have s' : z::x::y::r ⊆ d := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl|m
      · exact hz
      exact s m
    have := List.Nodup.length_le_of_subset n s'
    simp [size,h.size] at this
  exact (List.perm_ext_iff_of_nodup h.distinct distinct).mpr (fun _ => ⟨fun a => back a,fun a => s a⟩)

end Higher

-- SixCap
namespace Higher.Six
open Wedge
open Wedge Glued
variable {p : Path} {d w : List Nat} {f : Assignment}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def track (b : Bool) := Slack.side b
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def missing (w : List Nat) (b : Bool) (n : Nat) :=
  (((track b).take n).filter fun x => !w.contains x).length
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def H (x : Nat) := 257+x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def T (b : Bool) (x j : Nat) := 320+330*b.toNat+10*x+j
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem trackLen (b : Bool) : (track b).length=32 := by cases b <;> decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem finished (h : Sheet p 6 w d) (b : Bool) : missing w b 32 = 9 := by
  have e : ((track b).filter fun x => !w.contains x).length = (emptyCols w).countP (shade b) := by
    simp only [track,Slack.side,emptyCols,List.countP_eq_length_filter,List.filter_filter,Bool.and_comm]
  unfold missing
  rw [List.take_of_length_le (by rw [trackLen] <;> exact Nat.le_refl _),e]
  exact Nat.le_antisymm (h.capacity.2 b).2 (h.capacity.2 b).1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def next (b : Bool) (i x : Nat) := i<32 ∧ (track b)[i]? = some x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (b i x) : Decidable (next b i x) := by unfold next;infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem step (w : List Nat) {b i x} (a : next b i x) :
    missing w b (i+1) = missing w b i + if x ∈ w then 0 else 1 := by
  have l : i < (track b).length := by rw [trackLen]; exact a.1
  have e : (track b)[i]=x := by simpa [List.getElem?_eq_getElem l] using a.2
  unfold missing
  rw [List.take_succ_eq_append_getElem l,e,List.filter_append,List.length_append]
  by_cases hx : x ∈ w <;> simp [hx]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
structure Counts (f : Assignment) (w : List Nat) : Prop where
  empty : ∀ x, x<64 → (f (H x) = true ↔ x ∉ w)
  count : ∀ b x j, x≤32 → 1≤j → j≤10 → (f (T b x j) = true ↔ j ≤ missing w b x)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def aux (w : List Nat) (f : Assignment) (n : Nat) :=
  if n ≤ 256 then f n else if n ≤ 320 then !(w.contains (n-257))
  else decide ((n-321)%10+1 ≤ missing w (decide (650 < n)) ((n-321)%330/10))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem auxCounts (w : List Nat) (f : Assignment) : Counts (aux w f) w := by
  constructor
  · intro x hx
    rw [aux,if_neg (by unfold H;omega),if_pos (by unfold H;omega)]
    simp [H]
  intro b x j hx l u
  unfold aux T
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq]
  cases b <;> simp only [Bool.toNat_false,Bool.toNat_true]
  · rw [decide_eq_false (by omega),show (320+330*0+10*x+j-321)%330/10=x by omega,
        show (320+330*0+10*x+j-321)%10+1=j by omega]
  · rw [decide_eq_true (by omega),show (320+330*1+10*x+j-321)%330/10=x by omega,
        show (320+330*1+10*x+j-321)%10+1=j by omega]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem capC (h : Sheet p 6 w d) (c : Counts f w) (b : Bool) :
    Glued.Valid f (neg (T b 32 10)) := by
  apply negOk
  rw [ne_eq,c.count _ _ _ (by decide) (by decide) (by decide),finished h b]
  decide

end Higher.Six

-- SixClauses
namespace Higher.Six
open Wedge
open Wedge Glued
variable {p : Path} {d w : List Nat} {f : Assignment} {b : Bool} {x i j : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem nextBound (a : next b i x) : x<64 := by
  have mem := List.mem_of_getElem? a.2
  exact List.mem_range.mp (List.mem_filter.mp mem).1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem stay (h : Counts f w) (ok : i<32 ∧ 1≤j ∧ j≤10) :
    Glued.Valid f (neg (T b i j) ||| pos (T b (i+1) j)) := by
  by_cases a : f (T b i j)
  · obtain ⟨l,u,v⟩ := ok
    apply right;apply posOk
    rw [h.count _ _ _ (by omega) u v] at a
    rw [h.count _ _ _ (by omega) u v]
    have l' : i < (track b).length := by rw [trackLen];exact l
    have t : next b i ((track b)[i]) := ⟨l,List.getElem?_eq_getElem l'⟩
    rw [step _ t]; omega
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem first (h : Counts f w) (a : next b i x) :
    Glued.Valid f (neg (H x) ||| pos (T b (i+1) 1)) := by
  by_cases e : f (H x)
  · have := a.1
    apply right;apply posOk
    rw [h.count _ _ _ (by omega) (by decide) (by decide),step _ a,if_neg ((h.empty x (nextBound a)).mp e)]
    omega
  exact left (negOk e)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem inc (h : Counts f w) (a : next b i x) (l : 2≤j) (u : j≤10) :
    Glued.Valid f (neg (H x) ||| (neg (T b i (j-1)) ||| pos (T b (i+1) j))) := by
  by_cases e : f (H x)
  · apply right
    have := a.1
    by_cases q : f (T b i (j-1))
    · apply right;apply posOk
      rw [h.count _ _ _ (by omega) (by omega) (by omega)] at q
      rw [h.count _ _ _ (by omega) (by omega) u,step _ a,if_neg ((h.empty x (nextBound a)).mp e)]
      omega
    exact left (negOk q)
  exact left (negOk e)

end Higher.Six

-- SixAssignment
namespace Higher.Six
open Wedge
open Wedge Glued
open scoped Classical
variable {p : Path} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def E (x : Nat) := 129+x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def D (x : Nat) := 193+x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def early (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n≤128 then assign p n else if n≤192 then decide (isSixEnd p (n-129)) else decide (n-193 ∈ d)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def mid (p : Path) (d w : List Nat) (n : Nat) : Bool :=
  if n ≤ 980 then aux w (early p d) n else phase p (n-980)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def model (p : Path) (d w : List Nat) := extend p (mid p d w) 1108
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem small {u} (b : u≤980) :
    model p d w u = aux w (early p d) u := by
  unfold model extend
  rw [if_pos (by omega),mid,if_pos b]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem counters : Counts (model p d w) w := by
  constructor
  · intro x hx
    rw [small (by unfold H;omega)]
    exact (auxCounts _ _).empty _ hx
  intro b i j hi hj l
  have ub : T b i j ≤ 980 := by
    unfold T; cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega
  rw [small ub]
  exact (auxCounts _ _).count _ _ _ hi hj l
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem occ (x : Nat) (b : inside x) : model p d w x = assign p x := by
  unfold inside at b
  rw [small (by omega),aux,if_pos (by omega),early,if_pos b.2]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem labels : Labels (model p d w) (ind 1108) p 3 ∧ Labels (model p d w) (ind 1492) p 5 := by
  have a (x) (b : inside x) : mid p d w x = assign p x := by
    unfold inside at b
    rw [mid,if_pos (by omega),aux,if_pos (by omega),early,if_pos b.2]
  exact (extendLabels (n:=1108) (by decide) a).2
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem endE {x} (b : x<64) : model p d w (E x) = true ↔ isSixEnd p x := by
  unfold E
  rw [small (by omega),aux,if_pos (by omega),early,if_neg (by omega),if_pos (by omega),decide_eq_true_eq]
  simp
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem portD {x} (b : x<64) : model p d w (D x) = true ↔ x ∈ d := by
  unfold D
  rw [small (by omega),aux,if_pos (by omega),early,if_neg (by omega),if_neg (by omega),decide_eq_true_eq]
  simp
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem endC (h : Sheet p 6 w d) (c : crossings p = 6) (x y : Nat)
    (ok : x<64 ∧ y<64 ∧ odd6 x = odd6 y ∧ x≠y) :
    Glued.Valid (model p d w) (neg (E x) ||| neg (E y)) := by
  by_cases a : model p d w (E x)
  · exact right (negOk (fun b => ok.2.2.2 (singleByColor h c ((endE ok.1).mp a)
      ((endE ok.2.1).mp b) ok.2.2.1)))
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem extraC (h : Sheet p 6 w d) {r} (s : r ⊆ d) (n : r.Nodup) (l : r.length=4)
    (a : Nat) (xs : List Nat) (ok : ∀ x ∈ sixChoices r, x≠a → x ∈ xs) :
    Glued.Valid (model p d w) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨x,hx,y,hy,ne,m⟩ := exactExtras h s n l
  have use (v : Nat) (z : v ∈ sixChoices r) (e : v ≠ a) (v0 : v ∈ x::y::r) :
      Glued.Valid (model p d w) (lits (fun x => pos (D x)) xs) :=
    anyOk (g:=fun x => pos (D x)) (ok v z e)
      (posOk ((portD (List.mem_range.mp (List.mem_filter.mp z).1)).mpr (m.mem_iff.mpr v0)))
  by_cases b : x = a
  · exact use y hy (by omega) (by simp)
  exact use x hx b (by simp)

end Higher.Six

-- SixGraph
namespace Higher.Glued
open Wedge
open Wedge
variable {p : Path} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem upper (h : Good p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem lower (h : Sheet p 6 w d) (c : crossings p = 6) (x ns) (ok : six x ns) (a : assign p x) :
    (sheet x = 0 ∧ isSixEnd p (project x)) ∨ ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    exact .inl ⟨by simp [layer],Or.inl rfl⟩
  by_cases r : i=51
  · subst i
    exact .inl ⟨(sixEnds h c).1,Or.inr rfl⟩
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h.good e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h.good _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h.good _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z


open Higher.Six
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem upperC (h : Sheet p 6 w d) (x ns) (ok : triple x ns) :
    Valid (model p d w) (neg x ||| lits neg ns) := by
  by_cases a : model p d w x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [occ _ ok.1] at a
    apply upper h.good x ns ok a
    intro y hy
    rw [←occ (d:=d) (w:=w) _ (ok.2.2.2 y hy).1]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem lowerC (h : Sheet p 6 w d) (c : crossings p = 6) (x ns) (ok : six x ns) :
    Valid (model p d w) ((neg x ||| lits pos ns) ||| (if sheet x = 0 then pos (E (project x)) else 0)) := by
  by_cases a : model p d w x
  · rw [occ _ ok.1] at a
    rcases lower h c x ns ok a with ⟨e,z⟩|⟨y,hy,r⟩
    · apply right
      rw [if_pos e]
      exact posOk ((endE (by unfold project;omega)).mpr z)
    · apply left;apply right;apply anyOk (g:=pos) hy;apply posOk
      rw [occ _ (ok.2.2.2 y hy).1]
      exact r
  exact left (left (negOk a))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem gluedC (h : Sheet p 6 w d) (xs) (ok : cycleOK xs) :
    Valid (model p d w) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest h.good xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←occ (d:=d) (w:=w) x ⟨b.1,b.2.1⟩]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

end Higher.Glued

-- SixLink
namespace Higher.Glued
open Wedge
open Wedge Higher.Six
variable {p : Path} {d w : List Nat} (h : Sheet p 6 w d)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem occSlot (x s : Nat) (b : x<64) (u : s<2) :
    model p d w (slot x s) = true ↔ Seen p x s := by
  rw [occ _ (by unfold inside slot;omega),cell b u]
include h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pinC (x s : Nat) (a : x ∈ d) (u : s<2) : Valid (model p d w) (pos (slot x s)) := by
  have b := (compatible h).2.2.1 x a
  apply posOk
  rw [occSlot _ _ b u]
  obtain ⟨i,j,_,l,r,dif⟩ := (h.ports x).mp a
  have ne := mt (layer_eq p i j).mp dif
  have := layer_lt p i
  have := layer_lt p j
  by_cases e : layer p i = s
  · exact ⟨i,l,e⟩
  exact ⟨j,r,by omega⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem dblC (x s : Nat) (ok : x<64 ∧ s<2) :
    Valid (model p d w) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : model p d w (D x)
  · exact right (pinC h x s ((portD ok.1).mp a) ok.2)
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def notD (x : Nat) := neg (slot x 0) ||| neg (slot x 1)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem absentC (x : Nat) (b : x<64) (no : x ∉ d) : Valid (model p d w) (notD x) := by
  unfold notD
  by_cases a : model p d w (slot x 0)
  · apply right;apply negOk;intro u
    rw [occSlot _ _ b (by decide)] at a
    rw [occSlot _ _ b (by decide)] at u
    obtain ⟨i,l,v⟩ := a
    obtain ⟨j,r,w'⟩ := u
    have dif : (p i).1 ≠ (p j).1 := fun e => by have := (layer_eq _ _ _).mpr e; omega
    apply no
    apply (h.ports x).mpr
    rcases Higher.close h.good (l.trans r.symm) with e|e|e
    · exact False.elim (dif (congrArg (fun a => (p a).1) e))
    · exact ⟨i,j,e,l,r,dif⟩
    exact ⟨j,i,e,r,l,Ne.symm dif⟩
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem noThree {r} (sub : r ⊆ d) (nd : r.Nodup) (len : r.length=4)
    (x y z : Nat) (ok : x<64 ∧ y<64 ∧ z<64 ∧ x ∉ r ∧ y ∉ r ∧ z ∉ r ∧ x<y ∧ y<z) :
    Valid (model p d w) (notD x ||| (notD y ||| notD z)) := by
  obtain ⟨a,b,c,u,v,k,l,t⟩ := ok
  obtain ⟨i,_,j,_,ne,m⟩ := exactExtras h sub nd len
  by_cases hx : x ∈ d
  · apply right
    by_cases hy : y ∈ d
    · apply right; apply absentC h z c
      intro hz
      rw [m.mem_iff] at hx hy hz
      simp only [List.mem_cons,u,v,k,or_false] at hx hy hz
      rcases hx with ex|ex <;> rcases hy with ey|ey <;> rcases hz with ez|ez <;> omega
    exact left (absentC h _ b hy)
  exact left (absentC h _ a hx)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem presentC (x : Nat) (b : x<64) (a : x ∈ w) :
    Valid (model p d w) (pos (slot x 0) ||| pos (slot x 1)) := by
  obtain ⟨i,rfl⟩ := (h.seen x).mp a
  have := layer_lt p i
  by_cases e : layer p i = 0
  · exact left (posOk ((occSlot _ _ b (by decide)).mpr ⟨i,rfl,e⟩))
  exact right (posOk ((occSlot _ _ b (by decide)).mpr ⟨i,rfl,by omega⟩))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem holeC (x : Nat) (b : x<64) :
    Valid (model p d w) ((pos (slot x 0) ||| pos (slot x 1)) ||| pos (H x)) := by
  by_cases a : x ∈ w
  · exact left (presentC h _ b a)
  exact right (posOk ((Six.counters.empty _ b).mpr a))

end Higher.Glued

-- SixPhase
namespace Higher.Glued
open Wedge
open Wedge
open Higher.Six
variable {p : Path}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem phaseSix (g : Good p) (t0 d : List Nat) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (model p d t0)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [980+x,980+z]) := by
  let f := model p d t0
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    exact occ v bv
  have ext (v : Nat) (bv : inside v) : f (980+v) = phase p v := by
    unfold inside at bv
    unfold f model extend
    rw [if_pos (by omega),mid,if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (980+x)
          · exact anyOk (x:=980+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=980+x) (by simp) (negOk h)
        · by_cases h : f (980+x)
          · exact anyOk (x:=980+x) (by simp) (posOk h)
          · exact anyOk (x:=980+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Higher.Glued

-- SixPair
namespace Higher.Glued
open Wedge
open Wedge Higher.Six
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def trouble (x s : Nat) := x ∈ Slack.side true ∧ s<2 ∧ Slack.mult [0,12,48] x ≠ 1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x s) : Decidable (trouble x s) := by unfold trouble;infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def fixC (x s : Nat) :=
  if Slack.mult [0,12,48] x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x s)
variable {p : Path} {d w : List Nat} (h : Sheet p 6 w d)
include h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem repair (x s : Nat) (e : trouble x s) (r : Slack.regular [0,12,48] w x) :
    Valid (model p d w) (fixC x s) := by
  have b : x<64 := List.mem_range.mp (List.mem_filter.mp e.1).1
  unfold Slack.regular Slack.penalty at r
  unfold fixC
  split
  · rename_i z
    apply presentC h x b
    apply Classical.byContradiction;intro m
    simp [m,z] at r
  · rename_i z
    have v := e.2.2
    apply negOk;intro a
    obtain ⟨i,a,_⟩ := (occSlot _ _ b e.2.1).mp a
    have hx := (h.seen x).mpr ⟨i,a⟩
    simp [hx] at r
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pairC (sub : [0,12,48] ⊆ d) (x s y a : Nat)
    (ok : trouble x s ∧ trouble y a ∧ x ≠ y) :
    Valid (model p d w) (fixC x s ||| fixC y a) := by
  rcases twoHoles h sub x ok.1.1 y ok.2.1.1 ok.2.2 with r|r
  · exact left (repair h x s ok.1 r)
  exact right (repair h y a ok.2.1 r)

end Higher.Glued

-- Forty
namespace Higher.Forty
open Wedge
open Wedge Higher.Glued Higher.Six Higher.Slack
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def cost (s : List Nat) (x : Nat) := if mult s x = 0 then 1 else mult s x - 1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def lit (s : List Nat) (x a : Nat) :=
  if mult s x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x a)
variable {p : Path} {w d : List Nat} (h : Sheet p 6 w d) {s : List Nat}
include h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pay (x a : Nat) (b : x ∈ side true) (u : a < 2)
    (fail : ¬ Glued.Valid (model p d w) (lit s x a)) :
    cost s x ≤ penalty s w x := by
  have xb : x<64 := List.mem_range.mp (List.mem_filter.mp b).1
  unfold cost penalty
  unfold lit at fail
  by_cases r : w.contains x = true
  · rw [if_pos r]
    split
    · rename_i m
      rw [if_pos m] at fail
      exact False.elim (fail (presentC h _ xb (List.contains_iff_mem.mp r)))
    · exact Nat.le_refl _
  · rw [if_neg r]
    split
    · exact Nat.le_refl _
    · rename_i m
      rw [if_neg m] at fail
      exfalso
      apply fail
      apply negOk
      intro t
      obtain ⟨i,e,_⟩ := (occSlot _ _ xb u).mp t
      exact r (List.contains_iff_mem.mpr ((h.seen x).mpr ⟨i,e⟩))
omit h in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem tripleLoss (s w : List Nat) (x y z : Nat) (l : List Nat)
    (a : x ∈ l) (b : y ∈ l) (c : z ∈ l) (ab : x ≠ y) (ac : x ≠ z) (bc : y ≠ z) :
    penalty s w x + penalty s w y + penalty s w z ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at a
  | cons j l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp a with rfl|ax
    ·
      have := pair s w l y z ((List.mem_cons.mp b).resolve_left (Ne.symm ab))
        ((List.mem_cons.mp c).resolve_left (Ne.symm ac)) bc
      omega
    rcases List.mem_cons.mp b with rfl|byy
    · have := pair s w l x z ax ((List.mem_cons.mp c).resolve_left (Ne.symm bc)) ac
      omega
    rcases List.mem_cons.mp c with rfl|cz
    · have := pair s w l x y ax byy ab
      omega
    have := ih ax byy cz
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem budget (sub : s ⊆ d) {k : Nat} (e : pool s (side true) + k = 9 + 2*s.length) :
    ((side true).map (penalty s w)).sum ≤ k := by
  have t := cut h _ sub true
  unfold losses at t
  rw [sumLoss] at t
  change pool s (side true) + _ ≤ 9 + 2*s.length at t
  omega
variable {k : Nat} (lim : ((side true).map (penalty s w)).sum ≤ k)
include lim
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem one (x a : Nat) (ok : x ∈ side true ∧ a<2 ∧ k < cost s x) :
    Glued.Valid (model p d w) (lit s x a) := by
  apply Classical.byContradiction;intro n
  have := pay h x a ok.1 ok.2.1 n
  have := point s w _ x ok.1
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem two (x a y b : Nat)
    (ok : x ∈ side true ∧ a<2 ∧ y ∈ side true ∧ b<2 ∧ x≠y ∧ k < cost s x + cost s y) :
    Glued.Valid (model p d w) (lit s x a ||| lit s y b) := by
  rcases ok with ⟨X,A,Y,B,N,H⟩
  apply Classical.byContradiction;intro n
  have i := pay (s:=s) h x a X A (fun v => n (left v))
  have j := pay (s:=s) h y b Y B (fun v => n (right v))
  have := pair s w _ x y X Y N
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem three (x a y b z c : Nat)
    (ok : x ∈ side true ∧ a<2 ∧ y ∈ side true ∧ b<2 ∧ z ∈ side true ∧ c<2 ∧
      x≠y ∧ x≠z ∧ y≠z ∧ k < cost s x + cost s y + cost s z) :
    Glued.Valid (model p d w) (lit s x a ||| (lit s y b ||| lit s z c)) := by
  rcases ok with ⟨X,A,Y,B,Z,C,N,M,L,H⟩
  apply Classical.byContradiction;intro n
  have i := pay (s:=s) h x a X A (fun v => n (left v))
  have j := pay (s:=s) h y b Y B (fun v => n (right (left v)))
  have t := pay (s:=s) h z c Z C (fun v => n (right (right v)))
  have := tripleLoss s w x y z _ X Y Z N M L
  omega

end Higher.Forty

-- Family
namespace Higher.Family
open Wedge
open Wedge Glued Six
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
abbrev Pairs := List (Nat × Nat)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Done (r : List Nat) (ps : Pairs) := ∀ q ∈ ps, Banned 6 (r ++ [q.1,q.2])
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Fits (r : List Nat) (ps : Pairs) (d : List Nat) :=
  ∃ q ∈ ps, d.Perm (r ++ [q.1,q.2])
variable {r d w : List Nat} {ps : Pairs} {p : Path}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pickC (fit : Fits r ps d) (xs : List Nat)
    (ok : ∀ q ∈ ps, ∃ x ∈ xs, x < 64 ∧ x ∈ [q.1,q.2]) :
    Glued.Valid (model p d w) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨q,hq,e⟩ := fit
  obtain ⟨x,m,b,v⟩ := ok q hq
  exact anyOk (g:=fun x => pos (D x)) m
    (posOk ((portD b).mpr (e.mem_iff.mpr (List.mem_append.mpr (.inr v)))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem edgeC (fit : Fits r ps d) (a : Nat) (xs : List Nat)
    (ok : a < 64 ∧ ∀ q ∈ ps, a ∈ r ++ [q.1,q.2] → ∃ x ∈ xs, x < 64 ∧ x ∈ [q.1,q.2]) :
    Glued.Valid (model p d w) (neg (D a) ||| lits (fun x => pos (D x)) xs) := by
  by_cases u : model p d w (D a)
  · obtain ⟨q,hq,e⟩ := fit
    obtain ⟨x,m,b,v⟩ := ok.2 q hq (e.mem_iff.mp ((portD ok.1).mp u))
    exact right (anyOk (g:=fun x => pos (D x)) m
      (posOk ((portD b).mpr (e.mem_iff.mpr (List.mem_append.mpr (.inr v))))))
  exact left (negOk u)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem gone (h : Sheet p 6 w d) (fit : Fits r ps d) (x : Nat)
    (ok : x<64 ∧ ∀ q ∈ ps, x ∉ r ++ [q.1,q.2]) :
    Glued.Valid (model p d w) (notD x) := by
  obtain ⟨q,hq,e⟩ := fit
  exact absentC h x ok.1 (fun m => ok.2 q hq (e.mem_iff.mp m))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem doneOf (nd : ∀ q ∈ ps, (r ++ [q.1,q.2]).Nodup) (len : r.length=4)
    (f : ∀ {p : Path} {d w}, Sheet p 6 w d → crossings p = 6 → r ⊆ d → Fits r ps d → False) :
    Done r ps := by
  intro q hq p g e dbl
  obtain ⟨w,d,h⟩ := sheetOf g
  rw [e] at h
  have sub : r ++ [q.1,q.2] ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have z : d ⊆ r ++ [q.1,q.2] := by
    intro x hx
    apply Classical.byContradiction;intro bad
    have t := (List.nodup_cons.mpr ⟨bad,nd _ hq⟩).length_le_of_subset
      (show x :: (r ++ [q.1,q.2]) ⊆ d from fun y hy => by
        rcases List.mem_cons.mp hy with rfl | m
        · exact hx
        · exact sub m)
    simp [len,h.size] at t
  exact f h e (fun x hx => sub (List.mem_append.mpr (.inl hx)))
    ⟨q,hq,List.perm_ext_iff_of_nodup h.distinct (nd _ hq) |>.mpr (fun _ => ⟨fun m => z m,fun m => sub m⟩)⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem capacity {s t : List Nat} (sub : t ⊆ s) (b : Bool)
    (col : ∀ x ∈ t, odd6 x = b) (big : 2*t.length + 9 < cube.countP (Wedge.near t)) :
    Banned 6 s := by
  intro p g e dbl
  obtain ⟨w,d,h⟩ := sheetOf g
  rw [e] at h
  exact Nat.not_lt.mpr (h.cut t (fun x hx => (h.ports x).mpr (dbl x (sub hx))) b col) big

end Higher.Family

namespace DonorSeed
open Wedge Higher Higher.Glued Higher.Six Higher.Forty Higher.Slack
inductive Rule where
  | pin (x s : Nat)
  | up (x : Nat) (ns : List Nat)
  | low (x : Nat) (ns : List Nat)
  | cycle (xs : List Nat)
  | endpt (x y : Nat)
  | dbl (x s : Nat)
  | absent (x : Nat)
  | extra (a : Nat) (xs : List Nat)
  | pair (x s y a : Nat)
  | nth (x y z : Nat)
  | hole (x : Nat)
  | stayc (b : Bool) (i j : Nat)
  | firstc (b : Bool) (i x : Nat)
  | incc (b : Bool) (i j x : Nat)
  | capc (b : Bool)
  | phasec (x y z : Nat) (sign : Bool)
  | choose3 (x : Nat)
  | choose5 (x : Nat)
  | adj3 (x y i j : Nat)
  | adj5 (x y i j : Nat)
  | diff3 (x y z i : Nat)
  | diff5 (x y z i : Nat)
def Rule.good (root : List Nat) : Rule → Prop
  | .pin x s => x ∈ root ∧ s < 2
  | .up x ns => triple x ns
  | .low x ns => six x ns
  | .cycle xs => cycleOK xs
  | .endpt x y => x<64 ∧ y<64 ∧ odd6 x = odd6 y ∧ x≠y
  | .dbl x s => x<64 ∧ s<2
  | .absent x => x<64 ∧ x ∉ root ∧ x ∉ sixChoices root
  | .extra a xs => ∀ x ∈ sixChoices root, x≠a → x ∈ xs
  | .pair x s y a => trouble x s ∧ trouble y a ∧ x≠y
  | .nth x y z => x<64 ∧ y<64 ∧ z<64 ∧ x ∉ root ∧ y ∉ root ∧ z ∉ root ∧ x<y ∧ y<z
  | .hole x => x<64
  | .stayc b i j => i<32 ∧ 1≤j ∧ j≤10
  | .firstc b i x => next b i x
  | .incc b i j x => next b i x ∧ 2≤j ∧ j≤10
  | .capc b => True
  | .phasec x y z sign => turn x y z
  | .choose3 x => inside x
  | .choose5 x => inside x
  | .adj3 x y i j => touches x y ∧ i<3 ∧ j<3 ∧ ¬consecutive 3 i j
  | .adj5 x y i j => touches x y ∧ i<5 ∧ j<5 ∧ ¬consecutive 5 i j
  | .diff3 x y z i => turn x y z ∧ i<3
  | .diff5 x y z i => turn x y z ∧ i<5
instance (x y : Nat) : Decidable (touches x y) := by unfold touches inside; infer_instance
instance (m i j : Nat) : Decidable (consecutive m i j) := by unfold consecutive; infer_instance
instance (x s : Nat) : Decidable (trouble x s) := by unfold trouble; infer_instance
instance (root : List Nat) (r : Rule) : Decidable (r.good root) := by
  cases r <;> unfold Rule.good <;> infer_instance
def Rule.val : Rule → Nat
  | .pin x s => pos (slot x s)
  | .up x ns => neg x ||| lits neg ns
  | .low x ns => (neg x ||| lits pos ns) ||| (if sheet x = 0 then pos (E (project x)) else 0)
  | .cycle xs => lits neg xs
  | .endpt x y => neg (E x) ||| neg (E y)
  | .dbl x s => neg (D x) ||| pos (slot x s)
  | .absent x => notD x
  | .extra a xs => lits (fun x => pos (D x)) xs
  | .pair x s y a => fixC x s ||| fixC y a
  | .nth x y z => notD x ||| (notD y ||| notD z)
  | .hole x => (pos (slot x 0) ||| pos (slot x 1)) ||| pos (H x)
  | .stayc b i j => neg (T b i j) ||| pos (T b (i+1) j)
  | .firstc b i x => neg (H x) ||| pos (T b (i+1) 1)
  | .incc b i j x => neg (H x) ||| (neg (T b i (j-1)) ||| pos (T b (i+1) j))
  | .capc b => neg (T b 32 10)
  | .phasec x y z sign => lits neg [x,y,z] ||| lits (if sign then pos else neg) [980+x,980+z]
  | .choose3 x => neg x ||| lits pos ((List.range 3).map (ind 1108 x))
  | .choose5 x => neg x ||| lits pos ((List.range 5).map (ind 1492 x))
  | .adj3 x y i j => neg (ind 1108 x i) ||| neg (ind 1108 y j)
  | .adj5 x y i j => neg (ind 1492 x i) ||| neg (ind 1492 y j)
  | .diff3 x y z i => neg (ind 1108 x i) ||| (neg y ||| neg (ind 1108 z i))
  | .diff5 x y z i => neg (ind 1492 x i) ||| (neg y ||| neg (ind 1492 z i))
theorem Rule.sound {p : Path} {d w root : List Nat}
    (h : Sheet p 6 w d) (c : crossings p=6) (sub : root ⊆ d) (base : [0,12,48] ⊆ root)
    (rootND : root.Nodup) (rootLen : root.length=4)
    (r : Rule) (ok : r.good root) : Replay.Sat (model p d w) r.val := by
  change Higher.Glued.Valid (model p d w) r.val
  cases r with
  | pin x s =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact pinC h x s (sub ok.1) ok.2
  | up x ns =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact upperC h x ns ok
  | low x ns =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact lowerC h c x ns ok
  | cycle xs =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact gluedC h xs ok
  | endpt x y =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact endC h c x y ok
  | dbl x s =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact dblC h x s ok
  | absent x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    apply absentC h x ok.1
    intro hx
    obtain ⟨u,hu,v,hv,ne,m⟩ := exactExtras h sub rootND rootLen
    rw [m.mem_iff] at hx
    rcases List.mem_cons.mp hx with rfl|q
    · exact ok.2.2 hu
    rcases List.mem_cons.mp q with rfl|q
    · exact ok.2.2 hv
    exact ok.2.1 q
  | extra a xs =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact extraC h sub rootND rootLen a xs ok
  | pair x s y a =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact pairC h (fun x hx => sub (base hx)) x s y a ok
  | nth x y z =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact noThree h sub rootND rootLen x y z ok
  | hole x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact holeC h x ok
  | stayc b i j =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact stay counters ok
  | firstc b i x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact first counters ok
  | incc b i j x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact inc counters ok.1 ok.2.1 ok.2.2
  | capc b =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact capC h counters b
  | phasec x y z sign =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact phaseSix h.good w d x y z ok sign
  | choose3 x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact chooseC _ _ labels.1 (Nat.zero_lt_succ 2) ok
  | choose5 x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact chooseC _ _ labels.2 (Nat.zero_lt_succ 4) ok
  | adj3 x y i j =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact adjacentC _ _ labels.1 h.good ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  | adj5 x y i j =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact adjacentC _ _ labels.2 h.good ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  | diff3 x y z i =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact differentC _ _ labels.1 h.good ok.1 (by decide) ok.2
  | diff5 x y z i =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact differentC _ _ labels.2 h.good ok.1 (by decide) ok.2
end DonorSeed
namespace C6Projection
open Wedge Higher Higher.Glued Higher.Six
def wordOf (x : Fin 64) : Wedge.Word 6 := fun j => x.val.testBit j.val
theorem packWord (x : Fin 64) : Wedge.pack (wordOf x) = x.val := by
  have h : ∀ x : Fin 64, Wedge.pack (wordOf x) = x.val := by decide +kernel
  exact h x
def ofZ (z : Fin 52 → Bool × Fin 64) : Wedge.Path := fun i => ((z i).1, wordOf (z i).2)
theorem colOfZ (z : Fin 52 → Bool × Fin 64) (i : Fin 52) :
    Wedge.col (ofZ z) i = (z i).2.val := packWord _
theorem wordEq (z : Fin 52 → Bool × Fin 64) (i j : Fin 52) :
    ((ofZ z) i).2 = ((ofZ z) j).2 ↔ (z i).2 = (z j).2 := by
  constructor
  · intro h
    apply Fin.ext
    have e := congrArg Wedge.pack h
    exact (colOfZ z i).symm.trans (e.trans (colOfZ z j))
  · intro h
    change wordOf (z i).2 = wordOf (z j).2
    rw [h]
theorem goodOfZ (z : Fin 52 → Bool × Fin 64) (inj : Function.Injective z)
    (adj : ∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
      ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) :
    Wedge.Good (ofZ z) := by
  constructor
  · intro i j e
    apply inj
    have es : (ofZ z i).1 = (ofZ z j).1 := congrArg Prod.fst e
    change (z i).1 = (z j).1 at es
    exact Prod.ext es ((wordEq z i j).mp (congrArg Prod.snd e))
  intro i j
  rw [← Wedge.adj_pack, wordEq z i j]
  change (((z i).1=(z j).1 ∧ Wedge.adjacent (Wedge.col (ofZ z) i) (Wedge.col (ofZ z) j)) ∨
      ((z i).1≠(z j).1 ∧ (z i).2=(z j).2)) ↔ i.val+1=j.val ∨ j.val+1=i.val
  rw [colOfZ z i,colOfZ z j]
  exact adj i j
def seenZ (z : Fin 52 → Bool × Fin 64) (n : Nat) : Prop :=
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
theorem modelSeenZ (z : Fin 52 → Bool × Fin 64) (d w : List Nat) (n : Nat) (hn : Higher.Glued.inside n) :
    Higher.Six.model (ofZ z) d w n = true ↔ seenZ z n := by
  classical
  rw [Higher.Six.occ n hn, Higher.Glued.assign, decide_eq_true_eq]
  unfold Higher.Glued.Seen seenZ
  simp only [colOfZ, Higher.Glued.layer, ofZ]
  rfl
theorem sheetZ (z : Fin 52 → Bool × Fin 64) (w d : List Nat)
    (h : Function.Injective z ∧
      (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
      ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
      (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
      (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
      (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
      (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
      (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
        (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
      ([0,12,48,7] : List Nat) ⊆ d) :
    ∃ w' d' : List Nat, Wedge.Sheet (ofZ z) 6 w' d' ∧
      Higher.crossings (ofZ z)=6 ∧ ([0,12,48,7] : List Nat) ⊆ d' := by
  rcases h with ⟨inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap,sub⟩
  have g := goodOfZ z inj adj
  obtain ⟨w',d',hs⟩ := Higher.sheetOf g
  have ports : ∀ x, x ∈ d' ↔ x ∈ d := by
    intro x
    rw [hs.ports x, dm x]
    unfold Wedge.Double
    simp only [colOfZ,ofZ]
  have perm : d'.Perm d := (List.perm_ext_iff_of_nodup hs.distinct dn).mpr ports
  have c : Higher.crossings (ofZ z) = 6 := hs.size.symm.trans (perm.length_eq.trans dl)
  refine ⟨w',d',?_,c,fun x hx => (ports x).mpr (sub hx)⟩
  simpa only [c] using hs

-- Exact projection of a proven clause under occupancy facts that falsify all removed literals.
def prune (m cut : Nat) : Nat := m ^^^ (m &&& cut)
theorem pruneSound {f : Nat → Bool} {m cut : Nat}
    (h : Replay.Sat f m)
    (hf : ∀ k, cut.testBit k = true → f (k/2) ≠ (k%2 == 0)) :
    Replay.Sat f (prune m cut) := by
  obtain ⟨i,hi,e⟩ := h
  have a : cut.testBit i = false := by
    cases eq : cut.testBit i
    · rfl
    exact (hf i eq e).elim
  exact ⟨i,by simp [prune,Nat.testBit_xor,Nat.testBit_and,hi,a],e⟩

theorem evensSub : ∀ (xs : List Nat) a, a ∈ evens xs → a ∈ xs
  | [], a, h => by simp [evens] at h
  | [x], a, h => by simpa [evens] using h
  | x::y::t, a, h => by
    simp only [evens,List.mem_cons] at h ⊢
    rcases h with rfl|h
    · exact .inl rfl
    · exact .inr (.inr (evensSub t a h))
theorem mkClaims {f : Nat → Bool} (depth : Nat) (xs : List Nat) (nonempty : xs ≠ [])
    (h : ∀ a ∈ xs, Replay.Sat f (Replay.readBits 16 a)) :
    Replay.Claims f (mkStore depth xs) := by
  induction depth generalizing xs with
  | zero =>
    cases xs with
    | nil => exact (nonempty rfl).elim
    | cons a t => exact h a (by simp)
  | succ depth ih =>
    cases xs with
    | nil => exact (nonempty rfl).elim
    | cons a xs =>
      cases xs with
      | nil => exact h a (by simp)
      | cons b t =>
        change Replay.Claims f (mkStore depth (evens (a::b::t))) ∧ Replay.Claims f (mkStore depth (evens (b::t)))
        constructor
        · apply ih
          · simp [evens]
          · intro v hv; exact h v (evensSub _ v hv)
        · apply ih
          · cases t <;> simp [evens]
          · intro v hv; exact h v (List.mem_cons_of_mem a (evensSub _ v hv))
end C6Projection
namespace C6Projection
open Wedge Higher Higher.Glued Higher.Six
abbrev Row := DonorSeed.Rule × Nat
def root : List Nat := [0,12,48,7]
def checkRows (cut : Nat) (rows : List Row) : Bool :=
  rows.all fun t => decide (t.1.good root) && (prune t.1.val cut == Replay.readBits 16 t.2)
theorem checkAppend (cut : Nat) (a b : List Row) :
    checkRows cut (a++b) = (checkRows cut a && checkRows cut b) := by
  simp only [checkRows,List.all_append]
theorem checkJoin (cut : Nat) (a b : List Row) (ha : checkRows cut a = true) (hb : checkRows cut b = true) :
    checkRows cut (a ++ b) = true := by
  rw [checkAppend,ha,hb]; rfl
theorem rowsSound {p : Path} {w d : List Nat} (h : Sheet p 6 w d) (c : crossings p=6)
    (sub : root ⊆ d) (cut : Nat) (rows : List Row) (checked : checkRows cut rows = true)
    (hf : ∀ k, cut.testBit k = true → model p d w (k/2) ≠ (k%2 == 0)) :
    ∀ u ∈ rows.map Prod.snd, Replay.Sat (model p d w) (Replay.readBits 16 u) := by
  intro u hu
  obtain ⟨t,ht,eq⟩ := List.mem_map.mp hu
  subst u
  have a := List.all_eq_true.mp checked t ht
  obtain ⟨good,eq⟩ := Bool.and_eq_true_iff.mp a
  rw [←beq_iff_eq.mp eq]
  exact pruneSound (DonorSeed.Rule.sound h c sub (by decide) (by decide) rfl t.1 (of_decide_eq_true good)) hf
end C6Projection

namespace C6R7Projected
namespace Case0
open C6R7LiteralCase0
def cut : Nat := 0x8000000000100000180000000002000000000000000000000
private def rows0 : List C6Projection.Row := [((.pin 0 0), 0x2),
((.pin 0 1), 0x82),
((.pin 12 0), 0x1a),
((.pin 12 1), 0x9a),
((.pin 48 0), 0x62),
((.pin 48 1), 0xe2),
((.pin 7 0), 0x10),
((.pin 7 1), 0x90),
((.up 1 [2, 3, 65]), 0x10601c02803),
((.low 1 [2, 3, 5, 9, 17, 33]), 0x2041081101201401802003),
((.cycle [1, 2, 65, 66]), 0x10a20c02803),
((.up 2 [1, 10, 18]), 0x4a05402803),
((.low 2 [4, 6, 10, 18, 34, 66]), 0x2082102202402803004005),
((.up 3 [1, 7, 11]), 0x2e03c03803),
((.up 3 [1, 7, 19]), 0x4e03c03803),
((.up 3 [1, 7, 35]), 0x8e03c03803),
((.up 3 [1, 11, 19]), 0x4e05c03803),
((.up 3 [1, 11, 35]), 0x8e05c03803),
((.up 3 [1, 19, 35]), 0x8e09c03803),
((.low 3 [4, 7, 11, 19, 35, 67]), 0x20c2182302602c03804007),
((.up 4 [3, 8, 12]), 0x3204404807),
((.up 4 [3, 8, 20]), 0x5204404807),
((.up 4 [3, 8, 36]), 0x9204404807),
((.up 4 [2, 8, 12]), 0x3204404805),
((.up 4 [2, 8, 20]), 0x5204404805),
((.up 4 [2, 8, 36]), 0x9204404805),
((.up 4 [8, 12, 20]), 0x5206408809),
((.up 4 [8, 12, 36]), 0x9206408809),
((.up 4 [8, 20, 36]), 0x920a408809),
((.cycle [4, 8, 68, 72]), 0x12222408809),
((.up 5 [1, 13, 37]), 0x9606c05803),
((.up 6 [8, 2, 22]), 0x5a04406805)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows0OK : C6Projection.checkRows cut rows0 = true := by decide +kernel
private def rows1 : List C6Projection.Row := [((.up 6 [8, 2, 38]), 0x9a04406805),
((.up 6 [8, 14, 22]), 0x5a0740880d),
((.up 6 [8, 14, 38]), 0x9a0740880d),
((.up 6 [8, 22, 38]), 0x9a0b40880d),
((.low 6 [5, 2, 14, 22, 38, 70]), 0x2182302602c03803405004),
((.cycle [6, 8, 70, 72]), 0x1222340880d),
((.endpt 5 0), 0x86903),
((.up 7 [8, 3, 23]), 0x5e04407807),
((.up 7 [8, 3, 39]), 0x9e04407807),
((.up 7 [8, 15, 23]), 0x5e07c0880f),
((.up 7 [8, 15, 39]), 0x9e07c0880f),
((.up 7 [8, 23, 39]), 0x9e0bc0880f),
((.low 7 [5, 3, 15, 23, 39, 71]), 0x21c2382702e03c03c05006),
((.cycle [7, 8, 71, 72]), 0x12223c0880f),
((.endpt 6 0), 0x87903),
((.up 8 [7, 6, 72]), 0x1220440780d),
((.up 8 [7, 4, 72]), 0x12204407809),
((.up 8 [7, 16, 72]), 0x1220840880f),
((.up 8 [7, 40, 72]), 0x1221440880f),
((.up 8 [6, 4, 72]), 0x12204406809),
((.up 8 [6, 16, 72]), 0x1220840880d),
((.up 8 [6, 24, 72]), 0x1220c40880d),
((.up 8 [6, 40, 72]), 0x1221440880d),
((.up 8 [4, 16, 72]), 0x12208408809),
((.up 8 [4, 24, 72]), 0x1220c408809),
((.up 8 [4, 40, 72]), 0x12214408809),
((.up 8 [16, 24, 72]), 0x1220c410811),
((.up 8 [16, 40, 72]), 0x12214410811),
((.up 8 [24, 40, 72]), 0x12214418811),
((.low 8 [7, 6, 4, 16, 24, 40]), 0x2201401802002203806008),
((.cycle [8, 16, 72, 80]), 0x14224410811),
((.cycle [8, 24, 72, 88]), 0x16224418811)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows1OK : C6Projection.checkRows cut rows1 = true := by decide +kernel
private def rows2 : List C6Projection.Row := [((.cycle [8, 40, 72, 104]), 0x1a224428811),
((.up 9 [13, 1, 25]), 0x6606c09803),
((.up 10 [12, 14, 42]), 0x740c815),
((.up 10 [12, 2, 26]), 0x6a0640a805),
((.up 10 [12, 2, 42]), 0x640a805),
((.up 10 [12, 26, 42]), 0xd40c815),
((.up 10 [12, 42, 74]), 0x2540c815),
((.up 10 [14, 26, 42]), 0xd40e815),
((.up 10 [26, 42, 74]), 0x2541a815),
((.cycle [10, 12, 42, 44]), 0x1640c815),
((.up 11 [12, 15, 3]), 0x3e0640b807),
((.up 11 [12, 15, 27]), 0x6e07c0c817),
((.up 11 [12, 15, 43]), 0xae07c0c817),
((.up 11 [12, 15, 75]), 0x12e07c0c817),
((.up 11 [12, 3, 27]), 0x6e0640b807),
((.up 11 [12, 3, 43]), 0xae0640b807),
((.up 11 [12, 3, 75]), 0x12e0640b807),
((.up 11 [12, 27, 43]), 0xae0dc0c817),
((.up 11 [12, 27, 75]), 0x12e0dc0c817),
((.up 11 [12, 43, 75]), 0x12e15c0c817),
((.low 11 [9, 15, 3, 27, 43, 75]), 0x22c2582b03603c05c09006),
((.cycle [11, 12, 27, 28]), 0x720dc0c817),
((.endpt 10 0), 0x8b903),
((.up 12 [11, 10, 28]), 0x720640b815),
((.low 12 [10, 16, 4, 28, 44, 76]), 0x4602c0380400640a008),
((.low 12 [11, 16, 4, 28, 44, 76]), 0x4602c0380400640b008),
((.low 12 [11, 10, 4, 28, 44, 76]), 0x4602c0380320580a008),
((.low 12 [11, 10, 16, 28, 44, 76]), 0x4602c0380400640b014),
((.low 12 [11, 10, 16, 4, 44, 76]), 0x4602c0200320580a008),
((.low 12 [11, 10, 16, 4, 28, 76]), 0x4601c0200320580a008),
((.cycle [12, 28, 44, 60]), 0xf21641c819),
((.endpt 11 1), 0x8c905)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows2OK : C6Projection.checkRows cut rows2 = true := by decide +kernel
private def rows3 : List C6Projection.Row := [((.endpt 11 7), 0x8c911),
((.up 13 [14, 15, 77]), 0x13607c0e81b),
((.up 13 [14, 29, 77]), 0x1360ec0e81b),
((.up 13 [15, 29, 77]), 0x1360ec0f81b),
((.low 13 [14, 15, 9, 5, 29, 45]), 0x2341681d01e03806c0900a),
((.cycle [13, 14, 77, 78]), 0x13a26c0e81b),
((.cycle [13, 15, 77, 79]), 0x13e26c0f81b),
((.cycle [13, 29, 77, 93]), 0x17626c1d81b),
((.cycle [13, 45, 77, 109]), 0x1b626c2d81b),
((.endpt 12 0), 0x8d903),
((.endpt 12 6), 0x8d90f),
((.endpt 12 10), 0x8d917),
((.up 14 [13, 10, 6]), 0x3a06c0a80d),
((.up 14 [13, 6, 30]), 0x7a0740d80d),
((.low 14 [16, 10, 6, 30, 46, 78]), 0x2382702e03c0400740a00c),
((.up 15 [13, 11, 7]), 0x3e06c0b80f),
((.up 15 [13, 11, 31]), 0x7e07c0d817),
((.low 15 [16, 11, 7, 31, 47, 79]), 0x23c2782f03e04007c0b00e),
((.endpt 14 11), 0x8f919),
((.up 16 [15, 12, 8]), 0x4207c0c811),
((.up 16 [14, 12, 8]), 0x420740c811),
((.up 16 [12, 8, 32]), 0x820840c811),
((.up 16 [12, 8, 48]), 0xc20840c811),
((.up 16 [8, 32, 48]), 0xc210410811),
((.up 17 [19, 1, 49]), 0xc609c11803),
((.up 17 [25, 1, 49]), 0xc60cc11803),
((.up 18 [20, 22, 26]), 0x6a0b414825),
((.up 18 [20, 22, 2]), 0x5a0a412805),
((.up 18 [20, 22, 50]), 0xca0b414825),
((.up 18 [20, 22, 82]), 0x14a0b414825),
((.up 18 [20, 26, 2]), 0x6a0a412805),
((.up 18 [20, 26, 50]), 0xca0d414825)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows3OK : C6Projection.checkRows cut rows3 = true := by decide +kernel
private def rows4 : List C6Projection.Row := [((.up 18 [20, 26, 82]), 0x14a0d414825),
((.up 18 [22, 26, 2]), 0x6a0b412805),
((.up 18 [22, 26, 50]), 0xca0d416825),
((.up 18 [22, 26, 82]), 0x14a0d416825),
((.up 18 [22, 2, 50]), 0xca0b412805),
((.up 18 [22, 2, 82]), 0x14a0b412805),
((.low 18 [17, 22, 26, 2, 50, 82]), 0x2482903203405809411004),
((.low 18 [17, 20, 22, 2, 50, 82]), 0x2482903202c05009411004),
((.cycle [18, 20, 26, 28]), 0x720d414825),
((.endpt 17 0), 0x92903),
((.endpt 17 5), 0x9290d),
((.up 19 [20, 23, 27]), 0x6e0bc14827),
((.up 19 [20, 23, 3]), 0x5e0a413807),
((.up 19 [20, 23, 51]), 0xce0bc14827),
((.up 19 [20, 23, 83]), 0x14e0bc14827),
((.up 19 [20, 27, 3]), 0x6e0a413807),
((.up 19 [20, 27, 51]), 0xce0dc14827),
((.up 19 [20, 27, 83]), 0x14e0dc14827),
((.up 19 [20, 3, 51]), 0xce0a413807),
((.up 19 [23, 27, 3]), 0x6e0bc13807),
((.up 19 [23, 27, 51]), 0xce0dc17827),
((.up 19 [23, 27, 83]), 0x14e0dc17827),
((.up 19 [23, 3, 51]), 0xce0bc13807),
((.low 19 [17, 23, 27, 3, 51, 83]), 0x24c2983303605c09c11006),
((.low 19 [20, 17, 27, 3, 51, 83]), 0x24c2983303605009c11006),
((.low 19 [20, 17, 23, 27, 51, 83]), 0x24c2983303605c0a013822),
((.endpt 18 0), 0x93903),
((.up 20 [19, 18, 52]), 0xd20a413825),
((.up 20 [19, 28, 52]), 0xd20e414827),
((.up 20 [18, 28, 52]), 0xd20e414825),
((.up 20 [28, 52, 84]), 0x1521a41c829),
((.low 20 [18, 24, 28, 4, 52, 84]), 0x2502a0340380600a412008)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows4OK : C6Projection.checkRows cut rows4 = true := by decide +kernel
private def rows5 : List C6Projection.Row := [((.low 20 [19, 24, 28, 4, 52, 84]), 0x2502a0340380600a413008),
((.low 20 [19, 18, 24, 4, 52, 84]), 0x2502a03403005209812008),
((.low 20 [19, 18, 24, 28, 4, 84]), 0x2502a01c03005209812008),
((.cycle [20, 28, 52, 60]), 0xf21a41c829),
((.endpt 19 11), 0x94919),
((.up 21 [22, 23, 29]), 0x760bc1682b),
((.up 21 [22, 23, 53]), 0xd60bc1682b),
((.up 21 [22, 23, 85]), 0x1560bc1682b),
((.up 21 [22, 29, 53]), 0xd60ec1682b),
((.up 22 [21, 18, 54]), 0xda0b415825),
((.up 22 [21, 30, 6]), 0x7a0b41580d),
((.up 22 [21, 30, 54]), 0xda0f41682b),
((.up 22 [21, 6, 54]), 0xda0b41580d),
((.up 22 [18, 30, 54]), 0xda0f416825),
((.up 22 [30, 6, 54]), 0xda0f41680d),
((.up 22 [30, 54, 86]), 0x15a1b41e82d),
((.low 22 [24, 18, 30, 6, 54, 86]), 0x2582b03603c0600b41200c),
((.low 22 [21, 18, 30, 6, 54, 86]), 0x2582b03603c05a0a81200c),
((.low 22 [21, 24, 30, 6, 54, 86]), 0x2582b03603c0600b41500c),
((.low 22 [21, 24, 18, 6, 54, 86]), 0x2582b03603005a0a81200c),
((.low 22 [21, 24, 18, 30, 54, 86]), 0x2582b03603c0600b415024),
((.cycle [22, 30, 54, 62]), 0xfa1b41e82d),
((.endpt 21 7), 0x96911),
((.endpt 21 11), 0x96919),
((.endpt 21 19), 0x96929),
((.up 23 [21, 31, 55]), 0xde0fc1782b),
((.up 23 [21, 7, 55]), 0xde0bc1580f),
((.up 23 [21, 7, 87]), 0x15e0bc1580f),
((.up 23 [19, 31, 55]), 0xde0fc17827),
((.low 23 [24, 19, 31, 7, 55, 87]), 0x25c2b83703e0600bc1300e),
((.low 23 [24, 21, 31, 7, 55, 87]), 0x25c2b83703e0600bc1500e),
((.low 23 [24, 21, 19, 7, 55, 87]), 0x25c2b83703005e0a81300e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows5OK : C6Projection.checkRows cut rows5 = true := by decide +kernel
private def rows6 : List C6Projection.Row := [((.low 23 [24, 21, 19, 31, 55, 87]), 0x25c2b83703e0600bc15026),
((.low 23 [24, 21, 19, 31, 7, 87]), 0x25c2b81f03005e0a81300e),
((.cycle [23, 31, 55, 63]), 0x1bc1f82f),
((.endpt 22 11), 0x97919),
((.endpt 22 14), 0x9791f),
((.endpt 22 19), 0x97929),
((.endpt 22 21), 0x9792d),
((.up 24 [23, 22, 8]), 0x620bc16811),
((.up 24 [23, 20, 8]), 0x620bc14811),
((.up 24 [23, 32, 8]), 0x820c417811),
((.up 24 [23, 8, 56]), 0xe20c417811),
((.up 24 [22, 20, 8]), 0x620b414811),
((.up 24 [22, 32, 8]), 0x820c416811),
((.up 24 [22, 8, 56]), 0xe20c416811),
((.up 24 [20, 32, 8]), 0x820c414811),
((.up 24 [20, 8, 56]), 0xe20c414811),
((.up 24 [32, 8, 56]), 0xe210418811),
((.up 25 [26, 27, 57]), 0xe60dc1a833),
((.up 25 [26, 29, 89]), 0x1660ec1a833),
((.low 25 [26, 29, 17, 9, 57, 89]), 0x2642c83903a0680cc11012),
((.endpt 24 0), 0x99903),
((.up 26 [30, 18, 90]), 0x16a0f41a825),
((.up 26 [18, 10, 58]), 0xea0d412815),
((.low 26 [28, 30, 18, 10, 58, 90]), 0x2682d03a03c0700d412014),
((.low 26 [25, 30, 18, 10, 58, 90]), 0x2682d03a03c06a0c812014),
((.low 26 [25, 28, 18, 10, 58, 90]), 0x2682d03a03806a0c812014),
((.low 26 [25, 28, 30, 10, 58, 90]), 0x2682d03a03c0700d419014),
((.low 26 [25, 28, 30, 18, 58, 90]), 0x2682d03a03c0700d419024),
((.endpt 25 11), 0x9a919),
((.endpt 25 19), 0x9a929),
((.endpt 25 21), 0x9a92d),
((.up 27 [28, 59, 91]), 0x16e1dc1c837)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows6OK : C6Projection.checkRows cut rows6 = true := by decide +kernel
private def rows7 : List C6Projection.Row := [((.up 27 [25, 31, 11]), 0x7e0dc19817),
((.up 27 [25, 19, 11]), 0x6e0cc13817),
((.up 27 [25, 11, 59]), 0xee0dc19817),
((.up 27 [31, 19, 11]), 0x7e0dc13817),
((.up 27 [31, 11, 59]), 0xee0fc1b817),
((.up 27 [19, 11, 59]), 0xee0dc13817),
((.up 27 [19, 11, 91]), 0x16e0dc13817),
((.up 27 [11, 59, 91]), 0x16e1dc1b817),
((.low 27 [28, 31, 19, 11, 59, 91]), 0x26c2d83b03e0700dc13016),
((.low 27 [28, 25, 31, 11, 59, 91]), 0x26c2d83b03e0700dc19016),
((.cycle [27, 28, 31, 32]), 0x820fc1c837),
((.cycle [27, 28, 59, 60]), 0xf21dc1c837),
((.endpt 26 11), 0x9b919),
((.endpt 26 19), 0x9b929),
((.endpt 26 22), 0x9b92f),
((.up 28 [27, 26, 32]), 0x820e41b835),
((.up 28 [27, 26, 12]), 0x720dc1a819),
((.up 28 [27, 26, 60]), 0xf20e41b835),
((.up 28 [27, 26, 92]), 0x1720e41b835),
((.up 28 [27, 32, 20]), 0x820e41b829),
((.up 28 [27, 32, 12]), 0x820e41b819),
((.up 28 [27, 32, 60]), 0xf21041c837),
((.up 28 [27, 20, 12]), 0x720dc14819),
((.up 28 [27, 20, 60]), 0xf20e41b829),
((.up 28 [27, 20, 92]), 0x1720e41b829),
((.up 28 [27, 12, 60]), 0xf20e41b819),
((.up 28 [27, 12, 92]), 0x1720e41b819),
((.up 28 [27, 60, 92]), 0x1721e41c837),
((.up 28 [26, 32, 20]), 0x820e41a829),
((.up 28 [26, 32, 12]), 0x820e41a819),
((.up 28 [26, 32, 60]), 0xf21041c835),
((.up 28 [26, 20, 12]), 0x720d414819)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows7OK : C6Projection.checkRows cut rows7 = true := by decide +kernel
private def rows8 : List C6Projection.Row := [((.up 28 [26, 20, 60]), 0xf20e41a829),
((.up 28 [26, 12, 60]), 0xf20e41a819),
((.up 28 [32, 20, 12]), 0x820e414819),
((.up 28 [32, 20, 60]), 0xf21041c829),
((.up 28 [32, 20, 92]), 0x1721041c829),
((.up 28 [32, 12, 60]), 0xf21041c819),
((.up 28 [32, 12, 92]), 0x1721041c819),
((.up 28 [20, 12, 60]), 0xf20e414819),
((.up 28 [12, 60, 92]), 0x1721e41c819),
((.low 28 [27, 26, 32, 20, 60, 92]), 0x2702e03c0400720d81a028),
((.cycle [28, 32, 92, 96]), 0x1822e420839),
((.up 29 [30, 25, 13]), 0x7a0ec1981b),
((.up 29 [30, 21, 13]), 0x7a0ec1581b),
((.up 29 [30, 13, 61]), 0xf60f41d81b),
((.up 29 [31, 25, 13]), 0x7e0ec1981b),
((.up 29 [31, 13, 61]), 0xf60fc1d81b),
((.up 29 [25, 21, 13]), 0x760cc1581b),
((.up 29 [25, 13, 61]), 0xf60ec1981b),
((.up 29 [21, 13, 61]), 0xf60ec1581b),
((.up 30 [29, 32, 22]), 0x820f41d82d),
((.up 30 [29, 32, 62]), 0xfa1041e83b),
((.up 30 [29, 26, 62]), 0xfa0f41d835),
((.up 30 [29, 22, 62]), 0xfa0f41d82d),
((.up 30 [32, 26, 22]), 0x820f41a82d),
((.up 30 [32, 26, 14]), 0x820f41a81d),
((.up 30 [32, 26, 62]), 0xfa1041e835),
((.up 30 [32, 26, 94]), 0x17a1041e835),
((.up 30 [32, 22, 14]), 0x820f41681d),
((.up 30 [32, 22, 62]), 0xfa1041e82d),
((.up 30 [32, 22, 94]), 0x17a1041e82d),
((.up 30 [32, 14, 62]), 0xfa1041e81d),
((.up 30 [32, 62, 94]), 0x17a1f42083d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows8OK : C6Projection.checkRows cut rows8 = true := by decide +kernel
private def rows9 : List C6Projection.Row := [((.up 30 [26, 22, 62]), 0xfa0f41a82d),
((.up 30 [26, 22, 94]), 0x17a0f41a82d),
((.up 30 [26, 14, 62]), 0xfa0f41a81d),
((.up 30 [26, 62, 94]), 0x17a1f41e835),
((.up 30 [22, 14, 62]), 0xfa0f41681d),
((.up 30 [22, 62, 94]), 0x17a1f41e82d),
((.low 30 [29, 26, 22, 14, 62, 94]), 0x2782f03e03d0740d01601c),
((.low 30 [29, 32, 26, 14, 62, 94]), 0x2782f03e04007a0e81a01c),
((.low 30 [29, 32, 26, 22, 14, 94]), 0x2782f02003d0740d01601c),
((.cycle [30, 32, 94, 96]), 0x1822f42083d),
((.endpt 29 0), 0x9e903),
((.endpt 29 12), 0x9e91b),
((.up 31 [32, 29, 27]), 0x820fc1d837),
((.up 31 [32, 29, 23]), 0x820fc1d82f),
((.up 31 [32, 29, 63]), 0x1041f83b),
((.up 31 [32, 27, 23]), 0x820fc1b82f),
((.up 31 [32, 27, 15]), 0x820fc1b81f),
((.up 31 [32, 27, 63]), 0x1041f837),
((.up 31 [32, 27, 95]), 0x17e1041f837),
((.up 31 [32, 23, 63]), 0x1041f82f),
((.up 31 [32, 15, 63]), 0x1041f81f),
((.up 31 [32, 63, 95]), 0x2fc2083f),
((.up 31 [29, 27, 63]), 0xfc1d837),
((.up 31 [29, 23, 63]), 0xfc1d82f),
((.up 31 [27, 23, 63]), 0xfc1b82f),
((.up 31 [27, 15, 63]), 0xfc1b81f),
((.up 31 [23, 15, 63]), 0xfc1781f),
((.up 31 [23, 63, 95]), 0x2fc1f82f),
((.low 31 [32, 29, 27, 23, 15, 95]), 0x27c2f82003f0740d81701e),
((.cycle [31, 32, 95, 96]), 0x1822fc2083f),
((.endpt 30 12), 0x9f91b),
((.up 32 [31, 30, 28]), 0x820fc1e839)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows9OK : C6Projection.checkRows cut rows9 = true := by decide +kernel
private def rows10 : List C6Projection.Row := [((.up 32 [31, 30, 96]), 0x1821041f83d),
((.up 32 [31, 28, 96]), 0x1821041f839),
((.up 32 [31, 16, 96]), 0x1821041f821),
((.up 32 [30, 28, 24]), 0x820f41c831),
((.up 32 [30, 28, 96]), 0x1821041e839),
((.up 32 [30, 24, 96]), 0x1821041e831),
((.up 32 [28, 24, 96]), 0x1821041c831),
((.low 32 [30, 28, 24, 16, 64, 96]), 0x500600410780e018020),
((.low 32 [31, 28, 24, 16, 64, 96]), 0x5006004107c0e018020),
((.low 32 [31, 30, 24, 16, 64, 96]), 0x5006004107c0f018020),
((.low 32 [31, 30, 28, 16, 64, 96]), 0x5006004107c0f01c020),
((.low 32 [31, 30, 28, 24, 64, 96]), 0x5006004107c0f01c030),
((.low 32 [31, 30, 28, 24, 16, 64]), 0x5002083e0780e018020),
((.endpt 31 7), 0xa0911),
((.endpt 31 11), 0xa0919),
((.endpt 31 19), 0xa0929),
((.endpt 31 21), 0xa092d),
((.endpt 31 22), 0xa092f),
((.up 34 [36, 38, 42]), 0x13424845),
((.up 34 [36, 42, 50]), 0x19424845),
((.up 34 [36, 42, 2]), 0x12422805),
((.up 34 [38, 42, 50]), 0x19426845),
((.up 34 [38, 42, 2]), 0x13422805),
((.up 34 [42, 50, 2]), 0x19422805),
((.cycle [34, 38, 42, 46]), 0x17426845),
((.up 35 [36, 39, 43]), 0xae13c24847),
((.up 35 [36, 39, 51]), 0xce13c24847),
((.up 35 [36, 39, 3]), 0x9e12423807),
((.up 35 [36, 43, 51]), 0xce15c24847),
((.up 35 [36, 43, 3]), 0xae12423807),
((.up 35 [39, 43, 51]), 0xce15c27847),
((.up 35 [39, 43, 3]), 0xae13c23807)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows10OK : C6Projection.checkRows cut rows10 = true := by decide +kernel
private def rows11 : List C6Projection.Row := [((.low 35 [36, 33, 39, 51, 3, 99]), 0x28c3183304e09011c21006),
((.endpt 34 0), 0xa3903),
((.up 36 [35, 52, 100]), 0x1921a424847),
((.up 36 [34, 52, 100]), 0x1921a424845),
((.low 36 [34, 40, 44, 52, 4, 100]), 0x290320340580a012422008),
((.low 36 [35, 40, 44, 52, 4, 100]), 0x290320340580a012423008),
((.low 36 [35, 34, 44, 52, 4, 100]), 0x2903203405809211822008),
((.low 36 [35, 34, 40, 44, 4, 100]), 0x2903202c05009211822008),
((.low 36 [35, 34, 40, 44, 52, 100]), 0x290320340580a012423044),
((.low 36 [35, 34, 40, 44, 52, 4]), 0x2901a02c05009211822008),
((.endpt 35 1), 0xa4905),
((.endpt 35 7), 0xa4911),
((.endpt 35 11), 0xa4919),
((.endpt 35 19), 0xa4929),
((.endpt 35 21), 0xa492d),
((.endpt 35 22), 0xa492f),
((.endpt 35 31), 0xa4941),
((.up 37 [38, 39, 45]), 0xb613c2684b),
((.up 37 [38, 39, 53]), 0xd613c2684b),
((.up 37 [38, 45, 53]), 0xd616c2684b),
((.up 37 [39, 45, 53]), 0xd616c2784b),
((.low 37 [39, 33, 45, 53, 5, 101]), 0x2943283505a09c12c2100a),
((.low 37 [38, 33, 45, 53, 5, 101]), 0x2943283505a09812c2100a),
((.endpt 36 0), 0xa5903),
((.endpt 36 12), 0xa591b),
((.up 38 [37, 34, 54]), 0xda13425845),
((.up 38 [37, 46, 54]), 0xda1742684b),
((.up 38 [37, 54, 6]), 0xda1342580d),
((.up 38 [46, 54, 6]), 0xda1742680d),
((.low 38 [40, 34, 46, 54, 6, 102]), 0x2983303605c0a01342200c),
((.low 38 [37, 34, 46, 54, 6, 102]), 0x2983303605c09a1282200c),
((.low 38 [37, 40, 46, 54, 6, 102]), 0x2983303605c0a01342500c)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows11OK : C6Projection.checkRows cut rows11 = true := by decide +kernel
private def rows12 : List C6Projection.Row := [((.low 38 [37, 40, 34, 54, 6, 102]), 0x2983303605009a1282200c),
((.low 38 [37, 40, 34, 46, 6, 102]), 0x2983302e05009a1282200c),
((.low 38 [37, 40, 34, 46, 54, 102]), 0x2983303605c0a013425044),
((.endpt 37 1), 0xa6905),
((.endpt 37 7), 0xa6911),
((.endpt 37 11), 0xa6919),
((.endpt 37 19), 0xa6929),
((.endpt 37 21), 0xa692d),
((.endpt 37 25), 0xa6935),
((.endpt 37 31), 0xa6941),
((.endpt 37 35), 0xa6949),
((.up 39 [37, 35, 55]), 0xde13c25847),
((.up 39 [37, 35, 7]), 0x9e12c2380f),
((.up 39 [37, 47, 7]), 0xbe13c2580f),
((.up 39 [35, 47, 55]), 0xde17c27847),
((.up 39 [35, 47, 7]), 0xbe13c2380f),
((.up 39 [35, 55, 7]), 0xde13c2380f),
((.up 39 [35, 7, 103]), 0x19e13c2380f),
((.up 39 [47, 55, 7]), 0xde17c2780f),
((.low 39 [40, 35, 47, 55, 7, 103]), 0x29c3383705e0a013c2300e),
((.low 39 [40, 37, 47, 55, 7, 103]), 0x29c3383705e0a013c2500e),
((.low 39 [40, 37, 35, 55, 7, 103]), 0x29c3383705009e1282300e),
((.low 39 [40, 37, 35, 47, 7, 103]), 0x29c3382f05009e1282300e),
((.low 39 [40, 37, 35, 47, 55, 103]), 0x29c3383705e0a013c25046),
((.low 39 [40, 37, 35, 47, 55, 7]), 0x29c1b82f05009e1282300e),
((.endpt 38 2), 0xa7907),
((.endpt 38 7), 0xa7911),
((.endpt 38 11), 0xa7919),
((.endpt 38 35), 0xa7949),
((.endpt 38 37), 0xa794d),
((.up 40 [39, 38, 8]), 0xa213c26811),
((.up 40 [39, 36, 8]), 0xa213c24811)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows12OK : C6Projection.checkRows cut rows12 = true := by decide +kernel
private def rows13 : List C6Projection.Row := [((.up 40 [39, 48, 8]), 0xc214427811),
((.up 40 [39, 56, 8]), 0xe214427811),
((.up 40 [38, 36, 8]), 0xa213424811),
((.up 40 [38, 48, 8]), 0xc214426811),
((.up 40 [38, 56, 8]), 0xe214426811),
((.up 40 [36, 48, 8]), 0xc214424811),
((.up 40 [36, 56, 8]), 0xe214424811),
((.up 40 [48, 56, 8]), 0xe218428811),
((.up 41 [42, 43, 45]), 0x16c2b853),
((.up 41 [42, 43, 57]), 0x1cc2b853),
((.low 41 [43, 45, 33, 57, 9, 105]), 0x2a43483905a0ac14c21012),
((.endpt 40 0), 0xa9903),
((.up 42 [41, 46, 58]), 0x1d42e853),
((.up 42 [41, 46, 10]), 0x17429815),
((.up 42 [41, 34, 58]), 0x1d429845),
((.up 42 [41, 34, 10]), 0x14c22815),
((.up 42 [41, 58, 10]), 0x1d429815),
((.up 42 [41, 58, 106]), 0x3543a853),
((.up 42 [46, 34, 58]), 0x1d42e845),
((.up 42 [46, 34, 10]), 0x17422815),
((.up 42 [46, 58, 10]), 0x1d42e815),
((.up 42 [46, 58, 106]), 0x3543a85d),
((.up 42 [34, 58, 10]), 0x1d422815),
((.up 42 [34, 58, 106]), 0x3543a845),
((.up 42 [34, 10, 106]), 0x35422815),
((.low 42 [44, 46, 34, 58, 10, 106]), 0x5506a0740b816022014),
((.low 42 [41, 44, 34, 58, 10, 106]), 0x5506a0740b014822014),
((.low 42 [41, 44, 46, 58, 10, 106]), 0x5506a0740b816029014),
((.low 42 [41, 44, 46, 34, 10, 106]), 0x5506a05c0b014822014),
((.low 42 [41, 44, 46, 34, 58, 106]), 0x5506a0740b816029044),
((.low 42 [41, 44, 46, 34, 58, 10]), 0x5503a05c0b014822014),
((.cycle [42, 44, 46, 48]), 0x1842e859)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows13OK : C6Projection.checkRows cut rows13 = true := by decide +kernel
private def rows14 : List C6Projection.Row := [((.cycle [42, 46, 58, 62]), 0x1f43a85d),
((.endpt 41 11), 0xaa919),
((.endpt 41 35), 0xaa949),
((.endpt 41 37), 0xaa94d),
((.endpt 41 38), 0xaa94f),
((.up 43 [41, 35, 59]), 0xee15c29847),
((.up 43 [41, 59, 11]), 0xee15c29817),
((.up 43 [41, 11, 107]), 0x1ae15c29817),
((.up 43 [47, 35, 59]), 0xee17c2b847),
((.up 43 [47, 35, 11]), 0xbe15c23817),
((.up 43 [47, 59, 11]), 0xee17c2b817),
((.up 43 [35, 59, 11]), 0xee15c23817),
((.up 43 [59, 11, 107]), 0x1ae1dc2b817),
((.low 43 [44, 47, 35, 59, 11, 107]), 0x2ac3583b05e0b015c23016),
((.low 43 [44, 41, 35, 59, 11, 107]), 0x2ac3583b0580ae14823016),
((.low 43 [44, 41, 47, 59, 11, 107]), 0x2ac3583b05e0b015c29016),
((.low 43 [44, 41, 47, 35, 11, 107]), 0x2ac3582f0580ae14823016),
((.low 43 [44, 41, 47, 35, 59, 107]), 0x2ac3583b05e0b015c29046),
((.cycle [43, 47, 59, 63]), 0x1dc2f857),
((.endpt 42 11), 0xab919),
((.endpt 42 21), 0xab92d),
((.endpt 42 22), 0xab92f),
((.endpt 42 35), 0xab949),
((.up 44 [43, 42, 48]), 0x1842c857),
((.up 44 [43, 42, 36]), 0x1642b849),
((.up 44 [43, 42, 60]), 0x1e42c857),
((.up 44 [43, 42, 12]), 0x1642b819),
((.up 44 [43, 42, 108]), 0x3642c857),
((.up 44 [43, 48, 12]), 0xc21642b819),
((.up 44 [43, 36, 12]), 0xb215c24819),
((.up 44 [43, 60, 12]), 0xf21642b819),
((.up 44 [42, 48, 36]), 0x1842c849)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows14OK : C6Projection.checkRows cut rows14 = true := by decide +kernel
private def rows15 : List C6Projection.Row := [((.up 44 [42, 48, 60]), 0x1e430859),
((.up 44 [42, 48, 12]), 0x1842c819),
((.up 44 [42, 48, 108]), 0x36430859),
((.up 44 [42, 36, 60]), 0x1e42c849),
((.up 44 [42, 36, 12]), 0x16424819),
((.up 44 [42, 36, 108]), 0x3642c849),
((.up 44 [42, 60, 12]), 0x1e42c819),
((.up 44 [42, 60, 108]), 0x3643c859),
((.up 44 [42, 12, 108]), 0x3642c819),
((.up 44 [48, 60, 12]), 0xf21842c819),
((.up 45 [47, 61, 13]), 0xf617c2d81b),
((.up 45 [41, 37, 13]), 0xb614c2581b),
((.up 45 [41, 61, 13]), 0xf616c2981b),
((.up 45 [37, 61, 13]), 0xf616c2581b),
((.low 45 [46, 47, 41, 37, 61, 109]), 0x2b43683d05e0b816c2904a),
((.endpt 44 37), 0xad94d),
((.up 46 [45, 42, 38]), 0x1742d84d),
((.up 46 [45, 42, 62]), 0x1f42e85b),
((.up 46 [45, 38, 62]), 0xfa1742d84d),
((.up 46 [48, 42, 38]), 0x1842e84d),
((.up 46 [48, 42, 62]), 0x1f43085d),
((.up 46 [48, 42, 110]), 0x3743085d),
((.up 46 [48, 38, 62]), 0xfa1842e84d),
((.up 46 [42, 38, 62]), 0x1f42e84d),
((.up 46 [42, 38, 14]), 0x1742681d),
((.up 46 [42, 38, 110]), 0x3742e84d),
((.up 46 [42, 62, 14]), 0x1f42e81d),
((.up 46 [42, 62, 110]), 0x3743e85d),
((.up 47 [48, 45, 43]), 0xc217c2d857),
((.up 47 [48, 45, 63]), 0x1842f85b),
((.up 47 [48, 43, 39]), 0xc217c2b84f),
((.up 47 [48, 43, 63]), 0x1842f857)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows15OK : C6Projection.checkRows cut rows15 = true := by decide +kernel
private def rows16 : List C6Projection.Row := [((.up 47 [48, 43, 15]), 0xc217c2b81f),
((.up 47 [48, 39, 63]), 0x1842f84f),
((.up 47 [48, 39, 15]), 0xc217c2781f),
((.up 47 [48, 39, 111]), 0x1be1842f84f),
((.up 47 [48, 63, 15]), 0x1842f81f),
((.up 47 [48, 63, 111]), 0x37c3085f),
((.up 47 [45, 43, 39]), 0xbe16c2b84f),
((.up 47 [45, 43, 63]), 0x17c2d857),
((.up 47 [43, 39, 63]), 0x17c2b84f),
((.up 47 [43, 39, 111]), 0x1be17c2b84f),
((.up 47 [43, 63, 15]), 0x17c2b81f),
((.up 47 [43, 63, 111]), 0x37c2f857),
((.up 47 [39, 63, 15]), 0x17c2781f),
((.up 47 [39, 63, 111]), 0x37c2f84f),
((.cycle [47, 48, 111, 112]), 0x1c237c3085f),
((.cycle [47, 63, 111, 127]), 0x3fc6f85f),
((.low 48 [46, 44, 40, 64, 16, 112]), 0x580700610b816028020),
((.low 48 [47, 44, 40, 64, 16, 112]), 0x580700610bc16028020),
((.low 48 [47, 46, 40, 64, 16, 112]), 0x580700610bc17028020),
((.low 48 [47, 46, 44, 64, 16, 112]), 0x580700610bc1702c020),
((.low 48 [47, 46, 44, 40, 16, 112]), 0x2c03803085e0b816028020),
((.low 48 [47, 46, 44, 40, 64, 112]), 0x580700610bc1702c050),
((.low 48 [47, 46, 44, 40, 64, 16]), 0x5803085e0b816028020),
((.endpt 47 1), 0xb0905),
((.endpt 47 7), 0xb0911),
((.endpt 47 11), 0xb0919),
((.endpt 47 13), 0xb091d),
((.endpt 47 14), 0xb091f),
((.endpt 47 19), 0xb0929),
((.endpt 47 21), 0xb092d),
((.endpt 47 22), 0xb092f),
((.endpt 47 25), 0xb0935)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows16OK : C6Projection.checkRows cut rows16 = true := by decide +kernel
private def rows17 : List C6Projection.Row := [((.endpt 47 31), 0xb0941),
((.endpt 47 35), 0xb0949),
((.endpt 47 37), 0xb094d),
((.endpt 47 38), 0xb094f),
((.endpt 47 41), 0xb0955),
((.endpt 47 42), 0xb0957),
((.endpt 47 44), 0xb095b),
((.up 49 [50, 51, 113]), 0x1c619c32863),
((.up 49 [50, 53, 113]), 0x1c61ac32863),
((.up 49 [50, 57, 113]), 0x1c61cc32863),
((.up 49 [51, 57, 113]), 0x1c61cc33863),
((.low 49 [50, 51, 53, 57, 33, 17]), 0x2c41c8350660c818c21022),
((.endpt 48 0), 0xb1903),
((.endpt 48 5), 0xb190d),
((.endpt 48 12), 0xb191b),
((.endpt 48 18), 0xb1927),
((.endpt 48 27), 0xb1939),
((.endpt 48 29), 0xb193d),
((.endpt 48 36), 0xb194b),
((.endpt 48 40), 0xb1953),
((.up 50 [49, 52, 54]), 0xda1a432863),
((.up 50 [49, 52, 58]), 0xea1a432863),
((.up 50 [49, 52, 34]), 0xd219431845),
((.up 50 [49, 52, 18]), 0xd219431825),
((.up 50 [49, 54, 18]), 0xda19431825),
((.up 50 [49, 34, 18]), 0xca18c22825),
((.low 50 [52, 54, 58, 34, 18, 114]), 0x2c83903a06c0d019422024),
((.up 51 [52, 49, 55]), 0xde1a433863),
((.up 51 [52, 49, 59]), 0xee1a433863),
((.up 51 [52, 49, 35]), 0xd219c31847),
((.up 51 [52, 49, 19]), 0xd219c31827),
((.up 51 [49, 55, 59]), 0xee1bc33863)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows17OK : C6Projection.checkRows cut rows17 = true := by decide +kernel
private def rows18 : List C6Projection.Row := [((.up 51 [49, 55, 35]), 0xde19c31847),
((.up 51 [49, 59, 35]), 0xee19c31847),
((.up 51 [49, 59, 19]), 0xee19c31827),
((.low 51 [52, 55, 59, 35, 19, 115]), 0x2cc3983b06e0d019c23026),
((.endpt 50 35), 0xb3949),
((.up 52 [51, 56, 36]), 0xe21a433849),
((.up 52 [51, 56, 20]), 0xe21a433829),
((.up 52 [51, 60, 36]), 0xf21a433849),
((.up 52 [51, 60, 20]), 0xf21a433829),
((.up 52 [51, 36, 20]), 0xd219c24829),
((.up 52 [50, 56, 60]), 0xf21c434865),
((.up 52 [50, 56, 36]), 0xe21a432849),
((.up 52 [50, 56, 20]), 0xe21a432829),
((.up 52 [50, 60, 36]), 0xf21a432849),
((.up 52 [50, 60, 20]), 0xf21a432829),
((.up 52 [50, 36, 20]), 0xd219424829),
((.up 52 [56, 60, 36]), 0xf21c434849),
((.up 52 [56, 60, 20]), 0xf21c434829),
((.up 52 [56, 60, 116]), 0x1d21e438869),
((.up 52 [56, 36, 20]), 0xe21a424829),
((.up 52 [56, 36, 116]), 0x1d21c434849),
((.up 52 [56, 20, 116]), 0x1d21c434829),
((.up 52 [60, 36, 20]), 0xf21a424829),
((.up 52 [60, 36, 116]), 0x1d21e434849),
((.up 52 [60, 20, 116]), 0x1d21e434829),
((.up 52 [36, 20, 116]), 0x1d21a424829),
((.low 52 [51, 50, 60, 36, 20, 116]), 0x2d03a03c0690cc19024028),
((.low 52 [51, 50, 56, 60, 20, 116]), 0x2d03a03c0700d219832028),
((.low 52 [51, 50, 56, 60, 36, 116]), 0x2d03a03c0700d219832048),
((.cycle [52, 56, 116, 120]), 0x1e23a438869),
((.endpt 51 0), 0xb4903),
((.endpt 51 48), 0xb4963)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows18OK : C6Projection.checkRows cut rows18 = true := by decide +kernel
private def rows19 : List C6Projection.Row := [((.up 53 [54, 55, 49]), 0xde1b435863),
((.up 53 [54, 49, 61]), 0xf61b435863),
((.up 53 [55, 49, 61]), 0xf61bc35863),
((.up 53 [55, 49, 21]), 0xde1ac3182b),
((.up 53 [49, 61, 37]), 0xf61ac3184b),
((.up 53 [49, 61, 21]), 0xf61ac3182b),
((.up 53 [49, 37, 21]), 0xd618c2582b),
((.up 54 [53, 56, 62]), 0xfa1c43686b),
((.up 54 [53, 56, 38]), 0xe21b43584d),
((.up 54 [53, 62, 38]), 0xfa1b43584d),
((.up 54 [53, 62, 22]), 0xfa1b43582d),
((.up 54 [56, 50, 38]), 0xe21b43284d),
((.up 54 [56, 62, 38]), 0xfa1c43684d),
((.up 54 [56, 62, 22]), 0xfa1c43682d),
((.up 54 [56, 62, 118]), 0x1da1f43886d),
((.up 54 [56, 38, 22]), 0xe21b42682d),
((.up 54 [56, 38, 118]), 0x1da1c43684d),
((.up 54 [56, 22, 118]), 0x1da1c43682d),
((.up 54 [50, 62, 22]), 0xfa1b43282d),
((.up 54 [62, 38, 22]), 0xfa1b42682d),
((.up 54 [62, 38, 118]), 0x1da1f43684d),
((.up 54 [38, 22, 118]), 0x1da1b42682d),
((.cycle [54, 56, 118, 120]), 0x1e23b43886d),
((.up 55 [56, 53, 39]), 0xe21bc3584f),
((.up 55 [56, 63, 39]), 0x1c43784f),
((.up 55 [56, 63, 23]), 0x1c43782f),
((.up 55 [56, 63, 119]), 0x3bc3886f),
((.up 55 [56, 39, 23]), 0xe21bc2782f),
((.up 55 [56, 39, 119]), 0x1de1c43784f),
((.up 55 [56, 23, 119]), 0x1de1c43782f),
((.up 55 [53, 63, 39]), 0x1bc3584f),
((.up 55 [53, 63, 23]), 0x1bc3582f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows19OK : C6Projection.checkRows cut rows19 = true := by decide +kernel
private def rows20 : List C6Projection.Row := [((.up 55 [51, 63, 39]), 0x1bc3384f),
((.up 55 [63, 39, 23]), 0x1bc2782f),
((.up 55 [63, 39, 119]), 0x3bc3784f),
((.up 55 [63, 23, 119]), 0x3bc3782f),
((.up 56 [55, 54, 52]), 0xe21bc36869),
((.up 56 [54, 52, 120]), 0x1e21c436869),
((.up 56 [52, 40, 120]), 0x1e21c434851),
((.up 56 [52, 24, 120]), 0x1e21c434831),
((.low 56 [54, 52, 64, 40, 24, 120]), 0x5c0780710d81a028030),
((.low 56 [55, 52, 64, 40, 24, 120]), 0x5c0780710dc1a028030),
((.low 56 [55, 54, 64, 40, 24, 120]), 0x5c0780710dc1b028030),
((.low 56 [55, 54, 52, 40, 24, 120]), 0x2e03c03886e0d81a028030),
((.low 56 [55, 54, 52, 64, 24, 120]), 0x5c0780710dc1b034030),
((.low 56 [55, 54, 52, 64, 40, 120]), 0x5c0780710dc1b034050),
((.low 56 [55, 54, 52, 64, 40, 24]), 0x5c03886e0d81a028030),
((.endpt 55 7), 0xb8911),
((.endpt 55 11), 0xb8919),
((.endpt 55 13), 0xb891d),
((.endpt 55 14), 0xb891f),
((.endpt 55 19), 0xb8929),
((.endpt 55 21), 0xb892d),
((.endpt 55 22), 0xb892f),
((.endpt 55 25), 0xb8935),
((.endpt 55 31), 0xb8941),
((.endpt 55 35), 0xb8949),
((.endpt 55 37), 0xb894d),
((.endpt 55 38), 0xb894f),
((.endpt 55 41), 0xb8955),
((.endpt 55 42), 0xb8957),
((.endpt 55 47), 0xb8961),
((.up 57 [59, 61, 49]), 0xf61dc39863),
((.up 57 [59, 49, 41]), 0xee1cc31853)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows20OK : C6Projection.checkRows cut rows20 = true := by decide +kernel
private def rows21 : List C6Projection.Row := [((.up 57 [59, 49, 25]), 0xee1cc31833),
((.up 57 [61, 49, 41]), 0xf61cc31853),
((.up 57 [61, 49, 25]), 0xf61cc31833),
((.up 58 [57, 60, 42]), 0x1e43a873),
((.up 58 [57, 60, 26]), 0xf21d439835),
((.up 58 [57, 62, 42]), 0x1f43a873),
((.up 58 [57, 62, 26]), 0xfa1d439835),
((.up 58 [57, 42, 26]), 0x1d439835),
((.up 58 [60, 62, 42]), 0x1f43c875),
((.up 58 [60, 50, 42]), 0x1e43a865),
((.up 58 [60, 42, 26]), 0x1e43a835),
((.up 58 [60, 42, 122]), 0x3d43c875),
((.up 58 [62, 50, 42]), 0x1f43a865),
((.up 58 [62, 42, 26]), 0x1f43a835),
((.up 58 [62, 42, 122]), 0x3d43e875),
((.up 58 [50, 42, 26]), 0x1d432835),
((.up 59 [60, 57, 63]), 0x1e43b873),
((.up 59 [60, 57, 43]), 0xf21dc39857),
((.up 59 [60, 63, 51]), 0x1e43b867),
((.up 59 [60, 63, 43]), 0x1e43b857),
((.up 59 [60, 63, 27]), 0x1e43b837),
((.up 59 [60, 63, 123]), 0x3dc3c877),
((.up 59 [60, 51, 43]), 0xf21dc33857),
((.up 59 [60, 43, 27]), 0xf21dc2b837),
((.up 59 [57, 63, 43]), 0x1dc39857),
((.up 59 [57, 43, 27]), 0xee1cc2b837),
((.up 59 [63, 51, 43]), 0x1dc33857),
((.up 59 [63, 51, 123]), 0x3dc3b867),
((.up 59 [63, 43, 27]), 0x1dc2b837),
((.up 59 [63, 43, 123]), 0x3dc3b857),
((.up 59 [63, 27, 123]), 0x3dc3b837),
((.up 59 [43, 27, 123]), 0x1ee1dc2b837)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows21OK : C6Projection.checkRows cut rows21 = true := by decide +kernel
private def rows22 : List C6Projection.Row := [((.low 59 [60, 57, 51, 43, 27, 123]), 0x2ec3d83c0770e41982b036),
((.cycle [59, 60, 123, 124]), 0x1f23dc3c877),
((.endpt 58 40), 0xbb953),
((.endpt 58 48), 0xbb963),
((.up 60 [59, 58, 52]), 0xf21dc3a869),
((.up 60 [59, 52, 28]), 0xf21dc34839),
((.up 60 [59, 52, 124]), 0x1f21e43b869),
((.up 60 [58, 52, 124]), 0x1f21e43a869),
((.up 60 [52, 28, 124]), 0x1f21e434839),
((.low 60 [58, 64, 52, 44, 28, 124]), 0x5e07c0790e81a02c038),
((.low 60 [59, 64, 52, 44, 28, 124]), 0x5e07c0790ec1a02c038),
((.low 60 [59, 58, 52, 44, 28, 124]), 0x2f03e03c8760e81a02c038),
((.low 60 [59, 58, 64, 44, 28, 124]), 0x5e07c0790ec1d02c038),
((.low 60 [59, 58, 64, 52, 28, 124]), 0x5e07c0790ec1d034038),
((.low 60 [59, 58, 64, 52, 44, 124]), 0x5e07c0790ec1d034058),
((.low 60 [59, 58, 64, 52, 44, 28]), 0x5e03c8760e81a02c038),
((.endpt 59 7), 0xbc911),
((.endpt 59 11), 0xbc919),
((.endpt 59 19), 0xbc929),
((.endpt 59 21), 0xbc92d),
((.endpt 59 22), 0xbc92f),
((.endpt 59 25), 0xbc935),
((.endpt 59 26), 0xbc937),
((.endpt 59 31), 0xbc941),
((.endpt 59 35), 0xbc949),
((.endpt 59 37), 0xbc94d),
((.endpt 59 38), 0xbc94f),
((.endpt 59 41), 0xbc955),
((.endpt 59 42), 0xbc957),
((.endpt 59 47), 0xbc961),
((.endpt 59 49), 0xbc965),
((.endpt 59 55), 0xbc971)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows22OK : C6Projection.checkRows cut rows22 = true := by decide +kernel
private def rows23 : List C6Projection.Row := [((.up 61 [62, 63, 57]), 0x1f43d873),
((.up 61 [62, 63, 53]), 0x1f43d86b),
((.up 61 [62, 63, 45]), 0x1f43d85b),
((.up 61 [62, 63, 29]), 0x1f43d83b),
((.up 61 [62, 63, 125]), 0x3ec3e87b),
((.up 61 [62, 53, 45]), 0xfa1ec3585b),
((.up 61 [63, 57, 45]), 0x1ec3985b),
((.up 61 [63, 53, 45]), 0x1ec3585b),
((.up 61 [63, 53, 125]), 0x3ec3d86b),
((.up 61 [63, 45, 125]), 0x3ec3d85b),
((.up 61 [63, 29, 125]), 0x3ec3d83b),
((.low 61 [62, 57, 53, 45, 29, 125]), 0x2f43e83e07b0e41a82d03a),
((.endpt 60 48), 0xbd963),
((.up 62 [61, 58, 30]), 0xfa1ec3a83d),
((.up 62 [61, 54, 30]), 0xfa1ec3683d),
((.up 62 [61, 54, 126]), 0x1fa1f43d86d),
((.up 62 [61, 30, 126]), 0x1fa1f43d83d),
((.low 62 [64, 58, 54, 46, 30, 126]), 0x5f07e07d0e81b02e03c),
((.low 62 [61, 58, 54, 46, 30, 126]), 0x2f83f03e87a0e81b02e03c),
((.low 62 [61, 64, 54, 46, 30, 126]), 0x5f07e07d0f41b02e03c),
((.low 62 [61, 64, 58, 46, 30, 126]), 0x5f07e07d0f41d02e03c),
((.low 62 [61, 64, 58, 54, 30, 126]), 0x5f07e07d0f41d03603c),
((.low 62 [61, 64, 58, 54, 46, 126]), 0x5f07e07d0f41d03605c),
((.low 62 [61, 64, 58, 54, 46, 30]), 0x5f03e87a0e81b02e03c),
((.endpt 61 11), 0xbe919),
((.endpt 61 13), 0xbe91d),
((.endpt 61 14), 0xbe91f),
((.endpt 61 19), 0xbe929),
((.endpt 61 21), 0xbe92d),
((.endpt 61 22), 0xbe92f),
((.endpt 61 25), 0xbe935),
((.endpt 61 26), 0xbe937)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows23OK : C6Projection.checkRows cut rows23 = true := by decide +kernel
private def rows24 : List C6Projection.Row := [((.endpt 61 31), 0xbe941),
((.endpt 61 35), 0xbe949),
((.endpt 61 37), 0xbe94d),
((.endpt 61 38), 0xbe94f),
((.endpt 61 41), 0xbe955),
((.endpt 61 42), 0xbe957),
((.endpt 61 47), 0xbe961),
((.endpt 61 55), 0xbe971),
((.endpt 61 59), 0xbe979),
((.up 63 [61, 59, 55]), 0x1ec3b86f),
((.up 63 [61, 59, 47]), 0x1ec3b85f),
((.up 63 [61, 59, 31]), 0x1ec3b83f),
((.up 63 [61, 59, 127]), 0x3fc3d877),
((.up 63 [61, 55, 31]), 0x1ec3783f),
((.up 63 [61, 55, 127]), 0x3fc3d86f),
((.up 63 [61, 47, 31]), 0x1ec2f83f),
((.up 63 [59, 55, 31]), 0x1dc3783f),
((.up 63 [59, 47, 31]), 0x1dc2f83f),
((.up 63 [59, 31, 127]), 0x3fc3b83f),
((.up 63 [55, 31, 127]), 0x3fc3783f),
((.low 63 [64, 59, 55, 47, 31, 127]), 0xbf0fe0ec1b82f03e),
((.low 63 [64, 61, 55, 47, 31, 127]), 0xbf0fe0f41b82f03e),
((.low 63 [64, 61, 59, 47, 31, 127]), 0xbf0fe0f41d82f03e),
((.low 63 [64, 61, 59, 55, 31, 127]), 0xbf0fe0f41d83703e),
((.low 63 [64, 61, 59, 55, 47, 127]), 0xbf0fe0f41d83705e),
((.low 63 [64, 61, 59, 55, 47, 31]), 0xbf07a0ec1b82f03e),
((.endpt 62 7), 0xbf911),
((.endpt 62 11), 0xbf919),
((.endpt 62 13), 0xbf91d),
((.endpt 62 19), 0xbf929),
((.endpt 62 21), 0xbf92d),
((.endpt 62 22), 0xbf92f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows24OK : C6Projection.checkRows cut rows24 = true := by decide +kernel
private def rows25 : List C6Projection.Row := [((.endpt 62 31), 0xbf941),
((.endpt 62 35), 0xbf949),
((.endpt 62 37), 0xbf94d),
((.endpt 62 38), 0xbf94f),
((.endpt 62 42), 0xbf957),
((.endpt 62 47), 0xbf961),
((.endpt 62 55), 0xbf971),
((.endpt 62 59), 0xbf979),
((.endpt 62 61), 0xbf97d),
((.up 65 [66, 97, 1]), 0x21441803),
((.up 65 [67, 97, 1]), 0x21c41803),
((.up 68 [72, 84, 100]), 0x1922a448889),
((.low 68 [67, 66, 76, 84, 100, 4]), 0x640a811221842008),
((.up 70 [72, 78, 86]), 0x15a2744888d),
((.up 70 [72, 78, 102]), 0x19a2744888d),
((.up 70 [72, 86, 102]), 0x19a2b44888d),
((.low 70 [69, 66, 78, 86, 102, 6]), 0x3305609c11a2284200c),
((.up 71 [72, 79, 87]), 0x15e27c4888f),
((.up 71 [72, 79, 103]), 0x19e27c4888f),
((.up 71 [72, 87, 103]), 0x19e2bc4888f),
((.low 71 [69, 67, 79, 87, 103, 7]), 0x3385709e11e2284300e),
((.up 72 [71, 70, 8]), 0x12223c46811),
((.up 72 [71, 68, 8]), 0x12223c44811),
((.up 72 [71, 80, 8]), 0x14224447811),
((.up 72 [71, 88, 8]), 0x16224447811),
((.up 72 [71, 104, 8]), 0x1a224447811),
((.up 72 [70, 68, 8]), 0x12223444811),
((.up 72 [70, 80, 8]), 0x14224446811),
((.up 72 [70, 88, 8]), 0x16224446811),
((.up 72 [70, 104, 8]), 0x1a224446811),
((.up 72 [68, 80, 8]), 0x14224444811),
((.up 72 [68, 88, 8]), 0x16224444811)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows25OK : C6Projection.checkRows cut rows25 = true := by decide +kernel
private def rows26 : List C6Projection.Row := [((.up 72 [68, 104, 8]), 0x1a224444811),
((.up 72 [80, 88, 8]), 0x16228448811),
((.up 72 [80, 104, 8]), 0x1a228448811),
((.up 72 [88, 104, 8]), 0x1a22c448811),
((.low 72 [71, 70, 68, 80, 88, 104]), 0x340580a012223846088),
((.low 74 [73, 76, 66, 90, 106, 10]), 0x6a0b412a24842014),
((.low 74 [73, 76, 78, 66, 106, 10]), 0x6a09c12a24842014),
((.low 74 [73, 76, 78, 66, 90, 10]), 0x5a09c12a24842014),
((.cycle [74, 90, 106, 122]), 0x1ea3545a895),
((.up 75 [79, 91, 107]), 0x1ae2dc4f897),
((.up 75 [79, 107, 11]), 0x1ae27c4b817),
((.up 75 [91, 107, 11]), 0x1ae2dc4b817),
((.low 75 [76, 73, 79, 67, 107, 11]), 0x6b09e12e24843016),
((.low 75 [76, 73, 79, 67, 91, 11]), 0x5b09e12e24843016),
((.cycle [75, 91, 107, 123]), 0x1ee35c5b897),
((.up 77 [78, 93, 13]), 0x1762744d81b),
((.up 77 [78, 109, 13]), 0x1b62744d81b),
((.up 77 [79, 93, 13]), 0x17627c4d81b),
((.up 77 [79, 109, 13]), 0x1b627c4d81b),
((.up 77 [93, 109, 13]), 0x1b62ec4d81b),
((.low 77 [78, 79, 73, 69, 93, 109]), 0x3685d09e13826c4908a),
((.up 78 [77, 74, 70]), 0x13a26c4a88d),
((.up 78 [77, 74, 110]), 0x1ba2744d895),
((.up 78 [77, 70, 94]), 0x17a2744d88d),
((.up 78 [77, 70, 110]), 0x1ba2744d88d),
((.up 78 [77, 94, 110]), 0x1ba2f44e89b),
((.low 78 [80, 74, 70, 94, 110, 14]), 0x3705e0a013a2504601c),
((.up 79 [80, 77, 111]), 0x1be2844f89b),
((.up 79 [77, 75, 95]), 0x17e27c4d897),
((.up 79 [77, 75, 111]), 0x1be27c4d897),
((.up 79 [77, 71, 95]), 0x17e27c4d88f),
((.up 79 [77, 95, 111]), 0x1be2fc4f89b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows26OK : C6Projection.checkRows cut rows26 = true := by decide +kernel
private def rows27 : List C6Projection.Row := [((.low 79 [80, 75, 71, 95, 111, 15]), 0x3785f0a013e2584701e),
((.up 80 [79, 72, 96]), 0x1822844f891),
((.up 80 [79, 72, 112]), 0x1c22844f891),
((.up 80 [78, 72, 96]), 0x1822844e891),
((.up 80 [78, 72, 112]), 0x1c22844e891),
((.up 80 [72, 96, 112]), 0x1c230450891),
((.up 81 [82, 65, 113]), 0x1c629451883),
((.up 82 [84, 86, 90]), 0x16a2b4548a5),
((.up 82 [84, 86, 18]), 0x15a2a452825),
((.up 82 [84, 90, 18]), 0x16a2a452825),
((.up 82 [86, 90, 18]), 0x16a2b452825),
((.low 82 [81, 86, 90, 66, 114, 18]), 0x3905a0ac14a28842024),
((.low 82 [81, 84, 90, 66, 114, 18]), 0x3905a0a814a28842024),
((.low 82 [81, 84, 86, 66, 114, 18]), 0x390560a814a28842024),
((.cycle [82, 86, 90, 94]), 0x17a2d4568a5),
((.up 83 [84, 87, 91]), 0x16e2bc548a7),
((.up 83 [84, 87, 19]), 0x15e2a453827),
((.up 83 [84, 91, 19]), 0x16e2a453827),
((.up 83 [87, 91, 19]), 0x16e2bc53827),
((.low 83 [81, 87, 91, 67, 115, 19]), 0x3985b0ae14e28843026),
((.low 83 [84, 81, 91, 67, 115, 19]), 0x3985b0a814e28843026),
((.low 83 [84, 81, 87, 67, 115, 19]), 0x398570a814e28843026),
((.cycle [83, 84, 91, 92]), 0x1722dc548a7),
((.up 84 [83, 82, 20]), 0x15229c52829),
((.low 84 [82, 88, 92, 68, 116, 20]), 0x3a05c0b015229044028),
((.low 84 [83, 88, 92, 68, 116, 20]), 0x3a05c0b015229844028),
((.low 84 [83, 82, 88, 68, 116, 20]), 0x3a0580a914c29044028),
((.low 84 [83, 82, 88, 92, 116, 20]), 0x3a05c0b015229852028),
((.low 84 [83, 82, 88, 92, 68, 20]), 0x2e0580a914c29044028),
((.low 84 [83, 82, 88, 92, 68, 116]), 0x3a05c0b015229852088),
((.cycle [84, 92, 116, 124]), 0x1f23a45c8a9),
((.up 85 [86, 87, 93]), 0x1762bc568ab)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows27OK : C6Projection.checkRows cut rows27 = true := by decide +kernel
private def rows28 : List C6Projection.Row := [((.low 85 [87, 81, 93, 69, 117, 21]), 0x3a85d0ae1562884502a),
((.low 85 [86, 81, 93, 69, 117, 21]), 0x3a85d0ac1562884502a),
((.up 86 [85, 82, 118]), 0x1da2b4558a5),
((.up 86 [85, 94, 118]), 0x1da2f4568ab),
((.up 86 [88, 118, 22]), 0x1da2c45682d),
((.up 86 [82, 94, 118]), 0x1da2f4568a5),
((.up 86 [82, 94, 22]), 0x17a2b45282d),
((.low 86 [88, 82, 94, 70, 118, 22]), 0x3b05e0b015a2904602c),
((.low 86 [85, 82, 94, 70, 118, 22]), 0x3b05e0ad1542904602c),
((.low 86 [85, 88, 94, 70, 118, 22]), 0x3b05e0b015a2a84602c),
((.low 86 [85, 88, 82, 94, 118, 22]), 0x3b05e0b015a2a85202c),
((.low 86 [85, 88, 82, 94, 70, 22]), 0x2f0580ad1542904602c),
((.up 87 [85, 83, 95]), 0x17e2bc558a7),
((.up 87 [85, 83, 119]), 0x1de2bc558a7),
((.up 87 [85, 95, 119]), 0x1de2fc578ab),
((.up 87 [83, 95, 119]), 0x1de2fc578a7),
((.low 87 [88, 83, 95, 71, 119, 23]), 0x3b85f0b015e2984702e),
((.low 87 [88, 85, 95, 71, 119, 23]), 0x3b85f0b015e2a84702e),
((.low 87 [88, 85, 83, 95, 119, 23]), 0x3b85f0b015e2a85302e),
((.low 87 [88, 85, 83, 95, 71, 23]), 0x2f8580af1542984702e),
((.up 88 [87, 86, 72]), 0x1622bc56891),
((.up 88 [87, 84, 72]), 0x1622bc54891),
((.up 88 [87, 96, 72]), 0x1822c457891),
((.up 88 [87, 72, 120]), 0x1e22c457891),
((.up 88 [86, 84, 72]), 0x1622b454891),
((.up 88 [86, 96, 72]), 0x1822c456891),
((.up 88 [86, 72, 120]), 0x1e22c456891),
((.up 88 [84, 96, 72]), 0x1822c454891),
((.up 88 [84, 72, 120]), 0x1e22c454891),
((.up 88 [96, 72, 120]), 0x1e230458891),
((.up 89 [90, 91, 93]), 0x1762dc5a8b3),
((.low 89 [91, 93, 81, 73, 121, 25]), 0x3c85d0b616628849032)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows28OK : C6Projection.checkRows cut rows28 = true := by decide +kernel
private def rows29 : List C6Projection.Row := [((.low 89 [90, 93, 81, 73, 121, 25]), 0x3c85d0b416628849032),
((.cycle [89, 90, 91, 92]), 0x1722dc5a8b3),
((.up 90 [89, 94, 82]), 0x17a2d4598a5),
((.up 90 [89, 94, 122]), 0x1ea2f45a8b3),
((.up 90 [94, 82, 122]), 0x1ea2f45a8a5),
((.up 90 [94, 122, 26]), 0x1ea2f45a835),
((.low 90 [92, 94, 82, 74, 122, 26]), 0x3d05e0b816a2904a034),
((.low 90 [89, 94, 82, 74, 122, 26]), 0x3d05e0b51642904a034),
((.low 90 [89, 92, 94, 74, 122, 26]), 0x3d05e0b816a2c84a034),
((.low 90 [89, 92, 94, 82, 122, 26]), 0x3d05e0b816a2c852034),
((.low 90 [89, 92, 94, 82, 74, 26]), 0x2f05c0b51642904a034),
((.cycle [90, 92, 94, 96]), 0x1822f45c8b5),
((.up 91 [92, 95, 75]), 0x17e2e45b897),
((.up 91 [92, 83, 75]), 0x1722dc53897),
((.up 91 [92, 75, 27]), 0x1722dc4b837),
((.up 91 [92, 123, 27]), 0x1ee2e45b837),
((.up 91 [89, 95, 83]), 0x17e2dc598a7),
((.up 91 [89, 95, 75]), 0x17e2dc59897),
((.up 91 [89, 95, 123]), 0x1ee2fc5b8b3),
((.up 91 [89, 83, 123]), 0x1ee2dc598a7),
((.up 91 [95, 83, 75]), 0x17e2dc53897),
((.up 91 [95, 83, 123]), 0x1ee2fc5b8a7),
((.up 91 [95, 83, 27]), 0x17e2dc53837),
((.up 91 [95, 75, 27]), 0x17e2dc4b837),
((.up 91 [95, 123, 27]), 0x1ee2fc5b837),
((.low 91 [89, 95, 83, 75, 123, 27]), 0x3d85f0b71642984b036),
((.low 91 [92, 95, 83, 75, 123, 27]), 0x3d85f0b816e2984b036),
((.low 91 [92, 89, 83, 75, 123, 27]), 0x3d85c0b71642984b036),
((.low 91 [92, 89, 95, 75, 123, 27]), 0x3d85f0b816e2c84b036),
((.low 91 [92, 89, 95, 83, 75, 27]), 0x2f85c0b71642984b036),
((.cycle [91, 92, 95, 96]), 0x1822fc5c8b7),
((.up 92 [91, 90, 96]), 0x1822e45b8b5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows29OK : C6Projection.checkRows cut rows29 = true := by decide +kernel
private def rows30 : List C6Projection.Row := [((.up 92 [91, 90, 84]), 0x1722dc5a8a9),
((.up 92 [91, 90, 124]), 0x1f22e45b8b5),
((.up 92 [91, 96, 84]), 0x1822e45b8a9),
((.up 92 [91, 96, 124]), 0x1f23045c8b7),
((.up 92 [91, 96, 28]), 0x1822e45b839),
((.up 92 [91, 84, 124]), 0x1f22e45b8a9),
((.up 92 [90, 96, 84]), 0x1822e45a8a9),
((.up 92 [90, 96, 124]), 0x1f23045c8b5),
((.up 92 [90, 96, 28]), 0x1822e45a839),
((.up 92 [90, 84, 124]), 0x1f22e45a8a9),
((.up 92 [96, 84, 124]), 0x1f23045c8a9),
((.up 92 [96, 84, 28]), 0x1822e454839),
((.up 92 [96, 124, 28]), 0x1f23045c839),
((.up 92 [84, 124, 28]), 0x1f22e454839),
((.low 92 [91, 96, 84, 76, 124, 28]), 0x7c0c01722d854038),
((.low 92 [91, 90, 84, 76, 124, 28]), 0x7c0b916c2d054038),
((.up 93 [94, 95, 77]), 0x17e2f45d89b),
((.up 93 [94, 85, 77]), 0x17a2ec5589b),
((.up 93 [94, 77, 125]), 0x1f62f45d89b),
((.up 93 [95, 89, 77]), 0x17e2ec5989b),
((.up 93 [95, 85, 77]), 0x17e2ec5589b),
((.up 93 [95, 77, 125]), 0x1f62fc5d89b),
((.up 93 [89, 85, 77]), 0x1762cc5589b),
((.low 93 [94, 95, 89, 85, 125, 29]), 0x3e85f0bc1762c85503a),
((.up 94 [93, 96, 90]), 0x1822f45d8b5),
((.up 94 [93, 96, 86]), 0x1822f45d8ad),
((.up 94 [93, 96, 126]), 0x1fa3045e8bb),
((.up 94 [93, 96, 30]), 0x1822f45d83d),
((.up 94 [93, 90, 126]), 0x1fa2f45d8b5),
((.up 94 [93, 86, 126]), 0x1fa2f45d8ad),
((.up 94 [93, 126, 30]), 0x1fa2f45d83d),
((.up 94 [96, 90, 86]), 0x1822f45a8ad)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows30OK : C6Projection.checkRows cut rows30 = true := by decide +kernel
private def rows31 : List C6Projection.Row := [((.up 94 [96, 90, 78]), 0x1822f45a89d),
((.up 94 [96, 90, 126]), 0x1fa3045e8b5),
((.up 94 [96, 90, 30]), 0x1822f45a83d),
((.up 94 [96, 86, 78]), 0x1822f45689d),
((.up 94 [96, 86, 126]), 0x1fa3045e8ad),
((.up 94 [96, 86, 30]), 0x1822f45683d),
((.up 94 [96, 78, 126]), 0x1fa3045e89d),
((.up 94 [96, 126, 30]), 0x1fa3045e83d),
((.up 94 [90, 86, 126]), 0x1fa2f45a8ad),
((.up 94 [90, 78, 126]), 0x1fa2f45a89d),
((.up 94 [90, 126, 30]), 0x1fa2f45a83d),
((.up 94 [86, 126, 30]), 0x1fa2f45683d),
((.low 94 [93, 90, 86, 78, 126, 30]), 0x3f05e8ba1682b04e03c),
((.cycle [94, 96, 126, 128]), 0x2023f4608bd),
((.up 95 [96, 93, 91]), 0x1822fc5d8b7),
((.up 95 [96, 93, 87]), 0x1822fc5d8af),
((.up 95 [96, 93, 127]), 0x1fe3045f8bb),
((.up 95 [96, 91, 87]), 0x1822fc5b8af),
((.up 95 [96, 91, 79]), 0x1822fc5b89f),
((.up 95 [96, 91, 127]), 0x1fe3045f8b7),
((.up 95 [96, 91, 31]), 0x1822fc5b83f),
((.up 95 [96, 87, 79]), 0x1822fc5789f),
((.up 95 [96, 87, 127]), 0x1fe3045f8af),
((.up 95 [96, 87, 31]), 0x1822fc5783f),
((.up 95 [96, 79, 127]), 0x1fe3045f89f),
((.up 95 [96, 127, 31]), 0x1fe3045f83f),
((.up 95 [93, 91, 127]), 0x1fe2fc5d8b7),
((.up 95 [91, 87, 127]), 0x1fe2fc5b8af),
((.up 95 [91, 127, 31]), 0x1fe2fc5b83f),
((.up 95 [87, 127, 31]), 0x1fe2fc5783f),
((.low 95 [93, 91, 87, 79, 127, 31]), 0x3f85f8ba16c2b84f03e),
((.cycle [95, 96, 127, 128]), 0x2023fc608bf)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows31OK : C6Projection.checkRows cut rows31 = true := by decide +kernel
private def rows32 : List C6Projection.Row := [((.up 96 [95, 94, 32]), 0x1822fc5e841),
((.up 96 [95, 92, 32]), 0x1822fc5c841),
((.up 96 [95, 80, 32]), 0x1822fc50841),
((.up 96 [94, 92, 32]), 0x1822f45c841),
((.up 96 [94, 88, 32]), 0x1822f458841),
((.up 96 [94, 80, 32]), 0x1822f450841),
((.up 96 [92, 88, 32]), 0x1822e458841),
((.up 96 [92, 80, 32]), 0x1822e450841),
((.up 96 [88, 128, 32]), 0x20230458841),
((.low 96 [94, 92, 88, 80, 128, 32]), 0x400608bc1702c050040),
((.low 96 [95, 92, 88, 80, 128, 32]), 0x400608be1702c050040),
((.low 96 [95, 94, 88, 80, 128, 32]), 0x400608be1782c050040),
((.low 96 [95, 94, 92, 80, 128, 32]), 0x400608be1782e050040),
((.low 96 [95, 94, 92, 88, 128, 32]), 0x400608be1782e058040),
((.low 96 [95, 94, 92, 88, 80, 32]), 0x3045f0bc1702c050040),
((.low 96 [95, 94, 92, 88, 80, 128]), 0x400608be1782e0580a0),
((.up 97 [98, 113, 65]), 0x38c62883),
((.up 97 [99, 113, 65]), 0x38c63883),
((.up 97 [101, 113, 65]), 0x38c65883),
((.up 97 [105, 113, 65]), 0x38c69883),
((.up 97 [113, 65, 33]), 0x38c41843),
((.up 100 [104, 108, 36]), 0x1b234464849),
((.up 100 [104, 116, 36]), 0x1d234464849),
((.up 100 [108, 116, 36]), 0x1d236464849),
((.up 100 [108, 68, 36]), 0x1b232444849),
((.low 100 [99, 98, 108, 116, 68, 36]), 0x3a06c0c918c31044048),
((.low 100 [99, 98, 104, 116, 68, 36]), 0x3a0680c918c31044048),
((.low 100 [99, 98, 104, 108, 68, 36]), 0x360680c918c31044048),
((.low 100 [99, 98, 104, 108, 116, 36]), 0x3a06c0d019231862048),
((.low 100 [99, 98, 104, 108, 116, 68]), 0x3a06c0d019231862088),
((.cycle [100, 104, 108, 112]), 0x1c2364688c9),
((.cycle [100, 108, 116, 124]), 0x1f23a46c8c9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows32OK : C6Projection.checkRows cut rows32 = true := by decide +kernel
private def rows33 : List C6Projection.Row := [((.up 101 [102, 103, 109]), 0x1b633c668cb),
((.up 102 [110, 118, 38]), 0x1da3746684d),
((.low 102 [104, 98, 110, 118, 70, 38]), 0x3b06e0d019a3104604c),
((.low 102 [101, 98, 110, 118, 70, 38]), 0x3b06e0cd1943104604c),
((.low 102 [101, 104, 98, 118, 70, 38]), 0x3b0680cd1943104604c),
((.low 102 [101, 104, 98, 110, 70, 38]), 0x370680cd1943104604c),
((.low 102 [101, 104, 98, 110, 118, 38]), 0x3b06e0d019a3286204c),
((.low 102 [101, 104, 98, 110, 118, 70]), 0x3b06e0d019a3286208c),
((.cycle [102, 110, 118, 126]), 0x1fa3b46e8cd),
((.up 103 [104, 119, 39]), 0x1de3446784f),
((.up 103 [119, 71, 39]), 0x1de33c4784f),
((.low 103 [101, 99, 111, 119, 71, 39]), 0x3b86f0cf1943184704e),
((.low 103 [104, 99, 111, 119, 71, 39]), 0x3b86f0d019e3184704e),
((.low 103 [104, 101, 99, 119, 71, 39]), 0x3b8680cf1943184704e),
((.low 103 [104, 101, 99, 111, 71, 39]), 0x378680cf1943184704e),
((.low 103 [104, 101, 99, 111, 119, 39]), 0x3b86f0d019e3286304e),
((.cycle [103, 111, 119, 127]), 0x1fe3bc6f8cf),
((.up 104 [103, 102, 72]), 0x1a233c66891),
((.up 104 [103, 100, 72]), 0x1a233c64891),
((.up 104 [103, 112, 72]), 0x1c234467891),
((.up 104 [103, 120, 72]), 0x1e234467891),
((.up 104 [102, 100, 72]), 0x1a233464891),
((.up 104 [102, 112, 72]), 0x1c234466891),
((.up 104 [102, 120, 72]), 0x1e234466891),
((.up 104 [100, 112, 72]), 0x1c234464891),
((.up 104 [100, 120, 72]), 0x1e234464891),
((.up 104 [112, 120, 72]), 0x1e238468891),
((.up 105 [106, 107, 109]), 0x1b635c6a8d3),
((.up 106 [108, 110, 42]), 0x3746c8d5),
((.up 106 [110, 122, 42]), 0x3d46e8d5),
((.low 106 [105, 108, 110, 98, 122, 74]), 0x3d06e0d81aa34862094),
((.cycle [106, 108, 110, 112]), 0x1c23746c8d5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows33OK : C6Projection.checkRows cut rows33 = true := by decide +kernel
private def rows34 : List C6Projection.Row := [((.cycle [106, 108, 122, 124]), 0x1f23d46c8d5),
((.up 107 [108, 111, 123]), 0x1ee37c6c8d7),
((.up 107 [108, 111, 75]), 0x1be3646b897),
((.up 107 [108, 111, 43]), 0x1be3646b857),
((.up 107 [108, 123, 43]), 0x1ee3646b857),
((.up 107 [108, 75, 43]), 0x1b235c4b857),
((.up 107 [111, 123, 43]), 0x1ee37c6b857),
((.up 107 [111, 75, 43]), 0x1be35c4b857),
((.low 107 [105, 111, 99, 123, 75, 43]), 0x3d86f0d71a43184b056),
((.low 107 [108, 105, 99, 123, 75, 43]), 0x3d86c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 75, 43]), 0x3786c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 123, 43]), 0x3d86f0d81ae34863056),
((.cycle [107, 108, 111, 112]), 0x1c237c6c8d7),
((.cycle [107, 108, 123, 124]), 0x1f23dc6c8d7),
((.cycle [107, 111, 123, 127]), 0x1fe3dc6f8d7),
((.up 108 [107, 106, 112]), 0x1c23646b8d5),
((.up 108 [107, 106, 100]), 0x1b235c6a8c9),
((.up 108 [107, 106, 124]), 0x1f23646b8d5),
((.up 108 [107, 112, 100]), 0x1c23646b8c9),
((.up 108 [107, 112, 124]), 0x1f23846c8d7),
((.up 108 [107, 100, 124]), 0x1f23646b8c9),
((.up 108 [107, 124, 44]), 0x1f23646b859),
((.up 108 [106, 112, 100]), 0x1c23646a8c9),
((.up 108 [106, 112, 124]), 0x1f23846c8d5),
((.up 108 [106, 100, 124]), 0x1f23646a8c9),
((.up 108 [112, 100, 124]), 0x1f23846c8c9),
((.up 108 [112, 100, 44]), 0x1c236464859),
((.up 108 [112, 124, 44]), 0x1f23846c859),
((.up 108 [100, 124, 44]), 0x1f236464859),
((.low 108 [106, 112, 100, 124, 76, 44]), 0x7c0e01b235064058),
((.low 108 [107, 112, 100, 124, 76, 44]), 0x7c0e01b235864058),
((.low 108 [107, 106, 112, 124, 76, 44]), 0x7c0e01b23586a058)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows34OK : C6Projection.checkRows cut rows34 = true := by decide +kernel
private def rows35 : List C6Projection.Row := [((.low 108 [107, 106, 112, 100, 76, 44]), 0x700d91ac35064058),
((.up 109 [110, 111, 77]), 0x1be3746d89b),
((.up 109 [110, 125, 77]), 0x1f63746d89b),
((.up 109 [111, 125, 77]), 0x1f637c6d89b),
((.low 109 [110, 111, 105, 101, 125, 45]), 0x3e86f0dc1b63486505a),
((.up 110 [109, 112, 106]), 0x1c23746d8d5),
((.up 110 [109, 112, 102]), 0x1c23746d8cd),
((.up 110 [109, 112, 126]), 0x1fa3846e8db),
((.up 110 [109, 106, 102]), 0x1ba36c6a8cd),
((.up 110 [109, 106, 126]), 0x1fa3746d8d5),
((.up 110 [109, 102, 126]), 0x1fa3746d8cd),
((.up 110 [112, 106, 102]), 0x1c23746a8cd),
((.up 110 [112, 106, 126]), 0x1fa3846e8d5),
((.up 110 [112, 106, 78]), 0x1c23746a89d),
((.up 110 [112, 102, 126]), 0x1fa3846e8cd),
((.up 110 [112, 102, 78]), 0x1c23746689d),
((.up 110 [112, 102, 46]), 0x1c23746685d),
((.up 110 [112, 126, 78]), 0x1fa3846e89d),
((.up 110 [112, 126, 46]), 0x1fa3846e85d),
((.up 110 [106, 102, 126]), 0x1fa3746a8cd),
((.up 110 [106, 126, 78]), 0x1fa3746a89d),
((.up 110 [102, 126, 78]), 0x1fa3746689d),
((.low 110 [112, 106, 102, 126, 78, 46]), 0x3f0700dd1a83304e05c),
((.low 110 [109, 112, 106, 126, 78, 46]), 0x3f0700dd1b43504e05c),
((.low 110 [109, 112, 106, 102, 78, 46]), 0x3806e8da1a83304e05c),
((.low 110 [109, 112, 106, 102, 126, 46]), 0x3f0700dd1b43506605c),
((.up 111 [112, 109, 107]), 0x1c237c6d8d7),
((.up 111 [112, 109, 103]), 0x1c237c6d8cf),
((.up 111 [112, 109, 127]), 0x1fe3846f8db),
((.up 111 [112, 109, 47]), 0x1c237c6d85f),
((.up 111 [112, 107, 103]), 0x1c237c6b8cf),
((.up 111 [112, 107, 127]), 0x1fe3846f8d7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows35OK : C6Projection.checkRows cut rows35 = true := by decide +kernel
private def rows36 : List C6Projection.Row := [((.up 111 [112, 107, 79]), 0x1c237c6b89f),
((.up 111 [112, 107, 47]), 0x1c237c6b85f),
((.up 111 [112, 103, 127]), 0x1fe3846f8cf),
((.up 111 [112, 103, 79]), 0x1c237c6789f),
((.up 111 [112, 103, 47]), 0x1c237c6785f),
((.up 111 [112, 127, 79]), 0x1fe3846f89f),
((.up 111 [112, 127, 47]), 0x1fe3846f85f),
((.up 111 [109, 107, 103]), 0x1be36c6b8cf),
((.up 111 [109, 103, 127]), 0x1fe37c6d8cf),
((.up 111 [107, 103, 127]), 0x1fe37c6b8cf),
((.up 111 [107, 103, 79]), 0x1be35c6789f),
((.up 111 [103, 127, 79]), 0x1fe37c6789f),
((.up 111 [103, 127, 47]), 0x1fe37c6785f),
((.low 111 [109, 107, 103, 127, 79, 47]), 0x3f86f8da1ac3384f05e),
((.low 111 [112, 109, 107, 127, 79, 47]), 0x3f8700df1b43584f05e),
((.up 112 [111, 110, 108]), 0x1c237c6e8d9),
((.up 112 [111, 110, 48]), 0x1c237c6e861),
((.up 112 [111, 108, 80]), 0x1c237c6c8a1),
((.up 112 [111, 108, 48]), 0x1c237c6c861),
((.up 112 [111, 104, 48]), 0x1c237c68861),
((.up 112 [110, 108, 104]), 0x1c23746c8d1),
((.up 112 [110, 108, 48]), 0x1c23746c861),
((.up 112 [110, 104, 48]), 0x1c237468861),
((.low 112 [110, 108, 104, 128, 80, 48]), 0x400708dc1b034050060),
((.low 112 [111, 108, 104, 128, 80, 48]), 0x400708de1b034050060),
((.low 112 [111, 110, 104, 128, 80, 48]), 0x400708de1b834050060),
((.low 112 [111, 110, 108, 128, 80, 48]), 0x400708de1b836050060),
((.low 112 [111, 110, 108, 104, 128, 48]), 0x400708de1b836068060),
((.low 112 [111, 110, 108, 104, 128, 80]), 0x400708de1b8360680a0),
((.up 113 [114, 97, 49]), 0x39471863),
((.up 113 [115, 97, 49]), 0x39c71863),
((.up 113 [117, 97, 49]), 0x3ac71863)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows36OK : C6Projection.checkRows cut rows36 = true := by decide +kernel
private def rows37 : List C6Projection.Row := [((.up 113 [121, 97, 49]), 0x3cc71863),
((.up 115 [113, 119, 83]), 0x1de39c718a7),
((.up 116 [120, 124, 100]), 0x1f23c4748c9),
((.up 116 [120, 124, 84]), 0x1f23c4748a9),
((.up 116 [120, 124, 52]), 0x1f23c474869),
((.up 116 [120, 100, 84]), 0x1e23a4648a9),
((.up 116 [120, 100, 52]), 0x1e23a464869),
((.up 116 [120, 84, 52]), 0x1e23a454869),
((.up 116 [124, 100, 84]), 0x1f23a4648a9),
((.up 116 [124, 100, 52]), 0x1f23a464869),
((.low 116 [115, 114, 124, 100, 84, 52]), 0x3e0748e61c832054068),
((.low 116 [115, 114, 120, 100, 84, 52]), 0x3c0748e61c832054068),
((.low 116 [115, 114, 120, 124, 84, 52]), 0x3e0780e91cc39054068),
((.low 116 [115, 114, 120, 124, 100, 52]), 0x3e0780e91cc39064068),
((.cycle [116, 120, 124, 128]), 0x2023e4788e9),
((.up 117 [118, 113, 85]), 0x1da3ac718ab),
((.up 117 [119, 113, 85]), 0x1de3ac718ab),
((.up 118 [120, 126, 102]), 0x1fa3c4768cd),
((.up 118 [120, 126, 86]), 0x1fa3c4768ad),
((.up 118 [120, 126, 54]), 0x1fa3c47686d),
((.up 118 [120, 102, 86]), 0x1e23b4668ad),
((.up 118 [120, 102, 54]), 0x1e23b46686d),
((.up 118 [120, 86, 54]), 0x1e23b45686d),
((.up 118 [126, 102, 86]), 0x1fa3b4668ad),
((.up 118 [126, 102, 54]), 0x1fa3b46686d),
((.up 118 [126, 86, 54]), 0x1fa3b45686d),
((.low 118 [117, 114, 126, 102, 86, 54]), 0x3f0768ea1c83305606c),
((.low 118 [117, 120, 114, 102, 86, 54]), 0x3c0768ea1c83305606c),
((.low 118 [117, 120, 114, 126, 86, 54]), 0x3f0780ed1d43905606c),
((.low 118 [117, 120, 114, 126, 102, 54]), 0x3f0780ed1d43906606c),
((.cycle [118, 120, 126, 128]), 0x2023f4788ed),
((.up 119 [120, 127, 103]), 0x1fe3c4778cf)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows37OK : C6Projection.checkRows cut rows37 = true := by decide +kernel
private def rows38 : List C6Projection.Row := [((.up 119 [120, 127, 87]), 0x1fe3c4778af),
((.up 119 [120, 127, 55]), 0x1fe3c47786f),
((.up 119 [120, 103, 87]), 0x1e23bc678af),
((.up 119 [120, 87, 55]), 0x1e23bc5786f),
((.up 119 [127, 103, 87]), 0x1fe3bc678af),
((.up 119 [127, 103, 55]), 0x1fe3bc6786f),
((.up 119 [127, 87, 55]), 0x1fe3bc5786f),
((.low 119 [117, 115, 127, 103, 87, 55]), 0x3f8778ea1cc3385706e),
((.low 119 [120, 117, 115, 103, 87, 55]), 0x3c0778ea1cc3385706e),
((.low 119 [120, 117, 115, 127, 87, 55]), 0x3f8780ef1d43985706e),
((.low 119 [120, 117, 115, 127, 103, 55]), 0x3f8780ef1d43986706e),
((.cycle [119, 120, 127, 128]), 0x2023fc788ef),
((.up 120 [119, 118, 116]), 0x1e23bc768e9),
((.up 120 [119, 118, 128]), 0x2023c4778ed),
((.up 120 [119, 118, 56]), 0x1e23bc76871),
((.up 120 [119, 116, 128]), 0x2023c4778e9),
((.up 120 [119, 116, 56]), 0x1e23bc74871),
((.up 120 [119, 104, 56]), 0x1e23bc68871),
((.up 120 [119, 88, 56]), 0x1e23bc58871),
((.up 120 [118, 116, 128]), 0x2023c4768e9),
((.up 120 [118, 116, 56]), 0x1e23b474871),
((.up 120 [116, 104, 56]), 0x1e23a468871),
((.up 120 [128, 104, 56]), 0x2023c468871),
((.low 120 [118, 116, 128, 104, 88, 56]), 0x400788ec1d034058070),
((.low 120 [119, 116, 128, 104, 88, 56]), 0x400788ee1d034058070),
((.low 120 [119, 118, 128, 104, 88, 56]), 0x400788ee1d834058070),
((.low 120 [119, 118, 116, 104, 88, 56]), 0x3c4770ec1d034058070),
((.low 120 [119, 118, 116, 128, 88, 56]), 0x400788ee1d83a058070),
((.low 120 [119, 118, 116, 128, 104, 56]), 0x400788ee1d83a068070),
((.low 120 [119, 118, 116, 128, 104, 88]), 0x400788ee1d83a0680b0),
((.up 121 [122, 113, 89]), 0x1ea3cc718b3),
((.up 122 [124, 126, 106]), 0x1fa3e47a8d5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows38OK : C6Projection.checkRows cut rows38 = true := by decide +kernel
private def rows39 : List C6Projection.Row := [((.up 122 [124, 126, 90]), 0x1fa3e47a8b5),
((.up 122 [124, 126, 58]), 0x1fa3e47a875),
((.up 122 [124, 106, 90]), 0x1f23d46a8b5),
((.up 122 [126, 90, 58]), 0x1fa3d45a875),
((.low 122 [121, 126, 114, 106, 90, 58]), 0x3f07a8f21c83505a074),
((.low 122 [121, 124, 126, 114, 106, 58]), 0x3f07c0f51e43906a074),
((.up 123 [124, 127, 107]), 0x1fe3e47b8d7),
((.up 123 [124, 127, 91]), 0x1fe3e47b8b7),
((.up 123 [124, 127, 59]), 0x1fe3e47b877),
((.up 123 [124, 107, 91]), 0x1f23dc6b8b7),
((.up 123 [124, 107, 59]), 0x1f23dc6b877),
((.up 123 [124, 91, 59]), 0x1f23dc5b877),
((.up 123 [127, 107, 91]), 0x1fe3dc6b8b7),
((.up 123 [127, 107, 59]), 0x1fe3dc6b877),
((.up 123 [127, 91, 59]), 0x1fe3dc5b877),
((.low 123 [121, 127, 115, 107, 91, 59]), 0x3f87b8f21cc3585b076),
((.low 123 [124, 121, 127, 115, 91, 59]), 0x3f87c0f71e43985b076),
((.low 123 [124, 121, 127, 115, 107, 59]), 0x3f87c0f71e43986b076),
((.up 124 [123, 122, 128]), 0x2023e47b8f5),
((.up 124 [123, 122, 116]), 0x1f23dc7a8e9),
((.up 124 [123, 128, 108]), 0x2023e47b8d9),
((.up 124 [123, 116, 92]), 0x1f23dc748b9),
((.up 124 [123, 108, 60]), 0x1f23dc6c879),
((.up 124 [122, 128, 108]), 0x2023e47a8d9),
((.up 124 [122, 116, 60]), 0x1f23d474879),
((.up 124 [122, 108, 60]), 0x1f23d46c879),
((.up 124 [116, 108, 92]), 0x1f23a46c8b9),
((.up 124 [116, 108, 60]), 0x1f23a46c879),
((.up 124 [116, 92, 60]), 0x1f23a45c879),
((.up 124 [108, 92, 60]), 0x1f23645c879),
((.low 124 [122, 128, 116, 108, 92, 60]), 0x4007c8f41d03605c078),
((.low 124 [123, 128, 116, 108, 92, 60]), 0x4007c8f61d03605c078)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows39OK : C6Projection.checkRows cut rows39 = true := by decide +kernel
private def rows40 : List C6Projection.Row := [((.low 124 [123, 122, 116, 108, 92, 60]), 0x3e47b0f41d03605c078),
((.low 124 [123, 122, 128, 108, 92, 60]), 0x4007c8f61e83605c078),
((.low 124 [123, 122, 128, 116, 92, 60]), 0x4007c8f61e83a05c078),
((.low 124 [123, 122, 128, 116, 108, 92]), 0x4007c8f61e83a06c0b8),
((.up 125 [126, 127, 109]), 0x1fe3f47d8db),
((.up 125 [126, 127, 93]), 0x1fe3f47d8bb),
((.up 125 [126, 109, 61]), 0x1fa3ec6d87b),
((.up 125 [126, 93, 61]), 0x1fa3ec5d87b),
((.low 125 [127, 121, 117, 109, 93, 61]), 0x3f87d8f21d43685d07a),
((.low 125 [126, 127, 121, 117, 93, 61]), 0x3f87e0fb1e43a85d07a),
((.low 125 [126, 127, 121, 117, 109, 61]), 0x3f87e0fb1e43a86d07a),
((.up 126 [125, 122, 94]), 0x1fa3ec7a8bd),
((.up 126 [122, 118, 94]), 0x1fa3d4768bd),
((.up 126 [122, 118, 62]), 0x1fa3d47687d),
((.up 126 [122, 110, 94]), 0x1fa3d46e8bd),
((.up 126 [122, 110, 62]), 0x1fa3d46e87d),
((.up 126 [122, 94, 62]), 0x1fa3d45e87d),
((.up 126 [118, 110, 94]), 0x1fa3b46e8bd),
((.up 126 [118, 110, 62]), 0x1fa3b46e87d),
((.up 126 [118, 94, 62]), 0x1fa3b45e87d),
((.up 126 [110, 94, 62]), 0x1fa3745e87d),
((.low 126 [128, 122, 118, 110, 94, 62]), 0x4007e8f41d83705e07c),
((.low 126 [125, 128, 118, 110, 94, 62]), 0x4007e8fa1d83705e07c),
((.low 126 [125, 128, 122, 110, 94, 62]), 0x4007e8fa1e83705e07c),
((.low 126 [125, 128, 122, 118, 94, 62]), 0x4007e8fa1e83b05e07c),
((.low 126 [125, 128, 122, 118, 110, 62]), 0x4007e8fa1e83b06e07c),
((.up 127 [128, 123, 63]), 0x4047f8f7),
((.up 127 [125, 119, 63]), 0x3fc7d8ef),
((.up 127 [125, 111, 95]), 0x1fe3ec6f8bf),
((.up 127 [125, 95, 63]), 0x3fc7d8bf),
((.up 127 [123, 119, 95]), 0x1fe3dc778bf),
((.up 127 [123, 119, 63]), 0x3fc7b8ef)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows40OK : C6Projection.checkRows cut rows40 = true := by decide +kernel
private def rows41 : List C6Projection.Row := [((.up 127 [123, 111, 95]), 0x1fe3dc6f8bf),
((.up 127 [123, 95, 63]), 0x3fc7b8bf),
((.up 127 [119, 111, 95]), 0x1fe3bc6f8bf),
((.up 127 [119, 111, 63]), 0x3fc778df),
((.up 127 [119, 95, 63]), 0x3fc778bf),
((.up 127 [111, 95, 63]), 0x3fc6f8bf),
((.up 128 [127, 126, 124]), 0x2023fc7e8f9),
((.up 128 [127, 126, 120]), 0x2023fc7e8f1),
((.up 128 [127, 126, 112]), 0x2023fc7e8e1),
((.up 128 [127, 126, 96]), 0x2023fc7e8c1),
((.up 128 [127, 124, 120]), 0x2023fc7c8f1),
((.up 128 [127, 124, 112]), 0x2023fc7c8e1),
((.up 128 [127, 124, 96]), 0x2023fc7c8c1),
((.up 128 [127, 120, 112]), 0x2023fc788e1),
((.up 128 [127, 120, 96]), 0x2023fc788c1),
((.up 128 [127, 112, 96]), 0x2023fc708c1),
((.up 128 [126, 124, 120]), 0x2023f47c8f1),
((.up 128 [126, 124, 112]), 0x2023f47c8e1),
((.up 128 [126, 124, 96]), 0x2023f47c8c1),
((.up 128 [126, 120, 112]), 0x2023f4788e1),
((.up 128 [126, 120, 96]), 0x2023f4788c1),
((.up 128 [126, 112, 96]), 0x2023f4708c1),
((.up 128 [124, 120, 112]), 0x2023e4788e1),
((.up 128 [124, 120, 96]), 0x2023e4788c1),
((.up 128 [124, 112, 96]), 0x2023e4708c1),
((.up 128 [120, 112, 96]), 0x2023c4708c1),
((.low 128 [127, 126, 124, 112, 96, 64]), 0x808fe1f83e0700c0),
((.nth 9 31 47), 0x708c112a18420815),
((.nth 9 31 55), 0x788c112a1c420815),
((.nth 10 20 31), 0x608ab12e10415817),
((.nth 10 31 47), 0x708c112e18420817),
((.nth 10 31 55), 0x788c112e1c420817)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows41OK : C6Projection.checkRows cut rows41 = true := by decide +kernel
private def rows42 : List C6Projection.Row := [((.nth 17 31 55), 0x788c114a1c420825),
((.nth 17 31 61), 0x7e8c114a1f420825),
((.nth 18 31 62), 0xff18229c20827),
((.nth 19 31 35), 0x648c115212420829),
((.nth 19 31 37), 0x668c115213420829),
((.nth 19 31 41), 0xd51822a420829),
((.nth 19 31 47), 0x708c115218420829),
((.nth 19 31 57), 0x7a8c11521d420829),
((.nth 19 31 59), 0x7c8c11521e420829),
((.nth 19 31 62), 0xff1822a420829),
((.nth 19 35 55), 0x788c91521c424829),
((.nth 19 41 55), 0xf11aa2a438829),
((.nth 19 55 59), 0x7c8f11521e438829),
((.nth 20 31 55), 0x788c11561c42082b),
((.nth 20 31 61), 0x7e8c11561f42082b),
((.nth 20 35 59), 0x7c8c91561e42482b),
((.nth 21 31 47), 0x708c115a1842082d),
((.nth 24 31 47), 0x708c116618420833),
((.nth 24 31 62), 0xff1822cc20833),
((.nth 25 31 55), 0x788c116a1c420835),
((.nth 26 31 47), 0x708c116e18420837),
((.nth 26 31 55), 0x788c116e1c420837),
((.nth 26 35 55), 0x788c916e1c424837),
((.nth 26 41 55), 0xf11aa2dc38837),
((.nth 29 35 55), 0x788c917a1c42483d),
((.nth 29 35 59), 0x7c8c917a1e42483d),
((.nth 31 35 37), 0x668c918213424841),
((.nth 31 35 41), 0xd519230424841),
((.nth 31 35 45), 0x6e8c918217424841),
((.nth 31 35 46), 0x6f8c918217c24841),
((.nth 31 35 47), 0x708c918218424841),
((.nth 31 35 55), 0x788c91821c424841)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows42OK : C6Projection.checkRows cut rows42 = true := by decide +kernel
private def rows43 : List C6Projection.Row := [((.nth 31 35 58), 0x7b8c91821dc24841),
((.nth 31 35 59), 0x7c8c91821e424841),
((.nth 31 35 61), 0x7e8c91821f424841),
((.nth 31 35 62), 0xff19230424841),
((.nth 31 37 47), 0x708cd18218426841),
((.nth 31 37 55), 0x788cd1821c426841),
((.nth 31 37 61), 0x7e8cd1821f426841),
((.nth 31 38 60), 0x7d8cf1821ec27841),
((.nth 31 41 47), 0xe11aa30430841),
((.nth 31 41 55), 0xf11aa30438841),
((.nth 31 41 61), 0xfd1aa3043e841),
((.nth 31 42 47), 0x708d71821842b841),
((.nth 31 45 55), 0x788dd1821c42e841),
((.nth 31 45 59), 0x7c8dd1821e42e841),
((.nth 31 46 47), 0x708df1821842f841),
((.nth 31 47 51), 0x748e11821a430841),
((.nth 31 47 53), 0x768e11821b430841),
((.nth 31 47 54), 0x778e11821bc30841),
((.nth 31 47 55), 0x788e11821c430841),
((.nth 31 47 59), 0x7c8e11821e430841),
((.nth 31 47 61), 0x7e8e11821f430841),
((.nth 31 47 62), 0xff1c230430841),
((.nth 31 53 59), 0x7c8ed1821e436841),
((.nth 31 55 57), 0x7a8f11821d438841),
((.nth 31 55 58), 0x7b8f11821dc38841),
((.nth 31 55 59), 0x7c8f11821e438841),
((.nth 31 55 60), 0x7d8f11821ec38841),
((.nth 31 55 61), 0x7e8f11821f438841),
((.nth 31 55 62), 0xff1e230438841),
((.nth 31 59 61), 0x7e8f91821f43c841),
((.nth 31 59 62), 0xff1f23043c841),
((.nth 31 61 62), 0xff1fa3043e841)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows43OK : C6Projection.checkRows cut rows43 = true := by decide +kernel
private def rows44 : List C6Projection.Row := [((.nth 35 37 55), 0x788cd1921c426849),
((.nth 35 41 55), 0xf11aa32438849),
((.nth 35 41 59), 0xf91aa3243c849),
((.nth 35 46 55), 0x788df1921c42f849),
((.nth 35 55 59), 0x7c8f11921e438849),
((.nth 37 41 55), 0xf11aa3343884d),
((.nth 37 47 55), 0x788e119a1c43084d),
((.nth 38 55 62), 0xff1e233c3884f),
((.nth 47 55 62), 0xff1e238438861),
((.nth 47 59 62), 0xff1f23843c861),
((.nth 55 59 62), 0xff1f23c43c871),
((.pair 4 0 32 1), 0xb),
((.pair 4 1 32 1), 0x8b),
((.pair 8 0 32 1), 0x13),
((.pair 8 1 32 1), 0x93),
((.pair 11 0 32 1), 0x18),
((.pair 11 0 59 0), 0x3e03c018),
((.pair 16 0 32 1), 0x23),
((.pair 16 1 32 1), 0xa3),
((.pair 19 0 32 1), 0x54028),
((.pair 19 0 35 0), 0x1902a024028),
((.pair 19 0 59 0), 0x1f02a03c028),
((.pair 21 0 25 0), 0x1682b01a02c),
((.pair 21 0 32 1), 0x5602c),
((.pair 21 0 37 0), 0x1982b02602c),
((.pair 21 0 55 0), 0x1e02b03802c),
((.pair 22 0 32 1), 0x5702e),
((.pair 25 0 32 1), 0x5a034),
((.pair 25 0 59 0), 0x1f02d03c034),
((.pair 26 0 32 1), 0x5b036),
((.pair 31 0 32 1), 0x60040),
((.pair 32 1 35 0), 0x64048)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows44OK : C6Projection.checkRows cut rows44 = true := by decide +kernel
private def rows45 : List C6Projection.Row := [((.pair 32 1 37 0), 0x6604c),
((.pair 32 1 38 0), 0x6704e),
((.pair 32 1 42 0), 0x6b056),
((.pair 32 1 47 0), 0x70060),
((.pair 32 1 55 0), 0x78070),
((.pair 32 1 59 0), 0x7c078),
((.pair 32 1 61 0), 0x7e07c),
((.pair 35 0 42 0), 0x1ac3202b048),
((.pair 35 0 59 0), 0x1f03203c048),
((.pair 37 0 55 0), 0x1e03303804c),
((.pair 38 0 42 0), 0x1ac3382b04e),
((.hole 3), 0x82044008),
((.firstc false 1 3), 0x155209),
((.hole 5), 0x8304600c),
((.stayc false 2 1), 0x15f2ab),
((.firstc false 2 5), 0x15f20d),
((.stayc false 3 1), 0x1692bf),
((.hole 9), 0x8504a014),
((.stayc false 4 1), 0x1732d3),
((.incc false 4 2 9), 0xba169a15),
((.stayc false 5 1), 0x17d2e7),
((.stayc false 5 2), 0x17e2e9),
((.stayc false 6 1), 0x1872fb),
((.stayc false 6 2), 0x1882fd),
((.hole 15), 0x88050020),
((.firstc false 7 15), 0x191221),
((.stayc false 7 2), 0x192311),
((.incc false 7 2 15), 0xc9187a21),
((.stayc false 8 1), 0x19b323),
((.stayc false 8 2), 0x19c325),
((.stayc false 9 1), 0x1a5337),
((.stayc false 9 2), 0x1a6339)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows45OK : C6Projection.checkRows cut rows45 = true := by decide +kernel
private def rows46 : List C6Projection.Row := [((.stayc false 10 1), 0x1af34b),
((.stayc false 10 2), 0x1b034d),
((.hole 23), 0x8c058030),
((.incc false 11 2 23), 0xdd1afa31),
((.incc false 11 3 23), 0xdd9b0a31),
((.stayc false 12 2), 0x1c4375),
((.stayc false 12 3), 0x1c5377),
((.hole 27), 0x8e05c038),
((.incc false 13 3 27), 0xe79c4a39),
((.incc false 13 4 27), 0xe81c5a39),
((.stayc false 14 3), 0x1d939f),
((.stayc false 14 4), 0x1da3a1),
((.stayc false 15 3), 0x1e33b3),
((.stayc false 15 4), 0x1e43b5),
((.hole 33), 0x91062044),
((.incc false 16 4 33), 0xf71e3a45),
((.incc false 16 5 33), 0xf79e4a45),
((.hole 34), 0x91863046),
((.stayc false 17 4), 0x1f83dd),
((.stayc false 17 5), 0x1f93df),
((.incc false 17 6 34), 0xfd1efa47),
((.hole 36), 0x9286504a),
((.stayc false 18 4), 0x2023f1),
((.stayc false 18 6), 0x2043f5),
((.incc false 18 6 36), 0x1021f9a4b),
((.incc false 18 7 36), 0x1029faa4b),
((.hole 39), 0x94068050),
((.incc false 19 5 39), 0x106a02a51),
((.incc false 19 7 39), 0x107a04a51),
((.incc false 19 8 39), 0x108205a51),
((.hole 40), 0x94869052),
((.incc false 20 6 40), 0x10c20da53)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows46OK : C6Projection.checkRows cut rows46 = true := by decide +kernel
private def rows47 : List C6Projection.Row := [((.stayc false 20 7), 0x21941f),
((.incc false 20 8 40), 0x10d20fa53),
((.incc false 20 9 40), 0x10da10a53),
((.hole 43), 0x9606c058),
((.stayc false 21 7), 0x223433),
((.incc false 21 7 43), 0x111a18a59),
((.stayc false 21 9), 0x225437),
((.incc false 21 9 43), 0x112a1aa59),
((.hole 45), 0x9706e05c),
((.stayc false 22 7), 0x22d447),
((.incc false 22 8 45), 0x117223a5d),
((.stayc false 22 9), 0x22f44b),
((.hole 46), 0x9786f05e),
((.stayc false 23 7), 0x23745b),
((.stayc false 23 8), 0x23845d),
((.incc false 23 8 46), 0x11c22da5f),
((.stayc false 23 9), 0x23945f),
((.stayc false 24 7), 0x24146f),
((.stayc false 24 8), 0x242471),
((.stayc false 24 9), 0x243473),
((.hole 51), 0x9a074068),
((.stayc false 25 8), 0x24c485),
((.incc false 25 8 51), 0x126241a69),
((.stayc false 25 9), 0x24d487),
((.incc false 25 9 51), 0x126a42a69),
((.stayc false 26 8), 0x256499),
((.stayc false 26 9), 0x25749b),
((.stayc false 27 8), 0x2604ad),
((.stayc false 27 9), 0x2614af),
((.hole 57), 0x9d07a074),
((.stayc false 28 8), 0x26a4c1),
((.stayc false 28 9), 0x26b4c3)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows47OK : C6Projection.checkRows cut rows47 = true := by decide +kernel
private def rows48 : List C6Projection.Row := [((.incc false 28 9 57), 0x135a60a75),
((.stayc false 29 8), 0x2744d5),
((.stayc false 29 9), 0x2754d7),
((.hole 60), 0x9e87d07a),
((.stayc false 30 9), 0x27f4eb),
((.incc false 30 9 60), 0x13fa74a7b),
((.hole 63), 0x140100),
((.incc false 31 10 63), 0x14527fa81),
((.capc false), 0x515),
((.hole 1), 0x81042004),
((.firstc true 0 1), 0x295205),
((.hole 2), 0x81843006),
((.stayc true 1 1), 0x29f52b),
((.firstc true 1 2), 0x29f207),
((.incc true 1 2 2), 0x150295a07),
((.hole 4), 0x8284500a),
((.incc true 2 2 4), 0x15529fa0b),
((.incc true 2 3 4), 0x155aa0a0b),
((.stayc true 3 2), 0x2b4555),
((.stayc true 3 3), 0x2b5557),
((.hole 8), 0x84849012),
((.incc true 4 3 8), 0x15fab4a13),
((.incc true 4 4 8), 0x1602b5a13),
((.stayc true 5 3), 0x2c957f),
((.stayc true 5 4), 0x2ca581),
((.hole 13), 0x8704e01c),
((.stayc true 6 3), 0x2d3593),
((.stayc true 6 4), 0x2d4595),
((.incc true 6 4 13), 0x16a2c9a1d),
((.incc true 6 5 13), 0x16aacaa1d),
((.hole 14), 0x8784f01e),
((.stayc true 7 3), 0x2dd5a7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows48OK : C6Projection.checkRows cut rows48 = true := by decide +kernel
private def rows49 : List C6Projection.Row := [((.stayc true 7 4), 0x2de5a9),
((.incc true 7 4 14), 0x16f2d3a1f),
((.stayc true 7 5), 0x2df5ab),
((.incc true 7 5 14), 0x16fad4a1f),
((.incc true 7 6 14), 0x1702d5a1f),
((.hole 16), 0x88851022),
((.incc true 8 4 16), 0x1742dda23),
((.incc true 8 5 16), 0x174adea23),
((.incc true 8 6 16), 0x1752dfa23),
((.incc true 8 7 16), 0x175ae0a23),
((.stayc true 9 4), 0x2f25d1),
((.stayc true 9 5), 0x2f35d3),
((.stayc true 9 6), 0x2f45d5),
((.stayc true 9 7), 0x2f55d7),
((.stayc true 10 4), 0x2fc5e5),
((.stayc true 10 5), 0x2fd5e7),
((.stayc true 10 6), 0x2fe5e9),
((.stayc true 10 7), 0x2ff5eb),
((.stayc true 11 4), 0x3065f9),
((.stayc true 11 5), 0x3075fb),
((.stayc true 11 6), 0x3085fd),
((.stayc true 11 7), 0x3095ff),
((.stayc true 12 4), 0x31060d),
((.stayc true 12 5), 0x31160f),
((.stayc true 12 6), 0x312611),
((.stayc true 12 7), 0x313613),
((.stayc true 13 4), 0x31a621),
((.stayc true 13 5), 0x31b623),
((.stayc true 13 6), 0x31c625),
((.stayc true 13 7), 0x31d627),
((.hole 28), 0x8e85d03a),
((.incc true 14 5 28), 0x192b1aa3b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows49OK : C6Projection.checkRows cut rows49 = true := by decide +kernel
private def rows50 : List C6Projection.Row := [((.stayc true 14 6), 0x326639),
((.incc true 14 6 28), 0x19331ba3b),
((.stayc true 14 7), 0x32763b),
((.incc true 14 7 28), 0x193b1ca3b),
((.stayc true 15 5), 0x32f64b),
((.stayc true 15 6), 0x33064d),
((.stayc true 15 7), 0x33164f),
((.stayc true 16 5), 0x33965f),
((.stayc true 16 6), 0x33a661),
((.stayc true 16 7), 0x33b663),
((.stayc true 17 5), 0x343673),
((.stayc true 17 6), 0x344675),
((.stayc true 17 7), 0x345677),
((.stayc true 18 5), 0x34d687),
((.stayc true 18 6), 0x34e689),
((.stayc true 18 7), 0x34f68b),
((.stayc true 19 5), 0x35769b),
((.stayc true 19 6), 0x35869d),
((.stayc true 19 7), 0x35969f),
((.stayc true 20 5), 0x3616af),
((.stayc true 20 6), 0x3626b1),
((.stayc true 20 7), 0x3636b3),
((.stayc true 21 5), 0x36b6c3),
((.stayc true 21 6), 0x36c6c5),
((.stayc true 21 7), 0x36d6c7),
((.hole 44), 0x9686d05a),
((.stayc true 22 6), 0x3766d9),
((.incc true 22 6 44), 0x1bb36ba5b),
((.stayc true 22 7), 0x3776db),
((.incc true 22 7 44), 0x1bbb6ca5b),
((.stayc true 23 6), 0x3806ed),
((.stayc true 23 7), 0x3816ef)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows50OK : C6Projection.checkRows cut rows50 = true := by decide +kernel
private def rows51 : List C6Projection.Row := [((.hole 49), 0x99072064),
((.stayc true 24 7), 0x38b703),
((.incc true 24 7 49), 0x1c5b80a65),
((.incc true 24 8 49), 0x1c6381a65),
((.hole 50), 0x99873066),
((.stayc true 25 8), 0x396719),
((.incc true 25 8 50), 0x1cb38ba67),
((.incc true 25 9 50), 0x1cbb8ca67),
((.hole 52), 0x9a87506a),
((.stayc true 26 9), 0x3a172f),
((.incc true 26 9 52), 0x1d0b96a6b),
((.incc true 26 10 52), 0x1d1397a6b),
((.stayc true 27 9), 0x3ab743),
((.stayc true 27 10), 0x3ac745),
((.hole 56), 0x9c879072),
((.stayc true 28 10), 0x3b6759),
((.incc true 28 10 56), 0x1db3aba73),
((.stayc true 29 10), 0x3c076d),
((.stayc true 30 10), 0x3ca781),
((.stayc true 31 10), 0x3d4795),
((.capc true), 0x7a9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows51OK : C6Projection.checkRows cut rows51 = true := by decide +kernel
private def rows : List C6Projection.Row := (((((rows0 ++ (rows1 ++ rows2)) ++ (rows3 ++ (rows4 ++ rows5))) ++ ((rows6 ++ (rows7 ++ rows8)) ++ ((rows9 ++ rows10) ++ (rows11 ++ rows12)))) ++ (((rows13 ++ (rows14 ++ rows15)) ++ (rows16 ++ (rows17 ++ rows18))) ++ ((rows19 ++ (rows20 ++ rows21)) ++ ((rows22 ++ rows23) ++ (rows24 ++ rows25))))) ++ ((((rows26 ++ (rows27 ++ rows28)) ++ (rows29 ++ (rows30 ++ rows31))) ++ ((rows32 ++ (rows33 ++ rows34)) ++ ((rows35 ++ rows36) ++ (rows37 ++ rows38)))) ++ (((rows39 ++ (rows40 ++ rows41)) ++ (rows42 ++ (rows43 ++ rows44))) ++ ((rows45 ++ (rows46 ++ rows47)) ++ ((rows48 ++ rows49) ++ (rows50 ++ rows51))))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK : C6Projection.checkRows cut rows = true := (C6Projection.checkJoin cut ((((rows0 ++ (rows1 ++ rows2)) ++ (rows3 ++ (rows4 ++ rows5))) ++ ((rows6 ++ (rows7 ++ rows8)) ++ ((rows9 ++ rows10) ++ (rows11 ++ rows12)))) ++ (((rows13 ++ (rows14 ++ rows15)) ++ (rows16 ++ (rows17 ++ rows18))) ++ ((rows19 ++ (rows20 ++ rows21)) ++ ((rows22 ++ rows23) ++ (rows24 ++ rows25))))) ((((rows26 ++ (rows27 ++ rows28)) ++ (rows29 ++ (rows30 ++ rows31))) ++ ((rows32 ++ (rows33 ++ rows34)) ++ ((rows35 ++ rows36) ++ (rows37 ++ rows38)))) ++ (((rows39 ++ (rows40 ++ rows41)) ++ (rows42 ++ (rows43 ++ rows44))) ++ ((rows45 ++ (rows46 ++ rows47)) ++ ((rows48 ++ rows49) ++ (rows50 ++ rows51))))) (C6Projection.checkJoin cut (((rows0 ++ (rows1 ++ rows2)) ++ (rows3 ++ (rows4 ++ rows5))) ++ ((rows6 ++ (rows7 ++ rows8)) ++ ((rows9 ++ rows10) ++ (rows11 ++ rows12)))) (((rows13 ++ (rows14 ++ rows15)) ++ (rows16 ++ (rows17 ++ rows18))) ++ ((rows19 ++ (rows20 ++ rows21)) ++ ((rows22 ++ rows23) ++ (rows24 ++ rows25)))) (C6Projection.checkJoin cut ((rows0 ++ (rows1 ++ rows2)) ++ (rows3 ++ (rows4 ++ rows5))) ((rows6 ++ (rows7 ++ rows8)) ++ ((rows9 ++ rows10) ++ (rows11 ++ rows12))) (C6Projection.checkJoin cut (rows0 ++ (rows1 ++ rows2)) (rows3 ++ (rows4 ++ rows5)) (C6Projection.checkJoin cut rows0 (rows1 ++ rows2) rows0OK (C6Projection.checkJoin cut rows1 rows2 rows1OK rows2OK)) (C6Projection.checkJoin cut rows3 (rows4 ++ rows5) rows3OK (C6Projection.checkJoin cut rows4 rows5 rows4OK rows5OK))) (C6Projection.checkJoin cut (rows6 ++ (rows7 ++ rows8)) ((rows9 ++ rows10) ++ (rows11 ++ rows12)) (C6Projection.checkJoin cut rows6 (rows7 ++ rows8) rows6OK (C6Projection.checkJoin cut rows7 rows8 rows7OK rows8OK)) (C6Projection.checkJoin cut (rows9 ++ rows10) (rows11 ++ rows12) (C6Projection.checkJoin cut rows9 rows10 rows9OK rows10OK) (C6Projection.checkJoin cut rows11 rows12 rows11OK rows12OK)))) (C6Projection.checkJoin cut ((rows13 ++ (rows14 ++ rows15)) ++ (rows16 ++ (rows17 ++ rows18))) ((rows19 ++ (rows20 ++ rows21)) ++ ((rows22 ++ rows23) ++ (rows24 ++ rows25))) (C6Projection.checkJoin cut (rows13 ++ (rows14 ++ rows15)) (rows16 ++ (rows17 ++ rows18)) (C6Projection.checkJoin cut rows13 (rows14 ++ rows15) rows13OK (C6Projection.checkJoin cut rows14 rows15 rows14OK rows15OK)) (C6Projection.checkJoin cut rows16 (rows17 ++ rows18) rows16OK (C6Projection.checkJoin cut rows17 rows18 rows17OK rows18OK))) (C6Projection.checkJoin cut (rows19 ++ (rows20 ++ rows21)) ((rows22 ++ rows23) ++ (rows24 ++ rows25)) (C6Projection.checkJoin cut rows19 (rows20 ++ rows21) rows19OK (C6Projection.checkJoin cut rows20 rows21 rows20OK rows21OK)) (C6Projection.checkJoin cut (rows22 ++ rows23) (rows24 ++ rows25) (C6Projection.checkJoin cut rows22 rows23 rows22OK rows23OK) (C6Projection.checkJoin cut rows24 rows25 rows24OK rows25OK))))) (C6Projection.checkJoin cut (((rows26 ++ (rows27 ++ rows28)) ++ (rows29 ++ (rows30 ++ rows31))) ++ ((rows32 ++ (rows33 ++ rows34)) ++ ((rows35 ++ rows36) ++ (rows37 ++ rows38)))) (((rows39 ++ (rows40 ++ rows41)) ++ (rows42 ++ (rows43 ++ rows44))) ++ ((rows45 ++ (rows46 ++ rows47)) ++ ((rows48 ++ rows49) ++ (rows50 ++ rows51)))) (C6Projection.checkJoin cut ((rows26 ++ (rows27 ++ rows28)) ++ (rows29 ++ (rows30 ++ rows31))) ((rows32 ++ (rows33 ++ rows34)) ++ ((rows35 ++ rows36) ++ (rows37 ++ rows38))) (C6Projection.checkJoin cut (rows26 ++ (rows27 ++ rows28)) (rows29 ++ (rows30 ++ rows31)) (C6Projection.checkJoin cut rows26 (rows27 ++ rows28) rows26OK (C6Projection.checkJoin cut rows27 rows28 rows27OK rows28OK)) (C6Projection.checkJoin cut rows29 (rows30 ++ rows31) rows29OK (C6Projection.checkJoin cut rows30 rows31 rows30OK rows31OK))) (C6Projection.checkJoin cut (rows32 ++ (rows33 ++ rows34)) ((rows35 ++ rows36) ++ (rows37 ++ rows38)) (C6Projection.checkJoin cut rows32 (rows33 ++ rows34) rows32OK (C6Projection.checkJoin cut rows33 rows34 rows33OK rows34OK)) (C6Projection.checkJoin cut (rows35 ++ rows36) (rows37 ++ rows38) (C6Projection.checkJoin cut rows35 rows36 rows35OK rows36OK) (C6Projection.checkJoin cut rows37 rows38 rows37OK rows38OK)))) (C6Projection.checkJoin cut ((rows39 ++ (rows40 ++ rows41)) ++ (rows42 ++ (rows43 ++ rows44))) ((rows45 ++ (rows46 ++ rows47)) ++ ((rows48 ++ rows49) ++ (rows50 ++ rows51))) (C6Projection.checkJoin cut (rows39 ++ (rows40 ++ rows41)) (rows42 ++ (rows43 ++ rows44)) (C6Projection.checkJoin cut rows39 (rows40 ++ rows41) rows39OK (C6Projection.checkJoin cut rows40 rows41 rows40OK rows41OK)) (C6Projection.checkJoin cut rows42 (rows43 ++ rows44) rows42OK (C6Projection.checkJoin cut rows43 rows44 rows43OK rows44OK))) (C6Projection.checkJoin cut (rows45 ++ (rows46 ++ rows47)) ((rows48 ++ rows49) ++ (rows50 ++ rows51)) (C6Projection.checkJoin cut rows45 (rows46 ++ rows47) rows45OK (C6Projection.checkJoin cut rows46 rows47 rows46OK rows47OK)) (C6Projection.checkJoin cut (rows48 ++ rows49) (rows50 ++ rows51) (C6Projection.checkJoin cut rows48 rows49 rows48OK rows49OK) (C6Projection.checkJoin cut rows50 rows51 rows50OK rows51OK))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rowsWords : rows.map Prod.snd = rootWords := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem close {p : Wedge.Path} {w d : List Nat} (hs : Wedge.Sheet p 6 w d) (hc : Higher.crossings p = 6)
    (sub : C6Projection.root ⊆ d) (hf : ∀ k, cut.testBit k = true → Higher.Six.model p d w (k/2) ≠ (k%2 == 0)) : False := by
  have r := C6Projection.rowsSound hs hc sub cut rows rowsOK hf
  rw [rowsWords] at r
  have claims : Replay.Claims (Higher.Six.model p d w) store :=
    C6Projection.mkClaims 11 rootWords (by decide +kernel) r
  have good := ReplayFast.good4_fromStore2 (Replay.init claims)
  obtain ⟨i,hi,_⟩ := ReplayFast.finish_target 6 16 good prog cert
  simp at hi
end Case0

end C6R7Projected
open C6R7Projected
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R3_H2_R1_H1_R1_H2_R1.H1 := by
  intro z w d h
  obtain ⟨w',d',hs,hc,sub⟩ := C6Projection.sheetZ z w d h
  dsimp only
  intro h42 h76 h63 h64 h97
  have m42 : Higher.Six.model (C6Projection.ofZ z) d' w' 42 = true := (C6Projection.modelSeenZ z d' w' 42 (by decide)).mpr h42
  have m76 : Higher.Six.model (C6Projection.ofZ z) d' w' 76 = false := Bool.eq_false_iff.mpr (fun e => h76 ((C6Projection.modelSeenZ z d' w' 76 (by decide)).mp e))
  have m63 : Higher.Six.model (C6Projection.ofZ z) d' w' 63 = true := (C6Projection.modelSeenZ z d' w' 63 (by decide)).mpr h63
  have m64 : Higher.Six.model (C6Projection.ofZ z) d' w' 64 = false := Bool.eq_false_iff.mpr (fun e => h64 ((C6Projection.modelSeenZ z d' w' 64 (by decide)).mp e))
  have m97 : Higher.Six.model (C6Projection.ofZ z) d' w' 97 = true := (C6Projection.modelSeenZ z d' w' 97 (by decide)).mpr h97
  apply Case0.close hs hc sub
  intro k hk
  change (0x8000000000100000180000000002000000000000000000000 : Nat).testBit k = true at hk
  rw [show (0x8000000000100000180000000002000000000000000000000 : Nat) = (2^85) ||| ((2^152) ||| ((2^127) ||| ((2^128) ||| ((2^195))))) by decide +kernel] at hk
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl <;> simp [m42,m76,m63,m64,m97]
