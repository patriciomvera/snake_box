import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  | 0, xs => .tip (Replay.readBits 40 (xs.headD 0))
  | _+1, [] => .tip 0
  | _+1, [a] => .tip (Replay.readBits 40 a)
  | d+1, a::b::t => .fork (mkStore d (evens (a::b::t))) (mkStore d (evens (b::t)))
end C6Projection
namespace C6R7LiteralCase0
def rootWords : List Nat := [0x2,0x82,0x1a,0x9a,0x62,0xe2,0x10,0x90,0x10601c02803,0x2041081101201401802003,0x10a20c02803,0x2a02402803,0x4a05402803,0x8a05402803,0x2082102202402803004005,0x4e03c03803,0x8e03c03803,0x4e05c03803,0x8e09c03803,0x20c2182302602c03804007,0x5204404807,0x9204404807,0x5204404805,0x9204404805,0x5206408809,0x9206408809,0x920a408809,0x12222408809,0x9606c05803,0x3a04406805,0x5a04406805,0x9a04406805,0x5a0740880d,0x9a0740880d,0x9a0b40880d,0x2182302602c03803405004,0x1222340880d,0x86903,0x3e04407807,0x5e04407807,0x9e04407807,0x5e07c0880f,0x9e07c0880f,0x9e0bc0880f,0x21c2382702e03c03c05006,0x12223c0880f,0x87903,0x1220440780d,0x12204407809,0x1220840880f,0x1221440880f,0x12204406809,0x1220840880d,0x1220c40880d,0x1221440880d,0x12208408809,0x1220c408809,0x1220c410811,0x12214410811,0x12214418811,0x2201401802002203806008,0x14224410811,0x16224418811,0x1a224428811,0x3605c09803,0x6606c09803,0x640a805,0xd40c815,0x2540c815,0x740a805,0xd40e815,0x2540e815,0xd40a805,0x2540a805,0x2541a815,0x2282501a01c03005409004,0x2540c815,0x1d41a815,0x8a903,0xae0dc0c817,0xae07c0b807,0xae0dc0b807,0x12e15c1b817,0x22c2582b03603c05c09006,0x22c2581b01e03005c09006,0xee15c1b817,0x8b903,0xe40c809,0x2301601c0200320580a008,0x13607c0e81b,0x1360ec0e81b,0x13616c0e81b,0x1360ec0f81b,0x2341681d01e03806c0900a,0x13a26c0e81b,0x13e26c0f81b,0x17626c1d81b,0x1b626c2d81b,0x8d903,0x8d915,0x7a0740d80d,0x2382702e03c0400740a00c,0x7e07c0d80f,0x23c2782f03e04007c0b00e,0x820840f811,0x820840e811,0x820840c811,0xc210410811,0xc609c11803,0xc60cc11803,0x6a0b414825,0x5a0a412805,0xca0b414825,0x14a0b414825,0x6a0a412805,0xca0d414825,0x14a0d414825,0xca0a412805,0x6a0b412805,0xca0d416825,0x14a0d416825,0xca0d412805,0x2482903203405809411004,0x2482903203405009411004,0x2482903202c05009411004,0x2482901a02c05009411004,0x92903,0x9290d,0x6e0bc14827,0x5e0a413807,0x14e0bc14827,0x6e0a413807,0xce0dc14827,0x14e0dc14827,0xce0a413807,0x14e19c14827,0x14e0dc17827,0x24c2983303605c09c11006,0x24c2983303605009c11006,0x24c2981b02e05009c11006,0x720dc14827,0x93903,0x93917,0x9391b,0x720a413825,0xd20e414827,0xd20e414825,0x1521a41c829,0x2502a0340380600a412008,0x2502a0340380600a413008,0x2502a03403005209812008,0x2502a01c03005209812008,0x2501a01c03005209812008,0x94905,0x94911,0x760bc1682b,0xd60bc1682b,0x1560ec1682b,0x1560ec1782b,0x1561ac1782b,0x2542a83503a0580ac1100a,0xda1ac1682b,0x7a0b415825,0x7a0b41580d,0xda0f41682b,0xda0b41580d,0x7a0b41280d,0xda0f416825,0x15a1b41e82d,0x2582b03603c0600b41200c,0x2582b03603c05a0a81200c,0x2582b03603c0600b41500c,0x2582b03603005a0a81200c,0x2582b03603c0600b415024,0x2582b01e03005a0a81200c,0xfa1b41e82d,0x96929,0x7e0bc15827,0xde0bc15827,0xde0fc1782b,0xde0fc17827,0x25c2b83703e0600bc1300e,0x25c2b83703e0600bc1500e,0x25c2b83703005e0a81300e,0x25c2b83703e0600bc15026,0xfe1bc1f82f,0x97929,0x620bc14811,0x820c417811,0xe20c417811,0x620b414811,0x820c416811,0xe20c416811,0x820c414811,0xe20c414811,0xe210418811,0xe60dc1a833,0x1660dc1a833,0x7a0d419815,0x7a0d412815,0x2682d03a03c0700d412014,0x2682d03a03c0700d419014,0x2682d03a03c0700d419024,0x820f41c835,0x9a929,0x9a92d,0x7e0dc19827,0xee0fc1b833,0xee0dc19827,0x7e0dc13817,0xee0fc1b827,0xee0dc13817,0x16e1dc1b827,0x26c2d83b03e06e0c813016,0x26c2d83b03e0700dc13016,0x26c2d83b03806e0c813016,0x26c2d83b03e0700dc19016,0x820fc1c837,0xf21dc1c837,0x820e41b835,0xf20e41b835,0x820e41b829,0x820e41b819,0xf21041c837,0x820e41a829,0x820e41a819,0xf21041c835,0xf20e41a829,0x820e414819,0xf21041c829,0x1721041c829,0xf21041c819,0x1721e420839,0x2702e03c03906c0d014018,0x1021e420839,0x9c903,0x7e0f41d81b,0xf60f41d81b,0x7e0ec1581b,0xf60fc1d81b,0x820f41d835,0x820f41d82d,0xfa1041e83b,0x820f41a82d,0x820f41a81d,0xfa1041e835,0x17a1041e835,0x820f41681d,0xfa1041e82d,0x17a1041e82d,0xfa1041e81d,0x17a1f42083d,0xfa0f41a82d,0xfa0f41681d,0x2782f03e03d0740d01601c,0x1021f42083d,0x820fc1d837,0x820fc1d82f,0xfe1041f83b,0x820fc1b82f,0x820fc1b81f,0xfe1041f837,0x17e1041f837,0x820fc1781f,0xfe1041f82f,0xfe1041f81f,0x17e1fc2083f,0xfe0fc1d82f,0xfe0fc1b82f,0x17e1fc1f837,0xfe0fc1781f,0x27c2f83f03f0740d81701e,0x1021fc2083f,0x9f903,0x820fc1e839,0x820fc1e821,0x820fc1c821,0x1021041f821,0x820f41c821,0x1021041e821,0x1021041c821,0x500400410780e018020,0x5004004107c0e018020,0x5004004107c0f018020,0x5004004107c0f01c020,0x5004004107c0f01c030,0x5002083e0780e018020,0x2802002083e0780e018020,0xa0907,0xa0911,0xa091d,0xa091f,0xa0929,0xa092d,0xa092f,0xa0935,0xa0937,0x13424845,0x19424845,0x12422805,0x13422805,0x19422805,0x16424845,0xae13c24847,0xce13c24847,0x9e12423807,0xce15c24847,0xae12423807,0xae13c23807,0x28c3183305609c11c21006,0xa3903,0xd212423845,0xb212423809,0xd212423809,0x19212423809,0xd212422809,0x19212422809,0xd216424809,0x290320340580a012422008,0x290320340580a012423008,0x2903203405009211822008,0x2903202c05009211822008,0x290320340580a012423044,0x2901a02c05009211822008,0xa4905,0xa4907,0xa4911,0xa4919,0xa491d,0xa491f,0xa4929,0xa492d,0xa492f,0xa4935,0xa4937,0xa4941,0xb613c2684b,0xd613c2684b,0x2943283505a09c12c2100a,0x2943283505a09812c2100a,0xa5903,0xa591b,0xa5927,0xba13425845,0xda1742684b,0xda1342580d,0x19a1b42684b,0xda1742680d,0x2983303605c0a01342200c,0x2983303605c0a01342500c,0x2983303605009a1282200c,0x2983302e05009a1282200c,0x2983303605c0a013425044,0x2981b02e05009a1282200c,0xa6911,0xa6929,0xa692d,0xa692f,0xa6941,0xa6949,0xbe13c25847,0xde13c25847,0x9e12c2380f,0xde17c2784b,0xbe13c2580f,0xde13c2580f,0xde17c27847,0xde13c2380f,0x19e1bc27847,0x29c3383705e0a013c2300e,0x29c3383705e0a013c2500e,0x29c3383705009e1282300e,0x29c3382f05009e1282300e,0x29c3383705e0a013c25046,0x29c1b82f05009e1282300e,0xfe1bc2f84f,0xa7911,0xa792d,0xa792f,0xa7941,0xa7949,0xa794d,0xa213c26811,0xa213c24811,0xc214427811,0xe214427811,0xa213424811,0xc214426811,0xe214426811,0xc214424811,0xe214424811,0xe218428811,0x16c2b853,0x1cc2b853,0x1cc2d853,0x2a43483905a0ac14c21012,0xa9903,0x17429845,0x1d42e853,0x1d429845,0x1d42e845,0x5506a0740b816022014,0x5506a0740b814822014,0x5506a0740b014822014,0x5506a0740b816029014,0x5506a05c0b014822014,0x5506a0740b816029044,0x5503a05c0b014822014,0x1842e859,0xaa941,0xaa949,0xaa94d,0xbe15c29847,0xee17c2b853,0xee15c29847,0xae14c23817,0x1ae15c29847,0xee15c29817,0x1ae1dc2b853,0xee17c2b847,0x1ae17c2b847,0x2ac3583b05e0b015c23016,0x2ac3583b05e0b015c29016,0x2ac3582f0580ae14823016,0x2ac3583b05e0b015c29046,0x2ac1d82f0580ae14823016,0xfe1dc2f857,0xab937,0xab949,0x1842c857,0x1642b849,0x1e42c857,0x3642c857,0xf21842c857,0xf21642b849,0x1842c849,0x1e430859,0x1842c819,0x36430859,0x1e42c849,0x16424819,0x3642c849,0x1e42c819,0x3643c859,0xf21842c849,0xf61742d81b,0xf617c2d81b,0xf616c2981b,0xf616c2581b,0x2b43683d05e0b816c2904a,0xad94d,0x1842e85b,0x1742d84d,0x1f42e85b,0x1842e84d,0x1f43085d,0x1842e81d,0x3743085d,0xfa1842e84d,0x1f42e84d,0x1742681d,0x3742e84d,0x1f42e81d,0x3743e85d,0x1ba1f42e84d,0xc217c2d857,0xc217c2d84f,0xfe1842f85b,0xc217c2b84f,0xfe1842f857,0xc217c2b81f,0x1be1842f857,0xfe1842f84f,0x1be1842f84f,0xfe1842f81f,0x1be1fc3085f,0xbe16c2b84f,0xfe17c2d857,0xfe17c2b84f,0xbe15c2781f,0xfe17c2b81f,0x1be1fc2f857,0xfe17c2781f,0x1be1fc2f84f,0x1c237c3085f,0x2c0380400610b816028020,0x2c0380400610bc16028020,0x2c0380400610bc17028020,0x2c0380400610bc1702c020,0x2c03803085e0b816028020,0x2c0380400610bc1702c050,0x2c02003085e0b816028020,0xb0905,0xb0907,0xb0911,0xb0919,0xb091f,0xb0929,0xb092d,0xb092f,0xb0935,0xb0937,0xb0941,0xb0949,0xb094d,0xb094f,0xb0955,0xb0957,0xb095b,0x1c619c32863,0x1c61ac32863,0x1c61cc32863,0x1c61ac33863,0x1c61cc33863,0x1c61cc35863,0x2c41c8350660c818c21022,0x1ca38c32863,0xb1903,0xb191b,0xb1925,0xb1927,0xb192b,0xb193d,0xb193f,0xb1947,0xb194b,0xb1953,0xda1a432863,0xea1b432863,0xda19431825,0x2c83903a06c0d019422024,0xb2941,0xb2949,0xb2961,0xde1a433863,0xee1bc33863,0xde19c31847,0xde19c31827,0xee19c31847,0xce18c23827,0x2cc3983b06e0d019c23026,0xb3949,0xb3961,0xf21c434867,0xe21a433849,0xf21a433849,0xd219c24829,0xf21c434865,0xe21a432849,0xf21a432849,0xd219424829,0xf21c434849,0xf21c434829,0x1d21e438869,0xe21a424829,0x1d21c434849,0x1d21c434829,0xf21a424829,0x1d21e434849,0x1d21e434829,0x1d21a424829,0x1e23a438869,0xde1b435863,0xf61b435863,0xda1ac3184b,0xda1ac3182b,0xf61bc35863,0xde1ac3184b,0xf61ac3184b,0xf61ac3182b,0xd618c2582b,0x2d43a83d06e0d81ac2502a,0xb594d,0xfa1c43686b,0xe21b43584d,0xe21b43582d,0xfa1b43584d,0xfa1b43582d,0xda1ac2682d,0xfa1c436865,0xe21b43284d,0xe21b43282d,0xfa1c43684d,0xfa1c43682d,0x1da1f43886d,0xe21b42682d,0x1da1c43684d,0x1da1c43682d,0xfa1b43284d,0xfa1b43282d,0xfa1b42682d,0x1da1f43684d,0x1da1b42682d,0x2d83b03e06d0d41902602c,0x2d83b03e0700da1a83202c,0x2d83b03e0700da1a83204c,0x1e23b43886d,0xb6903,0xb6927,0xb6963,0xe21bc3584f,0xe21bc3582f,0xfe1c437867,0xe21bc3384f,0xe21bc3382f,0xfe1c43784f,0xfe1c43782f,0x1de1fc3886f,0xe21bc2782f,0x1de1c43784f,0x1de1c43782f,0xfe1bc3584f,0xfe1bc3582f,0xde1ac2782f,0xfe1bc3384f,0xfe1bc3382f,0xde19c2782f,0xfe1bc2782f,0x1de1fc3784f,0x1de1fc3782f,0x1de1bc2782f,0x2dc3b83f06f0d41982702e,0x2dc3b83f0700de1a83302e,0x1021fc3886f,0x1e23bc3886f,0xb794b,0xb7963,0xe21bc36869,0x1021c43786d,0x1e21c43786d,0x1021c437869,0x1e21c437869,0x1e22043886f,0x1021c436869,0x1e21c436869,0x1e22043886d,0x2e03c0400710d81a028030,0x2e03c0400710dc1a028030,0x2e03c0400710dc1b028030,0x2e03c03886e0d81a028030,0x2e03c0400710dc1b034030,0x2e03c0400710dc1b034050,0x2e02003886e0d81a028030,0xb8905,0xb8907,0xb8911,0xb891d,0xb891f,0xb8929,0xb892d,0xb892f,0xb8935,0xb8937,0xb8941,0xb8949,0xb894d,0xb894f,0xb8955,0xb8957,0xb8961,0xb8965,0xee1d439863,0xf61dc39863,0xee1cc31853,0xf61cc31853,0xf61cc31833,0x2e43c83d0760e81cc29032,0xb9949,0xb9961,0x1e43a873,0xf21d439835,0x1f43a873,0x1d439835,0x1f43c875,0xfa1e43a835,0x1e43a865,0x1e43a835,0x3d43c875,0x1f43a865,0x1f43a835,0x3d43e875,0x3d43a835,0x2e83d03e0780ea1c832034,0x1f23d43c875,0xba917,0xba96d,0xfe1e43b873,0xf21dc39857,0xf21dc39837,0xfe1e43b867,0xfe1e43b857,0xfe1e43b837,0x1ee1fc3c877,0xf21dc33857,0xf21dc33837,0xf21dc2b837,0x1ee1e43b857,0x1ee1e43b837,0xfe1dc39857,0xfe1dc39837,0xee1cc2b837,0xfe1dc33857,0xfe1dc33837,0xfe1dc2b837,0x1ee1fc3b857,0x1ee1fc3b837,0x1ee1dc2b837,0x2ec3d83f0770e41982b036,0x2ec3d83f0780ee1c833036,0xbb903,0xbb915,0xbb963,0xbb96f,0xf21dc3a839,0x1f21e43b875,0xf21dc34839,0x1f21e43a869,0x1f22043c869,0x1f21e434859,0x1f21e434839,0x2f03e0400790e81a02c038,0x2f03e0400790ec1a02c038,0x2f03e03c8760e81a02c038,0x2f03e0400790ec1d02c038,0x2f03e0400790ec1d034058,0x2f02003c8760e81a02c038,0xbc919,0xbc929,0xbc92d,0xbc92f,0xbc941,0xbc949,0xbc94d,0xbc94f,0xbc955,0xbc957,0xbc961,0xbc971,0xfe1f43d873,0xfe1f43d86b,0xfe1f43d85b,0xfe1f43d83b,0x1f61fc3e87b,0x1f61f43d873,0x1f61f43d86b,0xfe1ec3585b,0xfe1ec3583b,0x1f61fc3d85b,0x2f43e83f07b0e41a82d03a,0x2f43e83f07c0f61a82d03a,0x1021fc3e87b,0xbd903,0xbd91b,0xfa1ec3a83d,0xfa1ec3683d,0x1fa1f43d86d,0x1fa1f43683d,0x2f83f04007d0e81b02e03c,0x2f83f03e87a0e81b02e03c,0x2f83f04007d0f41b02e03c,0x2f83f04007d0f41d02e03c,0x2f83f04007d0f41d03603c,0x2f83f04007d0f41d03605c,0xbe92d,0xbe92f,0xbe941,0xbe949,0xbe94d,0xbe94f,0xbe957,0xbe961,0xbe971,0xbe979,0x1021fc3d86f,0xfe1ec3b86f,0xfe1ec3b83f,0xfe1ec3783f,0x1fe1fc3d86f,0xfe1ec2f83f,0x1fe1fc3d83f,0xfe1dc3783f,0x1fe1fc3b86f,0x1fe1fc3783f,0x2fc3f83f87a0ec1b82f03e,0x2fc3f84007f0ec1b82f03e,0x2fc3f84007f0f41b82f03e,0x2fc3f84007f0f41d82f03e,0x2fc3f84007f0f41d83703e,0x2fc3f84007f0f41d83705e,0xbf929,0xbf92d,0xbf92f,0xbf937,0xbf941,0xbf949,0xbf94d,0xbf94f,0xbf957,0xbf961,0xbf971,0xbf979,0xbf97d,0x1021fc3e879,0x1021fc3e871,0x1021fc3e861,0x1021fc3e841,0x1021fc3c871,0x1021fc3c861,0x1021fc3c841,0x1021fc38861,0x1021fc38841,0x1021fc30841,0x1021f43c871,0x1021f43c861,0x1021f43c841,0x1021f438861,0x1021f438841,0x1021f430841,0x1021e438861,0x1021e438841,0x1021e430841,0x1021c430841,0x3004004087e0f81e038060,0xc0903,0x21441803,0x21c41803,0x2a448889,0x32448889,0x1922a448889,0x15a2744888d,0x19a2744888d,0x19a2b44888d,0x3305609c11a2284200c,0x15e27c4888f,0x19e27c4888f,0x19e2bc4888f,0x3385709e11e2284300e,0x12223c46811,0x12223c44811,0x14224447811,0x16224447811,0x1a224447811,0x12223444811,0x14224446811,0x16224446811,0x1a224446811,0x14224444811,0x16224444811,0x1a224444811,0x16228448811,0x1a228448811,0x1a22c448811,0x340580a012223846088,0x13625449883,0x2d44e895,0x3545a895,0x2d44a815,0x3505a09c12a24842014,0x3646a895,0x2dc4f897,0x35c4f897,0x35c5b897,0x2dc4b817,0x35c4b817,0x1ae2dc4f897,0x1ae2dc4b817,0x3585b09e12e24843016,0x2e45b897,0x3646b897,0x3644b895,0x6c0b814025044018,0x6c0b814025844018,0x6c0b812c25044018,0x6c0b81402584a018,0x6c0a012c25044018,0x5c0a012c25044018,0x6c0b81402584a088,0x3e46c8b9,0x13e2744d81b,0x1762744d81b,0x1b62744d81b,0x17627c4d81b,0x1b62ec4d81b,0x3685d09e13826c4908a,0x13a26c4a88d,0x17a2744d895,0x1ba2744d895,0x1ba2744d88d,0x1ba2f44e89b,0x3705e0a013a2504601c,0x17e27c4d897,0x1be27c4d897,0x17e27c4d88f,0x1be27c4d88f,0x1be2fc4f89b,0x3785f0a013e2584701e,0x2844f891,0x1c22844f891,0x2844e891,0x1c22844e891,0x38450891,0x1c629451883,0x16a2b4548a5,0x15a2a452825,0x16a2a452825,0x16a2b452825,0x3905a0ac14a28842024,0x3905a0a814a28842024,0x17a2d4568a5,0x16e2bc548a7,0x15e2a453827,0x16e2a453827,0x16e2bc53827,0x3985b0ae14e28843026,0x3985b0a814e28843026,0x398570a814e28843026,0x1722dc548a7,0x15229c52889,0x1d22a4538a5,0x1d22a453829,0x3a05c0b015229044028,0x3a05c0b015229844028,0x3a05c0a914c29044028,0x3a0580a914c29044028,0x2e0580a914c29044028,0x3a05c0b015229852088,0x1762bc568ab,0x3a85d0ae1562884502a,0x1da2b4558a5,0x1da2c45682d,0x1da2b45282d,0x3b05e0b015a2904602c,0x3b05e0ad1542904602c,0x3b05e0b015a2a84602c,0x3b0580ad1542904602c,0x3b05e0b015a2a85202c,0x2f0580ad1542904602c,0x17e2bc558a7,0x1de2bc558a7,0x1de2bc5388f,0x3b85f0b015e2984702e,0x3b85f0b015e2a84702e,0x3b8580af1542984702e,0x3b85f0b015e2a85302e,0x2f8580af1542984702e,0x1622bc56891,0x1622bc54891,0x1e22c457891,0x1622b454891,0x1e22c456891,0x1e22c454891,0x1762dc5a8b3,0x3c85d0b616628849032,0x3c85b0b416628849032,0x1722dc5a8b3,0x16a2cc52895,0x1ea2d459895,0x17a2d452895,0x1ea2f45a895,0x1ea2d452895,0x3d05e0b816a2904a034,0x3d05e0b51642904a034,0x3d05c0b51642904a034,0x3d05e0b816a2c84a034,0x3d05e0b816a2c852034,0x2f05c0b51642904a034,0x1f23d45c8b5,0x1fa3d45e8b5,0x16e2cc53897,0x17e2dc4b837,0x1ee2dc53897,0x16e29c4b837,0x3d85f0b816e2984b036,0x3d85c0b71642984b036,0x3d85f0b816e2c84b036,0x3d85f0b816e2c853036,0x1722dc5a8a9,0x2e45b8b5,0x1f22e45b8b5,0x2e45b8a9,0x1f22e45b8a9,0x3e45c8b7,0x2e45a8a9,0x1f22e45a8a9,0x3e45c8b5,0x3e45c8a9,0x2e454839,0x1f22e454839,0x3e45c839,0x17e2f45d89b,0x17a2ec5589b,0x17e2ec5589b,0x1f62fc5d89b,0x1f62ec5989b,0x1f62ec5589b,0x3e85f0bc1762c85503a,0x1fa2f45d8b5,0x1fa2f45d8ad,0x1fa2f45d83d,0x17a2d45689d,0x1fa2f45a8ad,0x1fa2f45a89d,0x1fa2f45a83d,0x1fa2f45689d,0x1fa2f45683d,0x1fe2fc5d8b7,0x17e2ec5b83f,0x1fe2fc5d8af,0x1fe2fc5d83f,0x1fe2fc5b8af,0x17e2dc5783f,0x1fe2fc5b89f,0x1fe2fc5b83f,0x1fe2fc5789f,0x1fe2fc5783f,0x7f0bf16c2b84f03e,0x7f0bf1742b84f03e,0x7f0bf1742d84f03e,0x38c62883,0x38c63883,0x38c65883,0x38c69883,0x38c41843,0x1ae33c648c7,0x1b234464849,0x1d234464849,0x1d236464849,0x3a06c0c918c31044048,0x3a0680c918c31044048,0x360680c918c31044048,0x3a06c0d019231862048,0x3a06c0d019231862088,0x1f23a46c8c9,0x1ba3446684d,0x1da3746684d,0x1ba3344684d,0x3b06e0d019a3104604c,0x3b06e0cd1943104604c,0x3b0680cd1943104604c,0x370680cd1943104604c,0x3b06e0d019a3286204c,0x3b06e0d019a3286208c,0x1fa3b46e8cd,0x1de37c6784f,0x3b86f0cf1943184704e,0x3b86f0d019e3184704e,0x3b8680cf1943184704e,0x378680cf1943184704e,0x3b86f0d019e3286304e,0x3b86f0d019e3286308e,0x1a233c66891,0x1a233c64891,0x1c234467891,0x1e234467891,0x1a233464891,0x1c234466891,0x1e234466891,0x1c234464891,0x1e234464891,0x1e238468891,0x3c0700d119c33064050,0x3746c8d5,0x3d46e8d5,0x3746a895,0x3d46a895,0x1f23d46c8d5,0x1ee37c6b897,0x1ee37c6b857,0x1be35c4b857,0x3d86f0d71a43184b056,0x3d86c0d71a43184b056,0x3786c0d71a43184b056,0x3d86f0d81ae34863056,0x1fe3dc6f8d7,0x3646b8d5,0x1c23646b8c9,0x1f23846c8d7,0x3846c8d7,0x1f23646b8c9,0x3646b8c9,0x3e46c8d7,0x1f23646b859,0x3846c8d5,0x3646a8c9,0x3e46c8d5,0x1f23846c8c9,0x3846c8c9,0x3e4708d9,0x1f23846c859,0x3e46c8c9,0x1f236464859,0x36464859,0x3e46c859,0x3e0700d91ac35064058,0x1be3746d89b,0x1f63746d89b,0x1f637c6d89b,0x1c23746d8cd,0x1fa3846e8db,0x1fa3746d8cd,0x1c23746a8cd,0x1fa3846e8d5,0x1fa3846e8cd,0x1c23746689d,0x1fa3846e89d,0x1fa3846e85d,0x1fa3746689d,0x1fa3746685d,0x3f0700dd1a83304e05c,0x3f06e8da1a83304e05c,0x3f0700dd1b43504e05c,0x3806e8da1a83304e05c,0x3f0700dd1b43506605c,0x2023f4708dd,0x1c237c6d8d7,0x1c237c6d8cf,0x1fe3846f8db,0x1c237c6b8cf,0x1fe3846f8d7,0x1c237c6b89f,0x1c237c6b85f,0x1fe3846f8cf,0x1c237c6789f,0x1c237c6785f,0x1fe3846f89f,0x1fe3846f85f,0x1fe37c6d8d7,0x1fe37c6d8cf,0x1fe37c6b8cf,0x1fe37c6b89f,0x1fe37c6b85f,0x1fe37c6789f,0x1fe37c6785f,0x3f86f8da1ac3384f05e,0x3f8700df1b43584f05e,0x3806f8da1ac3384f05e,0x1c237c6e8d1,0x1c23746c8d1,0x1c236468861,0x400708dc1b034050060,0x400708de1b034050060,0x400708de1b834050060,0x400708de1b836050060,0x3846f0dc1b034050060,0x400708de1b836068060,0x400708de1b8360680a0,0x39471863,0x39c71863,0x3ac71863,0x3cc71863,0x1ee39c718a7,0x1f23c4748c9,0x1f23c4748a9,0x1f23c474869,0x1e23a4648a9,0x1e23a464869,0x1e23a454869,0x1f23a4648a9,0x1f23a464869,0x3e0748e61c832054068,0x3c0748e61c832054068,0x3e0780e91cc39054068,0x3e0780e91cc39064068,0x2023e4788e9,0x1de3ac718ab,0x1fa3c4768cd,0x1fa3c4768ad,0x1fa3c47686d,0x1e23b4668ad,0x1e23b46686d,0x1fa3b4728ad,0x1fa3b4668ad,0x1fa3b46686d,0x1fa3b45686d,0x1da3345686d,0x3f0768ea1c83305606c,0x3c0768ea1c83305606c,0x3f0780ed1d43905606c,0x2023f4788ed,0x1fe3c4778cf,0x1fe3c4778af,0x1fe3c47786f,0x1e23bc678af,0x1e23bc6786f,0x1e23bc5786f,0x1fe3bc678af,0x1fe3bc6786f,0x1fe3bc5786f,0x3f8778ea1cc3385706e,0x3c0778ea1cc3385706e,0x3f8780ef1d43985706e,0x3f8780ef1d43986706e,0x2023fc788ef,0x1e23bc768e9,0x1e23bc768b1,0x1e23bc76871,0x1e23bc748d1,0x1e23bc748b1,0x1e23bc74871,0x1e23bc68871,0x1e23bc58871,0x1e23b4748b1,0x1e23b474871,0x2023c4748b1,0x2023c474871,0x1e23a468871,0x1e23a458871,0x2023c468871,0x400788ec1d034058070,0x400788ee1d034058070,0x400788ee1d834058070,0x3c4770ec1d034058070,0x400788ee1d83a058070,0x400788ee1d83a068070,0x400788ee1d83a0680b0,0x1ea3cc718b3,0x1fa3e47a8d5,0x1fa3e47a8b5,0x1fa3e47a875,0x1f23d46a8b5,0x1fa3d45a875,0x3f07a8f21c83505a074,0x3f07c0f51e43906a074,0x2023f47c8f5,0x1fe3e47b8d7,0x1fe3e47b8b7,0x1fe3e47b877,0x1f23dc6b8b7,0x1f23dc6b877,0x1f23dc5b877,0x1fe3dc6b8b7,0x1fe3dc6b877,0x1fe3dc5b877,0x3f87b8f21cc3585b076,0x3f87c0f71e43985b076,0x3f87c0f71e43986b076,0x1f23dc7a8b9,0x2023e47b8e9,0x2023e47b8d9,0x1f23dc748b9,0x1f23dc74879,0x1f23dc6c879,0x2023e47a8d9,0x1f23d4748b9,0x1f23d474879,0x1f23d46c8b9,0x1f23d46c879,0x1f23a46c8b9,0x4007c8f41d03605c078,0x4007c8f61d03605c078,0x3e47b0f41d03605c078,0x4007c8f61e83605c078,0x4007c8f61e83a05c078,0x4007c8f61e83a06c0b8,0x1fe3f47d8db,0x1fe3f47d8bb,0x1fe3f47d87b,0x1fa3ec5d87b,0x1fe3ec5d87b,0x3f87e0fb1e43a86d07a,0x2023fc7e8fb,0x1fa3ec7a8dd,0x1fa3ec768dd,0x1fa3ec6e8bd,0x1fa3ec6e87d,0x1fa3d4768dd,0x1fa3d46e8bd,0x1fa3d46e87d,0x1fa3b46e87d,0x4007e8f41d83705e07c,0x4007e8fa1d83705e07c,0x4007e8fa1e83705e07c,0x4007e8fa1e83b05e07c,0x4007e8fa1e83b06e07c,0x1fe3ec7b8df,0x1fe3ec778df,0x1fe3dc778df,0x1fe3dc6f8bf,0x1fe3dc6f87f,0x1fe3bc6f8bf,0x1fe3bc6f87f,0x1fe37c5f87f,0x3fc7d0f61dc3785f07e,0x4007f8f61dc3785f07e,0x4007f8fa1dc3785f07e,0x4007f8fa1ec3785f07e,0x4007f8fa1ec3b85f07e,0x4007f8fa1ec3b86f07e,0x2023fc7e8f9,0x2023fc7e8f1,0x2023fc7e8e1,0x2023fc7c8f1,0x2023fc7c8e1,0x2023fc7c881,0x2023fc788e1,0x2023f47c8f1,0x2023f47c8e1,0x2023f4788e1,0x2023e4788e1,0x808fe1f83e070080,0x808fe1f83e078080,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d51a834c690cc196,0xcb816,0xcc818,0xd2824,0xd38a6,0xd48a8,0xd58aa,0xd68ac,0xd78ae,0xd98b2,0xda834,0xdb836,0xdc8b8,0xde83c,0xdf83e,0x1c1,0xe28c4,0xe38c6,0xe48c8,0xe58ca,0xe684c,0xe784e,0xe98d2,0xea8d4,0xeb8d6,0xec8d8,0xee85c,0xef85e,0xf0860,0xf4868,0xf68ec,0xf786e,0xf8870,0xfa874,0xfb8f6,0xfc878,0xfd87a,0xfd8fa,0xfe8fc,0xff8fe,0x100900,0x7c8c912a1e424815,0x708cd12a18426815,0x7c8e112a1e430815,0xf11521c414819,0x1aa32424819,0xe119218424819,0xf11921c424819,0xf11c21c430819,0xf91e21e438819,0xfb1e21ec38819,0xfd1e21f438819,0x788c914e1c424827,0x788cd14e1c426827,0x788b71521c41b829,0x7c8bd1521e41e829,0x7c8bf1521e41f829,0x708c915218424829,0x788c91521c424829,0x788cd1521c426829,0xf11aa2a438829,0x788d71521c42b829,0x788dd1521c42e829,0x7b8e11521dc30829,0x7c8f11521e438829,0x7e8f91521f43c829,0x7c8c915a1e42482d,0x7d8f115e1ec3882f,0x7d8f116e1ec38837,0x708c917a1842483d,0x7c8e117a1e43083d,0x708cd19218426849,0x708cf19218427849,0x788cf1921c427849,0xe11aa32430849,0xf91aa3243c849,0x708d71921842b849,0x788dd1921c42e849,0x788df1921c42f849,0x788e11921c430849,0x7c8e11921e430849,0x7d8e11921ec30849,0x7c8f11921e438849,0x7e8f11921f438849,0xf11aa3343884d,0x788e119a1c43084d,0x7e8f119a1f43884d,0x788d719e1c42b84f,0x7e8f119e1f43884f,0xf11c235438861,0xf91e23543c871,0xfd1e23543e871,0x7e8f11ae1f438857,0x7c8f11ba1e43885d,0x788e11be1c43085f,0x7c8ed1c21e436861,0x7a8f11c21d438861,0x7c8f11c21e438861,0x7f8f11c21fc38861,0x7e8f91c21f43c861,0x7f8f91c21fc3c861,0x7e8f71e21f43b871,0x7d8f91e21ec3c871,0x7f8f91e21fc3c871,0xb,0x8b,0x13,0x93,0x23,0xa3,0x54028,0x1902a024028,0x1f02a03c028,0x5602c,0x1982b02602c,0x1e02b03802c,0x5702e,0x16c2d01b034,0x5a034,0x5b036,0x40,0x64048,0x6604c,0x6704e,0x6b056,0x70060,0x78070,0x7c078,0x7e07c,0x7f07e,0x1ac3202b048,0x1f03203c048,0x1e03303804c,0x1ac3382b04e,0x1fc3383f04e,0x82044008,0x155209,0x8304600c,0x15f2ab,0x15f20d,0xb0155a0d,0x8384700e,0x1692bf,0x16a2c1,0xb515fa0f,0x1732d3,0x1742d5,0x17d2e7,0x17e2e9,0x1872fb,0x1882fd,0x88050020,0x191221,0xc9187a21,0xc9988a21,0x19b323,0x19c325,0x19d327,0x1a5337,0x1a6339,0x1a733b,0x1af34b,0x1b034d,0x1b134f,0x8c058030,0xdd1afa31,0xdd9b0a31,0xde1b1a31,0x8c859032,0x1c4375,0x1c5377,0x1c6379,0xe31bba33,0xe39bca33,0x8e05c038,0xe79c4a39,0x1d038d,0xe81c5a39,0x1d138f,0xe89c6a39,0x1d939f,0x1da3a1,0x1db3a3,0x8f85f03e,0x1e33b3,0x1e43b5,0x1e53b7,0xf29daa3f,0x91062044,0xf71e3a45,0xf79e4a45,0xf81e5a45,0x91863046,0x1f93df,0xfc9eea47,0x1fa3e1,0xfd9f0a47,0x9286504a,0x2033f3,0x2043f5,0x1021f9a4b,0x2053f7,0x1029faa4b,0x94068050,0x107203a51,0x20f40b,0x107a04a51,0x108205a51,0x94869052,0x21841d,0x21941f,0x10ca0ea53,0x21a421,0x10d20fa53,0x9606c058,0x111a18a59,0x112219a59,0x112a1aa59,0x9706e05c,0x22d447,0x22e449,0x22f44b,0x117a24a5d,0x23745b,0x23845d,0x23945f,0x24146f,0x242471,0x243473,0x9a074068,0x24b483,0x24c485,0x126241a69,0x24d487,0x126a42a69,0x255497,0x256499,0x25749b,0x25f4ab,0x2604ad,0x2614af,0x2694bf,0x26a4c1,0x26b4c3,0x9d87b076,0x2744d5,0x13a269a77,0x2754d7,0x9e87d07a,0x27f4eb,0x13fa74a7b,0xa0080080,0x14527fa81,0x515,0x81042004,0x295205,0x81843006,0x29f52b,0x29f207,0x150295a07,0x8284500a,0x15529fa0b,0x155aa0a0b,0x2b4555,0x2b5557,0x84849012,0x15fab4a13,0x1602b5a13,0x2c957f,0x2ca581,0x8704e01c,0x2d3593,0x2d4595,0x16a2c9a1d,0x16aacaa1d,0x8784f01e,0x2dd5a7,0x2de5a9,0x16f2d3a1f,0x2df5ab,0x16fad4a1f,0x1702d5a1f,0x88851022,0x1742dda23,0x174adea23,0x1752dfa23,0x175ae0a23,0x2f25d1,0x2f35d3,0x2f45d5,0x2f55d7,0x2fc5e5,0x2fd5e7,0x2fe5e9,0x2ff5eb,0x3065f9,0x3075fb,0x3085fd,0x3095ff,0x31060d,0x31160f,0x312611,0x313613,0x31a621,0x31b623,0x31c625,0x31d627,0x8e85d03a,0x325637,0x192b1aa3b,0x326639,0x19331ba3b,0x32763b,0x193b1ca3b,0x32f64b,0x33064d,0x33164f,0x33965f,0x33a661,0x33b663,0x343673,0x344675,0x345677,0x34d687,0x34e689,0x34f68b,0x35769b,0x35869d,0x35969f,0x3616af,0x3626b1,0x3636b3,0x36b6c3,0x36c6c5,0x36d6c7,0x9686d05a,0x3766d9,0x1bb36ba5b,0x3776db,0x1bbb6ca5b,0x3806ed,0x3816ef,0x99072064,0x38b703,0x1c5b80a65,0x1c6381a65,0x99873066,0x396719,0x1cb38ba67,0x1cbb8ca67,0x9a87506a,0x3a172f,0x1d0b96a6b,0x1d1397a6b,0x3ab743,0x3ac745,0x9c879072,0x3b6759,0x1db3aba73,0x3c076d,0x3ca781,0x3d4795,0x7a9]
def store : Replay.Store := C6Projection.mkStore 11 rootWords
def prog : ReplayFast.Prog := (.seq ((.seq ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x16d411a47bb8dee1eec00386e0927f029469244d980e201840b5893f09b2135c59b4c1f898205aa604cb2507960fd41914c039812300a60dcc1f1835091612280ca9a9b1a1c3a34d419a820f326a5c5490b4d352648e8970903319f449388189a8f1c0c43e86d49a8b13ec31f86209a870b8c31c86209a8317042d1471d82221c7269fc7630e1a1ce269ec3630c9e0f3238ec71d162534ee4c189c09a731d9c4848732814b1afc0528b229a6f1c0c43f86ce8a1b14340654d2d90ee34b269ac3ab19ed34ce2e184fa9a631d9c48087329a5f1c0c43f8d009a5b1abc3684b158f4e1eb458a4d2b8e0621f43674d2987520b8a693c7c10f862ca458e8b071106242c4034d258d7a2c6238fc71f1631348e080820703591f1e06087c69a431aec3d186d09a3f1bbc3624d1d92ee25444b84d1b919623a249ac973126a25da68cc0e5005a04a268bc4c90815345606e81528d8f1b5436386cc9a2719fc46d4d118052040c0954d0f820204aa686ca1d1a1722f44744d099446226c4734d078d763402682ca25120225ca681c6af0f5a1b32680c6730f4e1b3a67fc7a30d5e1b4a67ec8c3143a23a2205c40b080d33ee25d830309f533e638188e68fff1ffc4054cf787a233b631e8620984b21ec4734891912233da47ac8f519d9308e6128c2299eb2404481812a99e30254359440b8816004a4bfc3ab0aca188248cc6751015077e310862903be171c2e488fd81760aac15348fb964e1f143e084fb09fa113c246848f09222c7447ccb1f161a20d447bc67d103923d66788cf5112333e467d8cff19f9002e4bf800a911f2464005488d91fa002a004c00b11f60022423c00b11f20022422c00b11ee0022421c00b11ea0022003c891000d21064478006907f2234003400f908e003a41ec845001d20ee421800e907321040074837907e003a41ac83d001d1ff641d800e8ff720e400747f9906e003a3fbc835001d000e00587fd00051fd600587fb00051f1600587f900051f0e00587f700051f0600587f500051efe3e280068f7b1f0c00347bb8f82001a3b6c7bf000d1dae3de80068ed31eec00347678eda003a3b2c76b001d1d8e3b4800e8e171d9c00747098eca003a383c763001d1c16001870b00151c0e384800e8e031c1c00746fd8e0a003a37dc703001d1be6380800e8def1bf400346f58df6001a378c6f9000d1bbe37b80068ddb1bd400346eb8de2001a374c6ef000d1b9e37680068dcb1bac00346e38dd2001a370c6e7000d001600386e500091b7e00386e300091b7600386e100091aae00386df00091aa600386dd00091a9e00386ab00051a96354800e801b003c353800c8d47003c352800c8d43003c351800c8d3f003c350800c8d3b003c34f800c8d37003c34e800c8d33003c34d800c8d2f003c34c800c8d2b003c34b800c8d27003c34a800c8d23003c349800c8d1f003c348800c8d1b003c347800c8d17003c346800c8d0f003c345800c8d0b1a1c00746838d0a003a33fc683001d19f633f800e8cf719f400746798cf6003a33bc679001d19d633b800e8ce719d40074001800619cc0004671800619c400045338a660022298c531001114be29780088a5b14b4004452b8a56002223ac475001111ce239800888e311c4004446f88de0022236c46d001111ae235800888d311a4004446788ce0022232c465001110de21b8008886b10d4004443388660022218c431001110be2178008885b10b4004442388460022210c4210011107e20f800888130024204800a880f101c00444058012101400544038012100c00544018012100400543ff80120ffc00543fd80120ff400543fb80120fec0054381870200121bfc37f00090df61be800486f70dec002430f861e0032186c30d00190c2e185800c86130c240064307860e0032182c30500190c0e181800c86030c0400642ff85fe003217ec2fd0019077e0ef800483bb077400241db83b600120ecc1d90009061e0c3800c830b06140064183830600320c0c181001905fe0bf800c82fb05f4006417b82f600320bcc179001905de0bb800c81b7000406d800881b3000406c800881af035c00640d581aa0032069c0d300190346068800c819b033400240c981920012061c0050186001a060c0050182001a05fc005017e001a05ec005017a001a05dc0bb000902e600280b9000d02de00280b7000d02d600280b5000d02ce00280b3000d020e0028083000102060028081000101fe006807f001d01f6006807d001d01ee006807b001d01e603c800c80ef003403b800e80eb003403a800e80e70034039800e80e30034038800e80df0034037800e80db0034036800e80d70034035800e80d30034034800e80cf0034033800e80cb0034032800e80c70034031800e80c30034030800e80bf003402f800e80b7003402d800e80af015c006405580aa0032029c05300190146028800c809f013c006404d809a0032024c00d0092003a022c0450019010e021800c80830104006403f807e003201ec03d001900ee01d800c8073000401c8004806f003401b800e806b00d4006403380660032018c031001900be017800c805b00b4006402b80560032014c0290019009601280008047008c00040218042000200fc01f0001006e00d8000803300640004017802e000200ac001002a000a009c0130001004600080110005) (ReplayFast.packedGroup 6 0x2c7a732c673160d2cce0808b331a1d398e10582071c362cb4589870b02b5398625d84bd1c5129d62608b1290371f143e0881a94e729d42e68a729cbf054c5864e5d87560f5272dcb070e3a1cca72cc7c50f821234248881b90362c7a410cb0115fa1fd43e18b231ca2264437088cd10c1206e40d86991041395e58e88351231395672888d70dde2c84367825f1ca700dc33a827e9ca31fd43e18b230d72218a392c10b0e4939363e287c31c99393e58e8e49907624663e187c112311e5e7248b268e6b2c1c39a87310f2e1c240884e4d897612fc725c8311641392672484fa9c7b20ec3fd8e4491232244591445388a638f2724cb270f8a1f0c67d84bd1c8f12fc5908b130ff6377a1ffc3ff0ade2c8a722cd7d1641390e3e187c100fe0c3448cc91916390fee1fd8b1a9c8305f40944def875e1f143e183ab075237ba71fcb29121238f622788069c771f0c3e08677121620ec4074e3984161882711c3a91c4538de4168b209c2f0ea470b4e3588aa116440348ff907a19d447f880e9afb35f458e4e338fee207c343882e9c632c7459383ef0a4e09fc27c825f1c5f376c5904829879a36c41d48829165938b61e683f7069538ae0f5823290531f143e18b210d0a250c6c988289c5337ac5894e278cd20f2a712c7c50f860f2c1e9865707520ebc6f7cdef165937ae6f58b208e0b1c1458e4e23875e38863e287c3164220c44a2893712862c9c5898ddb0cbe05ec27e4e1f8fee376270ec8dd1bb1386e1058207165a24e45894e198e7a1b8270bc25f0695385611e81ff0469384e08081ac9c23097c707c05705c50d5e1a583570359383646188ea9c17170c2824e09808a2c32703c8c3165937663e287c31bb1381649c815a9bd724f46f54e03808a054a700cb1d0f861f04482883d10111c8e4a2883082232c4c0008845160a04443914dff82f62c4a60fc17b183d37f6593897312f220e458f82b9093e247c5954dfb963e20e43e287c10906248c47b8b0c9bf332346424df78e1a2c326fac7eb1be71f7c3704de194263782418c8310d2220a26f8c7c50f862c844688dec9bdf2c846f6c9370ffa20c26f5c7c50f862c843fe8dde92132ca42298b27120f241c484845c9bd3202c58e4de788be1cda6f1cde3163537960f8817f0465378e0bc82070469378648e8978900f1f0c3e088071639377e342882c86931fd43e183489bbb1ff449e89749b9b248c24f8b1e8ed32c0457e87691b99376e3e287c1091a123c2488b1f161a1fdc47b43198632004a6ecc82f164120363998b06900f201c34f880c9baf2c743e187c1001a1a7440548d5876e23545964dd58f8a1f0458f8837103d374e40f8b1e9ba3123c27c4dcf8e622c1a6e6c6f70dc1372e1d983a910c13726349881e86930d2446a88609b8f0ea41e94dc5960e343e0bb8d0e9b8708cc2fd85ea9b83226c44c8b2b1b7f123458f409d813a004a26ac4d309aa2c4c38589729b7b1cf45864dbb8cee202a478c8f10d4623b26dcc20b047133be67d8b2687ff1fd43e185670ade15cc1ff8b2c91231fd43e1899107ff22f443043fb830e357a1b2c3fb07fa0ffc66f8ce719e6338c675819b912233ba0ccc56506ca168a0b1c207020208e4124812e82bb05f41278199033608e4119812f00d2058c0ae4d7b860a35ea64ac02b04c609fa644cc91192a32226dbc5751b6b0c4c1a84db38b520c7c1a84db18756194c1e64daf889e114c4044dad920228944b84dab8e9a1dac3a349f38df62324475478f93e61e3c4f64da98f62271a323c4bd0c8e13f26d3c7af130627226d2c4ff0a3a09fa6d1c1c71b4315242d0446589f2119427d44df89f2137c27f46bf8d7e21c43674d9f8a3e147415c806704f9031605d80c5002536762e285c70b92172c206c407081a02ea0adc00f143a25ca0aac15500d6056a6cdc1eb01ae17ac30283ca9b33284c48e89749a1b240450b8972847308e4039823a966321d444c88e6961728044a086209613003c6864705801a1a7438240f18e1e03c458647158d321a4c382c7c10f862022230c6950d261b5a22fc705161a2c5c078871488bb117c584845d1615117e22f84611661365e0c284550251365612f82e29b27236446183cc9b230c4c2054d8f8a8616824cfc991133e168a6c6c26b04db09b40094d0b8b6e09f2433c8671a15362e02b816a9b130d9c6bd4d8784fa0b3c15c4c1f80ae307a6c2c99110da270a6c1c38f0a8617aa1bcc3790b4526264c189890b41360624e8d7f83e217aa6bec25f04fd35ee129827c87a30f4403a83d49af3273c3704d77930e271a6b7c8711add35d606e812e9adf26444e14b3382ea05aa587cc4718a2316c6264135826a01e2495cb0f070e35ba431c85d10c6217a250c92912561282588c543071e0c8a587c311070e0caa498c9310943128424b8495161d128658884a1166535ce0df856f0b4535c61d883ce9adf0fd41e54d67891e359a6b6c67d124e1d1a415c8c3105535ae19185bd0b5135a625e84fa9acf054c28984f89acb1a9c3594d638a4e13e26b0c5c107ad357e1058234883b10742034d5d8926054a6adc3a90799353e3b18d4e9ab324dc4be4d5791721b826aac8b70dc134260078d08894f0f2c1fa83228287054c0ae8143094d354e1088234908327c44f587bf10821b826a8c8351a9f19f43524d25912a22e44754b378b46))) ((.seq (ReplayFast.packedGroup 6 0x325c6464be19932322a5eecc9319152f6e6478c8697b3320c63d4bd5990231e25e9cc7f18ed2f4663e8c74979f31c46344bcd98de319a5e4cc6d18c92f1e6358c62978b31846294bc398ba313a5dfcc59189d2ef662a8c4c9777316c6254bb998aa312a5dbcc43187d2ece5f68be897632fb46114baf983230425d6cc15181d2ea66058c04974f301c6004b5397fa2d4a5a8cbff16a12e965fc8b5096932fec5a44ba197ee2d225cfcbe517b92e765f38bda97372f8c5ed4b9797c22f625cacbd317912e4e5ea8bc697232f3c5e34b8f979e2f125c6cbd117852e2e5e68bc297132ef45d94b85977e2ec25c1cbb917612e065db8bae96ff2eec5d64b7d97522e825bccba9173d2dde5d38b9c96eb2e945cd4b71972e2e425b7cb97171d2db65ca8b8c96d72e545c54b6997262e225b3cb8516f12d965c08b7896c72e0c5bb4b6196fe2dda5afcb7d16e92d765b88b6a96b72dbc5b44b4f96da2d9a5a6cb6516bd2d2e5b18b5c968f2d845ad4b4396862d3a59ecb3d16992cfe5a38b3e96832d2c5a048f591ea2fc25f9cce917e3339466e4bef99c233725f5cc4518822faa5f6cc3918692fae6108c29184d2fa66168c2696772cec60d4b57967630725aacc1718192d4e5f98bec96a32fc45f54b4997de2fa25a1cb5716a52cf65aa8b5096732d2459e8b38967f2cfc59c4b3d96862cf25a0cb41167930a66188c2a984730bc6154c21987630da59dcc2318412ce659d8b38984f30a46134d3d875634f2692ca151a4938363fd8e0c9e1f243458e4e49806a2c7443d8e489e1b2c9c5958f0b108e210c1cb839f163e375440d867d12653c2e2468491106e2c7a77ec5b70b863bf2458cd7f161904460888b1891532c7441a8ed88dbb22a436e88b09e13213c778c0951ac90f3e76f83cf06b62c8c4c88ef09bd31f0c3e08de89e0f094c15c4f05964a399c440887b10d235f45914e67964a2244473883b1c7a0d7458e44918f8a1f04248848d091e399a781cb1d10f6201a780c77f1315243643d8e3a88af115c4868b1c9dff2c741ae8b27061a0a7c28d8efd9afa1c8a146c28d00f13bee4c989c310a63ae2710cb1f1236206a121c24300f11f3e5868b0115fa1f143e18b211c4220b446b88cf0d0e1d1c6d587cf0dc13be66e68ef792420ae277ac7e90f3137b63e287c31642230c6f64ef383e22c32778c8d51ce53bbe26b89749ddb1a1c4164e6f9cca373a1cac3951cdd3bae4ce885a9dd31c346e74ee7872a3602772c7c50f861f0403f830b06020c1c58e8b21163e206c40f86870e2a254c41642f185e201e26abcb0115fa23ac4f98d569dc70edc6ec4d5382f2354a770c17916253b7e1e58b249dbb284c48e8ed28d832c8c4ce87f50f861b04469885a8d7b1af40544e019c022c7276dcb1300ae134c0bc821102d53b663e187c110122c72111c22300253b5e38d872102562c1a76ac71102a53b4e4e787cb13e1380e24e8e029da319dc7684e8d8f861f047464ed18f861f04482880e9d9f1a8c3468ecd8f8a1f0c5908ecb926e20b2764c179042208da763c4d71bf93b164c989ca82e718940b986289d871f143e184d709a6392a760c5c90be13afe0f682329d7b05fc0f3823293af08445894717849208e22e6cb2d1656211c00485cd13ad03a65838b17108619c458280e90e2d118e23187c30f82113c2288b1d160e20f433b88089d4f07ac7534ebb842233da75cca1713262722700c6771c013ade0948b0682cf00dc01980311c022c1a0aac16702a91e163868d3f0f221e12753cea7162d3ad640e8b1e9d131fd43e185651d113ace4bf8621078623aa703cb210f8a1f0c2708e611c0e20c272ac00716022bf472a8d789d632c8446188309b871904310454583d607142a28dc28e472c8459387c50f8613ec3cb872316593abe38687469d5715ac755472391861c8a756c26708153aae2af840a9d53015c5894df998ea324463e8c9d1bf13a9e0f881f7161a1c343c04ea58d0a1d62751c71b16251b0e38687d10f01029e36180a68c8f05ec3234ea18fee20b247cc7c50f821234248848f11f13a7e390812a9d3b12f425d8e469b772c9c71f8843108a1f0c3e08b1d100e20ec6dd8912820b2c4c5838001108a2c14082872699df2c94593818701ae0f2c29384fb19de130c2608b2d1d372c4c74cc7e31d0d3a5e26184c116261cf43ad4e95939e27c26cbc0351b2d1be637c86e09ce31fd43e18e709d1315a47448b229d27264c4e34e45964e2cac72c884710861f143e08b1f103624cc33e881f106a1fdc7224e919432264c4e14e8f81a2034c6ce4e8d8cea203a745c7f50f862c8c4cb8e898d762172157c2e305d6018415782809d0f1c6c3ac4e858d761adc46e4e2f89be33bc7174e6d96461aec7364e838a4e0f5a740cb2507860ef447487fb164139fe10986209cfb2c940078cf89cdb1fd43e18e6c9cf70b8c73cc2f502d51c965838001108a2c143924e4181ba39026f0c9391bc1347e03882349a132c943818d08814b000458080a51a3d34266848b249cef273c73ac7df141939ce3fa87c30f27218459146ed80022c043c986ed0d8939c659186bb10bd39be24e85ea9cdb218c5914e6b963a20f448c49419212210c42286750ce6243a26bc94109ae2c4a378c6f11bb136fe6e6897d12f220e46df4e699b9a1f143e0848f091a25ac733cb0d11ee) (ReplayFast.packedGroup 6 0x124c5868f0b17be12843cb82950b6e0a7c04686fb136606fc0e28b19162e1c6c3398d3e936713045898b0d1432061c5808afd046a08cc3f687d9183227ac4f689bd0aae26e44e688f10b5623241ff86e116321c0476b88e70d3e203237dc4c116262c342618a19064e1fac60c8c2111921bec5038993132a26cc58c88e9037e1a642d587470a92240a046c52917be2c9c1848a19030e35ec14f851d09f213ec3cb872309423c2c24984c309822c34589808d11c2238c58c871b0fc61d64346869110fe239a471c1b3036e08dc58b87d9130627aa470c4c116262c342618a19064e0adc3f58c191842232437d887f11d11fae3e589df1842232450442b794321a4434c88e311c20ada193c7df0fd6308215bc7591412277c4ed87470e5a2702046cb270612061c2948d7b0a3a13ec39184c1162613e42498b0d098612dc2448f0b17be12842328335053e094c50c8b0300062bec57f823504661fb40ec87d9183202341c4839907360adc4f5828d130226144c18051019a2c5c062840d01220c9c43f83131121023658687d914322c0457e8c17183630844f589ed130226144c189cd06462c5c3708095011a1c0433c86f298432c0457e8c1d912a22843704c1b9432232437d887f11d130662608b13161a3a5c39e86870e95305e58687d903b22c4c3f68a191606000c57d8aff0d221a643ac87470e361cb43868b19162e082443f81e9112227044c08985065a3056188831308192f7e5938309030e2cac7868f0b09f2148c28f85270a3a2f7c7248b071e1e29fe7248b07110201bc01b8067143200cc12982b90e061ecc43f86cd106e224471d828504be2c8446188f311d222641eb8a7f18270ce41954bdf97be2c7443d8e4e97eb1fa43cc872102092f7e28e85270a362864581800315f62bfc12985291af60a1c41d887b1122097c1338b210b1e230c4a18dd916261a3402d88e901ae0f5c03c83ad074600fc02180c503ca080c11b48258f8a1f044124bd7964a2c9c249838d09f22f2e2938ede978310d42054825963e2074412881e976b2c7c3e287c10d3e37225d5cb27061a0dbc2278b1f0b16375441b84a10cf613e46ab85c3139e16842a1854b13dd2e8e4218845122a20ec40288e6973f0e346bd83ef1dbd2e5676f8b9507992e7612984a697372c7c493881a910322042948e3b16392e661e68393172b0e341d4866e97272c7434d86a31bd2204476c4b918ff22c82483cb0d12071c3458b47258382390238fcb0115fa35ec6be8b1f1646229444b8991140e28344698d788e3b035c59487f50f86149c76f83cd071a19bc1d483b31646264443888608e2b0d9c593830d0fea1f0c27c85270a3a3b7c1e6838d0cde0ecc38a83a91646264443688608e2b09fc6be8b23132221c41a4466f963e1f143e187c11642364c71945e1808a0ae22efc3f107ad163e3e287c31d61162e58f889d103514e634b800d0f8a1f041cb839f1ba514de58e87051022375a29ac1bb1a1d14a6440835d1121115e22b89088a1f1c9458c450b8e2a2c72284cb070a0f1c7438f44e59206241a257c6751639128648f84a0880f163c203441b89ca101a20cc4af080d105e20d8406882b10642034413882e101a208c415080d103e209840685571044203411f881e101a05dc5e10175031e15580ba80bb047c05d4059818e02ea025c05d00b1011e025804681ff03fc02340138cde004a255c5df002511e62c5801288ef12ac00942a98552004a0ebc1d70025046e08d801281fb03f400940ad815a004a02ec05d0025012e0258012887b14dc29a443b8a7214d221cc47908ed10ae21d8438885310f421c44258a521092213c42908490fe6215842487c3109c212438387f20e0a1c2c3850705033e28780ce85270a4c067429187c2033a123c247019d032e14880ca80f3142c03c43dd87ba01e2162c2c500f1009e284802685170a2c01343db87b6009a120c241004d0076283801c85130a2400e4133826600721ecc3d900392e365c68bca97172e2c5e54b8d97262f025c5cb8d17812e265ca8bc0970f2e445e04b8597162f025c0cb8517692dfe5bf8bb496fb2e245d54b7b97022eaa5b9cb7317452de65bc8ba296ef2ddc5d14b7596ea2e8a5b9cb7d17312dc65b88b8696db2db45c34b6996d22e1a5b3cb6716f52d8e5b18b7a96cf2d9c5b94b6396c62dca5b2cb6516e52d865b08b7296bf2d7c5b94b9797be2e745eb4b59973e2f5a5aacb9b17ad2d465cb8bd6969b2d445fa4b4996922fd25a5cb4d16b12d1e5a58b58968b2d1c5ac4b3b9676304a5a0cb4116892cee59d8b54975b2cec5d64beb97d630f25dbcbb718792fae5f58c3297672ecc6194bb1976230ca0cdc19b19e523d647a8ce6981f303c6734bef97de339a47ac8f519bd2fce5f98cde981f303c66f4bef97de335a47ac8f519ad2fce5f98cd6981b303466b4bcd979a317a5e4cbc918bd2f1e5e38c5e978b2f1462f4bc3978631425ddcbbb18a1304662b8c5097872f0c6234bbf977e311a5decbbd188d2f965f28c9097c32f846484c07980e3322600cc0119912fbe6758bee981f33ac6714c0d99b6334a605cccf198d301e6688cc4980b332c6624c01999a330a5ffccc119752ff665f8cb897f732f465b4bf9996a32ba5fbccb319592fc66588caa97db32a46514be9994e32825f3cca5193d2f9664e8c8c97c7))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x209434a80490cf623cc03c88b91192014402a86e101820312111cb27011a0c240c3830309f2147443485291afa21ec58f88371432088c44e88250d2a399a111cb2706060234184818709f21474294886904be0a1c12b8d7d10f6155c58386070a362c7c41b8a19108e210c3e287c116563c347228893113e088c40e89330d122abc0f88de50bd606ec2a8877d9d262c62344c51d0a5221a412f828704aa095c6be887b0002155c5838b1f106e28645808afd01fe06ec0e581c103922c6458b89930e0619d436689c711d235443be877f1192230c02d86891c321d4207fc5110a362c0c0018afb15fe3adc11981eb03ea2c5c38980f501fa03fc028807884472cac303851b106e2c0c0018afb15fe2c0457e8695009219f44748079161a2324028805700aa07c46f286e104462c4c2f78237037603043ef8617043d155e4348881121a35f2184cf0b165612842c5408d964e061c184808d0df6155c59087230b1e250c288851d1626277c58385350f562c622abc08d0df62f7c593830910d228640c3855701ae0d6c61583ed07de149c3d98e3d1afa13e427d8797160e21ec2508f0b0926073461682331d1a393c55a89b713d5155e04686fb17be2c9c18488691432061c5808afd0aae01ec03487b30db61ec43dc8b071c9e2c5c07482530a52097c618828711da239c14a851d1172232434c8e4109f22c342508dab0e8e1f5c37046fb9c921ecc58345578aae2c7443d8e4e8aaf02345ef8b27061221a450c818716022bf412985291846097c27c84fb050e1284785849309820a7c5868b130f662c1c47081cd046a08cc3f687d913d627b460c89bb0f1a2a62046cbdf164e0c244348a19030e02341af8557006e01bc7248b07121a2c7401982530e0621fc36686fb16421c8c46187fb0a46149c28e88f311d20a1444d88a31502304c1eb46fb8aae3924583890d163a00cc381825300de21a4046835f17be2c9c184818704be0a142db83ef0a3a30ac27c84fb0f2e128424986fa8aaf02345ef8b270612061c3e287c30aae035c4d98b210e46230c3fd882f18461a2c4decb1d10f637a24d9cbdf15e22bcc06b886906be2c9c1848a19030e30ac1f683ef0a4e277c6be84f909f62c1c43d8acb15d2124c0e58807185a08cc4dc8ab713d5155e50c855700f621fc619855701aa21fc727825300d201ec434808d06be2f7c59383091432061c0008b0104be0a1c2db82950a3a13e427d87970942124c26184c116261bec5838c31039623b4473812b119222f4348869f0d9e24fc36287e30e421d6237dc4c11626130c43f886906be28640008b010ce61bec36788ed11ce24fc60d455797be2c9c1848a19030e1f143e1855716421c8c46187fb105e308c3468b1d10f623a22abc557011a28644d989bd163a2e4c41d8c24937b2c1c0e5886906be2f7c59383091432061c5808afd04a6308c12f84f909f60a1c2508f0b0926130414f8b0d162608d411987d90fda27ac4f68c19137a260c54cc9cd11e203a446487470cf21b824d9c55717be2c9c0c388e1163a21ec72748e1964e0c246118c3109f213ec3cb8045094230b22abc869011a0d7c5ef8b27061228640c38b0115fa24344ef8b1d1dfa3bfc28e89b309f213ec3cb872303962ab425084930986130411a82330df62c4c54d8a99183227ac4f689bd0aae273447885ab11920ffc3708b190e021c6c47386910eb102365ef8a19164e061c046807b00d201bc06b80d510fe393c4708c2f186230ce59088c30ff623a2618c89d114614a41298b27061221a412f8287059e147415c84fb0f2e12842498c2c985f21fc50c88430002211458088e711e21a7c41d88c9117a1b3c488893f1d221b12470c08d01aa21fc06b806f00f62f7c59383091432061c0008b0113be19cc28e86cf09f213ec3cb8723127e128424984c309822c4c47088e711e2306e34888c9117a29fe74c86c491c32c9c2608b13161a130c50c8327056e1fac60d8c19184102365ef8b27061221a450c81871606000c57d8aff14fe13e427d84650f2e1c8c2508489092612dc04680371c922c1c440890d163a00cc017802b04a6097c20582850e0621fc18983ef06b21b3c615893f11c223c445e88cb069d02360468b1d10f6393a046cb270612061c5ef8a7f09f61c8c2608b1309f2124c58684a10f2e21a450c8b0115fa094c294825f050e0fbc615808d107621ec4868c2d13e6239c478868d0e0222e44fac6e10fbe3a5a046c869164e0c240c38bdf14fe1c8c294825304be0a1c1f78c2b13660a7c27d84f909263c2c2508797108621140468911185a21fc50c8e911382270c4788b19130627d40dd8b171d7e27b2616c4c116262c342618a19064e1fac60c8c21119219fc50387591326143a615c38d07520f5a53fc86914322c0c0018afb15fe1f14291851f0a4e147461580671c922c1c440890d163a00bc015825305520a14381887f04be2c8446187fb11e623a4451889d07ae0afc53f83a308d20a92615cc23163a21ec7274c299326309e4c189c698471474293886914322c0c0018afb15fe1f143e182530a5235ec1438e3d10f6097c1338b21118620bc346805b0d0623cc47480791842228c1eb8c17807e010c06083ad074603124efc881121a35ec58e4869964621a444849b3964e0c240c38529160e24346bd851d09f61c8c2608b1309f2) (ReplayFast.packedGroup 6 0x2bfc001802b04da00cc580800100f62c941b38253164e0c3c0c380d7071a023429384f9091a2cac50884930912125423284fb07ee0fbc1f883f5006e019c3e287c3050a10c4205808f06da2c84135894510620c4c41688d911a2235c34686cf127e1b141a6899305c10db61298b0d0f8a1f04260825f05a62c4c15f867d1046229441087cb0fbe3062047c04700562bec57f802f164e061c03d8b25061e035c1c6808d0a4e11940018b0309f2122427d825307de0d9c1428431081609b40198035160e12345958a1109262c3424a83f707ea0fb4030803700ce1f143e186a30d221a643678b41127e2d0c5a58b5d16ca023c590826b128a20c4189885911b20d344ca82e18abe14ac4e389810659023e3488b57175e2ea45a98b2b164a0e34593830f01ae061c3e287c105c20b4c67788491632204c4718b9716e22e3c5c08b78808f2c9c03d8b25061e035c0c3808f11022c7c0238b1d0e3e20d429384f911f22cac41286930a1626fc6f44047811e1b6c593807b164a0c3c0c380d711020db4046852709f613e41f783e307da0d9c58f808f008e2cac34484a11036225c4528501106a0f3c583886d039a04a40a782329103023c593807b164a0c3c06b8187071a02341f683e30a4e13e427d8495091a124c59587b310db2c3458381cd046a08cc0958eb70fb205a458989470fda1c543a3868704461f5e76b87588e2b1c4c074408f964e01ec592830f01ae061c0478b1f0e2a2c7441a871f0a4e13e447c8b2b104a1a4c28587bd902237a238fcb1f163a20d4592808d07260cc45da8b951bd221b45914715811e2c7c593807b164a0c3c06b818706ce0db404683ef0a4e13e427d87150e3e2cac25086891036225c45288830a011e3629d855f0b551c7e5938b25061e061c29384f906ce23e4718887116451c56593807b164a0c3c0c380d7011e0db4046852709f613e41f783e307da0d9c58f804716562844250881b112e22943448cfb098613042808b13106a20941e786950d0e2c1c11189930fc6281c50687591caa072476b4689963e1f143e18b210fee251477688248a03284459384fb16022bf467d84c309821c7c6fa8b12808f2c9c29384fb09f20fbc581800315f62bfc5808afd0fea1f0c47c8491091e376c13e827f1c621a4434c8b0d1642095c16f8263164613041ee899110c223344698b13008e02f44fa436d964a0e3c1c98b2b0e2a0676250881a811f2c9c03d8b25061e035c0c3838d011a0fb41f1852709f213ec232848d1656067458e8883163a035c403890b12322c1c50881870d221fe459084c309822c4c11189930fc61d640478ed684472c4c5838b190a1e06ec3ac87ed0469067659280d7061e0d9c5cf888316022c9418780d7071a02341f7836704a60a1c2188b9f091a2cac5088b57175e2ea45a98493091212541f183ed030e2c0c0018afb15fe2bf43e287c116b2088c59189911ce6234446688d31642130c26082d305be098c58983dd007e102c1b68b8917022de41e78e8b033a143c34686fd1be61d620cecb07161a061c0048b01160a3a2c33a8b19167e06ec59e812b046a08cc5b88b47033a08343ec8b5b16c630643b843cf8f861f044858677101d0db64c88b2506ce2844351869f100636144e5853b1582260c2538b17010e29f436642238862094c50883e31606000c57d8aff0f8a1fd43e187c104be099c59087f9128a20b4346868b00b61a1459f880f07ba2c4c59e890b007e0acc5a38b0708162d6c29a831316c22c645c6899316fe2ddc5b6808f8382072c6138b16811b2c9476f836d079d01ee59381870ce22c0450c8869011a2c7c41b8309011e1bec1d6851d044601ec03a80d701aa1df445e88c30db61ec43d58b311642393c4738b171632097c294889f014a09fc7298cf11a8d0eb659384f90a020c0c59089450b1d088e3d9851b160e073411987b1162e03a475e81eb03da2c346b68b2a811f2c9c0468309163e20dc4348a19030e2c0c0018afb15fe2c0457e87c50f861f041118b210b1e230c4a1882f128a1a34345805b0d0e1a0c2808825103e149c5958f0d1126227c37080c1137a0c34294877d0d12019c019802f005621fc36688e907ae0eb41d180c503ea023c286477d81ae21fc47446898a3a144429386070a3601e458f88370f821f1440f889315fa2c0444f86e1018220945898869143214a443f88e907ae0eac1d683a30d12243458381050a6a2c644c987db14161ef43cf468996562c0c0018afb15fe09f413f825704ce1a2406280c90bd608dc2a1855103661df2344cb0300062bec57f82331bca07d40234223964e02341848b1f106e21a450c81871606000c57d8aff16022bf418184f90a421474292822300f601bc03180d701a2034c06a8f051126227c43f8e4f11d214a412f88c9117a232c46182871ca61b8417182550d9e030425884b7127e30541a74223964e02341848187060613e4292851d0a4e148458f883710d22864111803700c239245838881121a2c7464a8033005e097c142870310fe1b3c12a893f0aae23a447983a907260f5a2abc3031606000c57d8aff117a232c46182e3069e12c425b8d908447088c58e887b1c9d088e593808d0612061c18184f90a3a149c58f883710d22864581800315f62bfc5808afd0a52097c6be828710f6095c11183a907ae0e1c78683930722))) ((.seq (ReplayFast.packedGroup 6 0x2c34589873d0f960c9c3e3818b0ee506c627487b30f56143c58c87b101d22c5c58387b9164e00c43358b250e061bec294830d10d2198459586551436061c581800315f62bfc34886990d3e1fec41d8e3d16420a541ac825f02563adc68c8e411b8a041c08480e7162606c46d284b10986102c4098759062615e41a883270537232c47841b1961a2bec5818aff000612ac1ac829b053a2c6458b8b2b0012125423e874708161f6418985790a82062421e819313a2021c04a86d5127e0d4c0d883b90402176a274cb27006219ac5928661165619543338a1b030e000458087bd00ce00dc0308e4900662c1c38186cf0d9a24fc27488e911ce232445e88a111361b14614804689d32c9438186cf127e24341298529164e0c344348a1b0d2220dc3fd8b2104be0a141678359109213a426184c1057a2c4c74c82d710261bb2424cb25121a2c9c18682530a5221a43fd8b2104be0a1428e82f9066a1a6438184ff05ce125424982b1161a01ec170480b9bb21a3447447bd9016094c59380310cd62c94294830d10d21984595865514361c0c47488e7119222f446588c3113a0e6c6108b21139e097c143828f059e0d643de84e90986130415c8b1300d201141938b0d141a3a5c4c9868b01111ef61298b27061a00c43358b250a5221a450d880b0e0623a44618b2104be0a1c28e82f9066a0a3c3308b2b11ce2324610839b1196061c27f82e3092a124c0318057161a2c4c76987cb0e7a260c3a586930f79202e1298b27006219ac5928529061a21a43308b2b0caa199c50d81870d461a6434f88370ff638f45908335059e0be414a851d101601a4031823101aa212427484c309820ae4589839b102623c4464886c90932c944348b2104be094c2948b27061a13fc173849509260ac458682e10fa201ec3a387131d6d202e59380310cd62c9443487fb1642097c294830d1c7a14741ac82f9051e20ec34f86910d4619543338a1b030e210c422880b073623c445e88cb10b2130c2608849162521b6589869f0d221a8c592800116021b3c617893f14fd216627f82b105d5202e59380310cd62c9443487fb1642097c294830d1c7a0d641678335051e20ec41b869f0d321a4435182530cc22cac32a86671436061c421884510160b046d282d7098613045898813109302247488e991221022658c8821037a027c05886ed01121b62410c6cf127e1bb2409cb25117a26444788327140d1bb658c80a506961bb44ca8a0690172c9c01886611656199c50d8843108a12542498b0d0f7a260c03d891113811ef63358b2510d21984595866714362c5c17081c3010e02c404f87bd16310b8658b8b2500022c0436786cd127e025417088f1119222f436287bd9326271c4c0898506450b8658b80950ce222846e08d6480f71f4475740478ce23bc458b4031808e00dc0188b1f0156023c03d40ab963a22a441a87bc80f700c458f804700c22c9c03d8b25061e035c0c38b0300062bec57f8367006a00bc0158b0705520b844418871164602ac36183ef07ee149c27c84fb08ca12445958689094220941d4825f096e206c3438285114e0954677840b16321c7e189857906a11b0e592808d0a030e4c5ca40ab96462c941b38b1f164e0c3c06b818700062bec3e286910fee2c841d4825f079a0fcc1fb852705d211941538387062233bc1a7835101562c62170c031163e140441a82e08a032c9c0c3807b164a0c3c06b803106ce0db4293846509f613e41fb8047006600d4583802b005e2c7c01b8b0300062bec57f84911656284434484a1104a088c67d84b70986130440d86950d0e19ec33e8b13114e1b3c5868cef127e122c58c840b0a020d4e12f831306a50db6592808d079a0e4c111866e85c3011c0178afb16062bfc001802b055200cc01a8b0700f62c941b38031163e018401b8b27061e035c0c386a30d221fdc36786cd164224fc11183cd07e60fbc1fb852709f213ec2328cfb096e130c2608b1305c22844250881b114e22946778b1906da14065918821132239da1b6cb2115f62c0c57f800305521f1412f828505d20954153840b06220d4e2bc835285c32c945908223061e000c57d87c516560e3c72c884f0dce22b400280c310420a9c12f82e884470ea41d98b23132239ca018c047164e01ec592830f01ae061c1c6808d07da149c27d80310db6023c58e8037030e1f0c3e088071016242c34887f91642130c26087ab0445023e01a87b3160d00c60478b1d1106023c5c98b1d164e01ec592830f030e035c1c6808d0a4e13e42468b2b142213ec1f68047006e1f0c3e088071016242c34887f9160e2c840188cfb098613043678b1304461f8c4c98e8b0d761adc5038a0d0752273446f408f964e01ec592830f030e035c1c6808d0a4e13e42498b0d091a2cac244846509f60fbc1fa80471606000c57d8aff04a60d9c01a802f00562c1c047888310e221e41428b230862102c189832b065a261404d8b170d621b0a047c047006a2c1c015802f16022c1403d8b2506ce094c593830f030e035c1c6808d0a4e13e42468b2b14222d5c5d78ba909262c34244846509f6018401b80671606000c57d8aff00121f0c3e0808f04ea242c1e78b4d1b9e1a8c34886990ff22d543868b4116422e3c58b8b43096e33bc5be8b4b08162c645bc8b5d03122dbc3b98b66811f011c0178afb1606) (ReplayFast.packedGroup 6 0xcb459182830122176e1898eac8313115c21d8b190222251c0c4443b963a220c40341898d4610b41f783f1071a0c3c22b8b0300062bec57f80090f8a1f0c227844906ce094c2798b210ff220c43fb828311a20b0415c8b2308de011401f8267161a0aa4205870d054a0c4c2bc8b17070215040c4843a89e70d9c1fb83ef09da270c0d88991132a2c8c04f8e1689db21c44418b2304be0a0a0d8c36713861b3c4c88995127e385c5914155960e2c9c03c8b25061e035c335803108ae061c595838f011a0fb41f985270f660554273849111f2376c72c848f11f61a8c34f8b1d16422c346e7873301fe1c3411981b3162e2c640e189930e362c4c02b81b110e22c8c7118d9483631b344e288510dce011a0aac079164a2c1c593866b01ae0c3c595838f011a1ecc29383e50c0a0fb40188457030e13f43398b2b160e373c39980ff0bd608dc0d9854f16322c5c38d87110e1a2c4c0aa8b0c80f32c9c0188457108e210c3e287c11e0611545838079163e0c2441b81b10d2e1d8c274c825126620720d8c87f03610fee4c1828f8f9227ba0d8c079163e20dc50c8b27051e198433581b116550a3e593803108ae3c0c22a844f051e13a215bc82516550a3e03c8b1f106e2c9c01884571e061154583844f1432210c33887b30ce6373c4e0828f104a260c33e845e851f2c9c01884571e06113c22a8b070f663a4458c8a19138626444e086730e0621a412f8079163e20dc184830d06ba061c5958f0d0aa203fc2f585fb0c06181c27e84c3097606cc06a877d119620820d9c233036608da07fc1eb03e2241a03ccb270062115c7818455160e2434186844f1432061c421867104a601e4350800d0d3a12ac384876316262c342608057008a03fc37d803310fe1b3436789c11d222c6439a877f08bd03fe434825f06ba286414182f9051a1df446588c305c501e643f8b270062115c7818455089e28640008b0100f200dc37d80331382270c7488dcf13221c0c36686cf10a21dfc49f80470d521b1203ccb270062115c781825308aa2c1c486830d089e21a41ae8a19108619c407f807909da13cc32a866b0536097c141828f059e0be41ac87030f6619cc4e089c31d22373c39989811306264458c845f056e239c47488a1014a011c36c42b7822226443818a19053621a43fd82b705c2232c171806301110b86476832713b6282215bc8370d3227e43aa88ed1146278c4f282b9008a1d2a14dcb2111861fec405407981fe2c9c01884571e06094c22a8b07121a0c34227886906ba286403c84e709d2097c141829f051e0cd417c83ef06b21c0c3d986731382270c74887331306264458c8b17036e0a6c15b80d50efa029436742b7963226443818869143230ac1fd88e9119627e4044429b962e2c640db8a190ce61ecc3818493092a1fec14d806301ae035417382b105c10a6e34c81111632286443486730f661c0c58681871856378c11a823307f61fb43ec874b0eaa022415b829a89d32c1c3d98b210ff6230c6ec868b0b1e250c5838e9102221cca03cc0ff164e00c422b8f0304a61154583890d061a113c434835d030e01e4141851d09fa1ecc3398e910e6604444a3858f098212ec2ed8b071432210c33887c50f821c0c3d9867313823a446e7898309d2117c44e867d124e208a2edcb130d461a4434f88371d3213a64868f0304a621a41ae828306b20fbc167828f14321ecc4e1899109d201a406a82bd05ae2082274c869143230ac04488cb05ae23b445182c080f32c9c01884571e060c34434835d1432061c581800315f62bfc12f82671642163c46187fb128a376427e868d00b61a0c29388e911e61df4610838d07ae305c03c44c5807e010c06240ff964e00c422b8f0304a61154583890d061a113c434835d1432061c5958f0d0cc23c2c262828304be2c842c7894509fa181c07f44c5943217f407fcb2b160e1ecc33989c11b9e15446c085eb161a07ac4814031964e061c3e287c10062003434b8537061a03fc592866b01ae131458f8825103e2cac1c984911ac60232262c537164a0d9c593830d0d1e00343e287c3071a2f5c0468b0d0a4e1c1c27d8b13031713142608e3681ff2c9c0188537061a1a5c0068187108e210c3e287c110d214a4255825f03162c7c1848825103a207c59589331132224c44f86610e0e1d8c3a183ad1626041458385110a3a39246be85db0a6a21ec12b82551632264c07f87ab09d103fe58380d5039203fa274cb190d3a1a845808afd0d8e1b3c02386b70dc21dbc3ed879e831721a401885370956097c2948a19164e0c34129818b0bb621fc27445db850e0a14724890d160d13a6255800d0d422c9c0c382cf0a3a13a42608b130e0e2c34249804509f219ac47384ff913a228c15c44e98a3a0be4255800d0d422c9c0c384fb09fe19ac24988e9161a232c461870705c6015c58944ab8d1e003459088c31bb1062e5938b2b0cc22f7a018cb27006219ac592818b163a21ec727443d892a124c58687151b55062e59380310cd62c9443f818a86a72cac24a849313d61f44586418b964e00c43358b250cc22cac50d818b163e20dc0d8c89d104a1a54473418b964e00c43358b2509d21bec1298529061a21a43308b2b143600245808b050e061ecc3d887b90f562c1c58b8b19036223a447388c91186308459089cf04be0a1c14a8e411b8a))))))) ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x16a213ccb2709822c4c2618b0d164a2854594844f108621145808afd122a20144018ba311d23494450832711921fac60c86e084eb2c3459280330e0600ac0178061006e01e450a8b0700622ca41b78b27089e199c42188450b861484292818b162e1eb403d870d0d321cc448a880504ea34ac14d88e9127e22f42ab8b2284ef2c940d78703006e019c03c8a15160e00c4594836f164e113c3338187075a170c28f85150a2614740c58b170f5a09dc0468dcf0e661c343888509161a054c0f98279163e22745d58e0d037e08945908b190e36307c5894279964a1c0c50a8253050a13fc7068b2104be2c8c45e886b11e109de592870300ce2c9c594844f1086211448a8ba304f2227445182b9163d088e25081b180f62c320d7cb2500f22c1c0188b2906de2c9c2278667030e1c0c3398089011a06242db851d09f20c242498b0d03162c5c3d68ee8831707146d04189964a1c0c50a8d7b163e20dc44e88e711d621ac4618b231afa2c82046c7c30f8220ec43e880e81132c9450a803116520dbc593844f0cce061c421884516022bf448a880510062e8c14d88e91a4a227445088c9117a2c7c3708b2304a6097c14385b70a3a35cc27c84fb1632124c25087db161a1f2c60c4079960e00c4594836f164e113c3338187108621140048b2b1e1a3c2c2a183ad0c0e170c2f585a103d607dc07f81d1039e06fc58b8b190e0619cc3988739122a20146958d030f2226343c44031964e061c3e287c1006201e4592866b01ae0c3c044800d0d1e1a5c29b8455160e1c243b18b13161a02bc046852702a213f424984971d6905463e287c3031502be1c7838d056d0226593803108ae022422a843a81132c9c03c8b2501ae19ac0188187160e022405787b3006e2c1c59384571b9e1ccc5088061006e019c5938b25061e115c21d844f04f611242208033005e00ac13b82731ade2c8c36183f507e20fcc1fb852702a2139c0aa818d035e0e340c441af964628445818843000619c457d8aff0f8a1f0c58f87f7104a1a1c33e8b0d08be11fc6d3840b13262654189811106a2250c1d78832831b34a459041899606000c57d8aff08fa124c2058b0d06261c341968541162d055643c8981138105465088d6f16462c9c1878b031086000c3388afb15fe13f40a88393071a2e6c344845f09620ea46d3840b132a36d20a8ca111ade2c8c21d830f1606000c57d8aff02a20b0c1378689096206c41d4840b10f20c4c196852b06a105465918afb16062bfc00182a908de102c189815106a2265429589c91386214c196415180062bec3e283a307520a92057cb07164e01e4592830f01ae19ac0c38b2b071e02341f680af0f5e1edc7158b16815f2c9c03c8b250cd6035c1878b2b071e02341f68089006e2c1c0188457030e373c39980ff03662c6438d8079164a035c593866b061e2cac1c7808d07da2c4c7648187046e06cc58c87e9132600c4119859f07e6181403084571606211c0018afb108a2bfc057843b04f61124220802f005609cc0eb81d30a9e366c2f884e71bb611ec590894b05c6102c1d985cf1409022658387b3164e00c403c8b0702aa19cc22b8dcf0e66022425084e7083e19cc5088671164a0c3c06b866b08ae061c421843b089e11040c48b1f10360e4c04683f31ade2c8c0a889930e36369c589845f0cfa20943fb8b2104be0ea4707415187da2c7c250881b114a225c13786710a0e284406b884316022bf43e287c3163204440d985e902a2250c34287f71066353c46b8b0d08be1b840f989831d2905465088d6f164609bc21d8367164213cc12f8257000219c459085e907ee0fcc2508a111606210c0018afb15fe1f141d4822305d60aa423b8469054e128c205831102a215e422f83511322369a0c4cb2508760d9c2508a11061e035c33581871606211c421800315f6211457f838d08fa124c129808d11ea2c341fa83ef19aa1c343878c0b162e2ffc5fc8bed031206344c989c91386214c4c2887111060cb459185db0505063659280d7011a0fbc1f6843b06ce141c50887c50f862c6408881b3036e07840f68235041206bc0c684ed1642250c6ef41af87de2c3421d8367160600043388afb15fe2c0457e87c50f862c14351869909e61d2c590873d0eaa1fe44188be50506234446b8c8516462f441338bc917762faa0c4c671012200fc1ec408982aa28445838b2700f22c94187866b0062115c0c38dcf0e66141c0c48b1f0156113c1b381af09fa1a2426084bb0962130c589871b04de2c9458f80ab06ce1104224844f061e035c335845701120db2137c6950d462092044c3f707be2c641b38b030006000457d8aff09e609bc12b808910e22c8c1d48223079f1c7c205422380a2028c1ed408981ae270c111899101122c8a1b6cb25061e0db4414833f90e22c8a0d7cb2501ae149c38e83931dbd06265938079164a0c3c06b866b0062061c1c6808d0a4e13f42168b250cd6035c187838d011a0fbc1f685071422115c0c387c50f8610ec227844906ce094c2a98b19022206240d98947031a13b46ef8b20831b2c64592836701ae02341f783eb07ea28444e189c1079e26444ca8981130626141418b23162e302419681b7031a0cfc0d74553964a10ec1b3830f011a0fbc1fa8a111606000c57d8aff13261c6c6d389c913862c4c58b88530aa621c444184b31812) (ReplayFast.packedGroup 6 0x17aa0d0c1a103292a0632185ea80232ec40088bb294ff35ec1c683ef07a129f632984bd09f928b60158a2b805e2faa514c02917d5286e5f7840303351d764748a230eb928660e585a0942b15dc2e28624942314b42054a078e06281a505cdc30b45103e2a885ea8283103c0a04a0790d623a21bcc45b06f111ee23d8b12940b03740b1474d806e19d413e84ae8e3312ec59084bd097e2c4c34287c30f8a20b20f6cb0d0e9a1d2c38c81ed162d24b624a892d163d27fe4a2893709f527d61808d70909f2c5c04a881b0d4f1a9c42786b281b70e4c1c6881a8107020c06d840a924f1ff449346d58e622c5c3868b0c807300e423883810da904f6060813c93df24dc3fe8d9893bf0d9c4ef482b924220e44b8411f8ff620aa07cc11f01f206524f6c2530505276650289d9140d279649f834a92871eb469f47a98e361ea439c482b8d0a250c41549df80ee01cc038838d0df336241f783ca84031bf437c41e183c2080411c47bf923625c2003ca07141a001c3df86e08e531cdc394873085fb0bf415182ea81b3036408949db8e1624f475248ef907a1d9c48289348c9b1394482812a86c70d8c2b2864d061e23ba4dfc45b061623bc0cc47a18f421e2a4dec17d008a0f724ddc6491cb91346268842a813f24fc04f8d36936f015c73d409b8656026c196488d8f2a22344d145858ade16144e149b38602356a359c6e70d6525ee32a8d5e92f3003c67e47af8f5e34ea326c64d08a2168a4a7c9f913fe1e623d2c7a51aed252e06b8669046924ce4e68d78924f24f44b94911883a0c5a484c6e70dc1241e1318282920724e474c48f1914e169a477c5c11a79238e03b80730cb62122470c00f1446352245bc71b11671e8469f48a78b6a08e244cc5670b4d22061d4825f079a0fbc13f487b8e363a7a081c1030515125e3fd849686fb189c1be86208217042c284421980e6018c0378219020205ac0ba812e8a7b14f42af85a6803724143b38730802f006c00b827c90db00ac133827e81732f8c6428bd117922ee45dd8bc7017206ba431c8c91839206641b889d1031216643f8cf886070c0c25d84fc90a725ec006897890930da41c783ca8fff05fc0f88d668e3f227418682530ffd07a606981e9047d085e10b871e9053188c1aa86268e3f1c7c2e588289067040c027816a90530d54311482184ee14640bd45dd8c42177430f48138aca16044e1480f8aca16044e3480b896a15ec31047ff808a124c1cd82b8827b04f439f47f3933221823f6c0451ab91fae47488e7117e22d437586e08f7b150c2d5479780ae1bea38ec7fb0f2d007e00f802505c50eee0ac805f02d9087638f821d07820eec062421d8c4205cc38f821d0e391ede1a983af0be91e5e45d88e88f0714fc2e285f48eeb1e0c3ba87808ebb23bc47488b31451086e3ac821b0eb91e2e3b787c90f111df618e831f05711dce3e986f28bc3124c2f0421b84361db43f941fb83f601040a947438cf23862391c38b1d811c7e2e582170c4d1c762e480c48df7086459946ed893e12743a346d5882e0a92361c5f702a51aa645a889511e119fe4628d548aaf23042ab465982fa13cc0a94645945a28aa243c64d19f50bbe17482ef05cd109606382a4881306046e843a18cb20e8212dc0c5081a102412d854d090d03ce20680c501e61092301c1851a2917a638887388bb70f0c0b945cf8eb21d8444782e08ae703ac0624557918e0f1c59a448781d6121c212455389a61882295c71301c62c32279c0e101be102a1d6c6450759125e45b88ea80171e043c5800b131911ee0808d8a86bf15941af85a883f307e468a4189808a0622216c13701890f7e1c585c90bdd0f6e29f840a875f171420543ad8aca0d7c1d0c5430b510dd6014810702550d4e23d835286db0dd46c743538b8e17d2193c5c708150b8625f894e856f2ff45fb429b805a037c096417b82f635a213dcc49177a02cc60842778432384a13ac7f90ffd06be5f08bd918e506261d082b880f300c45938b2500f20c3458e887d1b7501e60188b29164e01e4006869d031224242278ed883132c9403c8189163a21f46eb4189964a01e425586970d3a003459380311652199c0c38843108a0dbc0c48b07122600d40e581af1656209413a84f909f6124c2608b0d0e0e2c4a13acb2906de14740468d7a83132c9403c84ab0d2e00343508b2700622ca433381870e121d8c5898b0d0982015c27d86070a3e14840c48a15104a094c022849309fe383447588bd119636545914189964e199c5958f0d1e16150c6bf407980622c9403c8b1d10fa36ea044c6871d3101e65928b2700622ca4333844f030e09d439184fb09822c4c261879709f20dbc03c81cb035e2cac01a8703011209dc2db818904f319d404642778e060c242498b0d1656128450a8b290cce062c2d085a3162e152c1a98ed3064e308405f88c90cfe1bfc50386b70ae62c6213acb25164e00c4594844f06de01e40e581af165600d428e81890e0619d4044808c835f2c9c0188b290cce061c7858543075a170c2d0407980622ca41b78b27089e2c9433381871606000c57d8aff0fea1f0c03c8a15035e00dc017802b0e0609dc78583090926128423e848904a62c3413a872309f61e5c25b84c10986102c589853b04f2023413d8b23117a21ac43186b905c223c47698c2084f7097c2af82850b6e))) ((.seq (ReplayFast.packedGroup 6 0x36fa22ac493091e1152400c11906ee39aa389c83b10cd13a658f884710861f143e0800d0d2e13a233bc493061114a66b78b22893f035c592807500de21fc4358b29164635cc2db8d7c85b7113c16d8b1c892b139422d8b1d107a3b6222ecb2110fe10ec5928def16651166421884510fe21f40ad845d121d0d964238843108a002466c8365143623d222ac8251655114622a845108b210ec594448d9c9e2c921b9cdc716490b6e3e187c108a236bc33b8b0684b3128424f8b2a810b021403b888306e62c740178257010a01dc16d8259091a2c6c01880d7001e2c92246c41d00622c6a20ecb1d00fe003c3fe8b2516420ea412f83d307de0a0a1b9c08500ee21c4591436185aa0afa16dc36106e622144398b2e84b301dc0488031163502460078839164a0e3458f4077810a003434c807f16520ddc03b8b1d107a20ec3fc8835164e2c945908b1f0cca096401f838d083a0fd41f882b90bc2123424a8b0d1656024403d8b07030a00b422882db01ae2c6a048c377162e02442a488770645107659283d5075206e64378b2280ef02145948377001a1a4403f8b0300062bfc3fa880104ae00bc03b8b27001e1ff441c8b2516422c7c01f838d0372110c225845b160e2de4141825f16362c8c06b8b710cd20fd42e083f1057e0a8c15082d105aa1c4c1ee8a1312a205e45958b130a863a6458c81bf0b4e158420e831710ca0cb20dcc077164e003c5928839163e0e340178257010a2004594837700fe09f41f78b71163501de03b8b25001e01e458d4077805e0214400807f16520ddc12b844f04fa14741f788e50cca06e42948803030201dc4718b0d07262e6c595480396521994401838f07262cac5ad881a90072ca41bb8b71163514a603f838d16e22c6a0dcc02f00fe095c227827d07de2c7c1c68b711635021603f87c50f86021459087f70ff21fec3fe8b1f163a2c945938259005e04641c68803160e061471a852904fa2ca41f7851d0cca0f544ff88d91061021603f81b9163a095c0178119010a2c7c41c8837164e2c945b78b291c7e199413e85b707de14745be8b231252024c4ce899f163206fc58d4929964a2c9c58f892907992df65928b27163e0ea44d9892987a201cc1c7839309f22cac494881a96df021458f883900622c6a049c7f50f86372a042c1b9163a0464017825700fe1fd43e1803f0126003c592838d010a2ddc1f78b1b01ae0f4c71283b316dd2dde50b800f164a2c7408c807f1b120a0c12f8b2313220d2458d871389ca003c592838d1072003403f80d707a60fc415c82bf09ea0b546fe83dd12723b82042c093001e2c941c68839007e06e458e8119005e095c006869100fe1a8c581800315fe1fd4594871316ee1394221844b08b62c1c5bc828304be2c6c06b866916e20fd42e083f1057e0a8c15082d507ba05e40bf8b13161a378449c8b2b1d32150c58c81bf0b4e158420e8317065e0cb4042809115e62c5a5bcc00f164a01fc1f78b7116352dde5948093001e2c941c681b9163a0464017825700fe09f41f78b1b16e3035c7134713801e2c941c68b1d023201fc231866504fa0fbc76f80d71635024e0dc8b1d023200bc12b807f164e024c41b8b25071a1c4c5948e3f0cca09f41f78edf01ae2c6a389c031163514a60188b1a82330dbc1b38b290a522c92049cb27007e06e458e802f04ae003434f869900fe1a8c3388b71160e061471a827d059e0a5400a8b1716ee0e346c385e1091a12545868b2b0fa21d1c3898129051204b4042809302321b1c58c4b7780f22c6a5b8c1b9100601e458d4803964e00fc58e802f04ae003434c807f071a200c5948e3f0cca09f46c385b7091a124c24a8b2b161a01ec58b818b1635200e0188b1a8373003434f86990d2201fc41e883b106a2c9c5928b1f071a096401f8b711006115c5bc8b7700de01c40168b071a4e242c3328edf0b820fc429385e1057213ec586848d092a13042618b2b00f62c4c74c8b17163215240dc85a096f320ec592883d06d22ca40188b1a96ef20f45938457108621145bc8b77122600c458d4b77907a2c9c22b883b164a20d44858b770cca2ca25bcc18716352dde592807f05b6035c58d42db964a2c7c1c68b2705b63b7a5b8c835163e00fc12c883b164a0e3441e8b2700fe201c1b3802f1636061c06b866b00623b7c71f82db87e2149c1ee82bf05b613ea5b7cb23132221825b6c05707b92d9e6038bfd17ee2fa45f18c8517a22f245878bb7002319c40008010924b1d8c03d891d124a2452072c18301ae0a3200ac015012203941444b6384be015c17f828d050d2d860c181cb08b604a203bc07300ee0f2a0e3c1c71a31223e17f8c948e7f223c39f441584fa0a0c225841504d5245e4ba891712ed2d6e250891b09f10a3e499828f0dc12d6648d8b4696a701d40378d0b0b452d1e0078a2312e12d0627c86070bdd2cfe0f581b704712a065408620847f1884319823e967b2ccc590413384b204ca25ec4bd0422351259ac9f70f1d2cce17f8d94966318cc11a4af38ce6340a380c8a10e02003c51188e695e3015406747498e921a5c3a74ae9981a3002099c09102652b2e59082ff1c2105f60be8d7495830b1415c412f81ba011409a812e956f0a8426247bf90721efa55ac3b106020f320fcc17d03f12abe12b8255155b09942054a9b84a60c8a54cc38f0a9e) (ReplayFast.packedGroup 6 0x2cb458d8b250cae035c5948369164e1af424a8b071c020c2c1e583e70b820fb43398457110a142450c8c371db62e0458c81bf0416159c4a585a702fe152436a4c3786d22cb458d865701ae2c9c35e8457164237ac3fe8b13126a05e41088d5309ae05ac2cb805b1dc630b261acb1b0cae035c7648239162606fc619cb811631286658386730e622cb458d8b250cae035c59483690d7a380418583cb0c7a18141f68b2b144e150c07f85eb1d9236fc58984d7170237ac58c83b10416159c2ee465f84a6367a138cb250cbe2ca41b485431092170413883a08cb72c94594866916e217040c543259652150c50c4177962604040bb87c50f8611ec0b58b2100b61ff476542af964a2ca432d854312be17042d48271836a16820c9c8551385007628f8523163e000c57f87f50bc20c9400e837f062d03be030827105c5007628e851f163e2c0c001867115f62bfc1408263063200fc15c801d09421c3c3a340ed962e061c5908b1f00062bec5868677008a17840f387ed057a0abc0ab819301da03bc23a8263010530c63e287c31d39201e40789c710aa2c8a329cb2d0ca6211c42288071a89242e58e8b251606000c57d8aff0f86094c53f8285005e00ac6c6483b85a20a02281c83b0ff620dc5908b1f0976094c6cf8502900f0f241d88bb1171a25321e8cb25163a201c48c890b0ff22c1c59081850762149c1e84bcb964a061c06b8bcb0a0921464288f00985f223c0624c2d99da0f5a615c8f7161930a65968b290c9e21140048def079230a2392ce810aad192658380350e490f5604a86cc875b2cb45928649108a002459483ad0a86193c2d485c107aa0edc614ce71134a39ca327ce890c9d309e04a86d280b3016404b48cf8f8a1f0c590883116022bf446788d70dc1309622b84511cca2032611cb1d04a60c346cf892893772c9435e8b2d1bde25fc31e83d0875b26ec2e083ac98432cac58180031b0217c42f58dcd08ce126c4ba841712723aa460dcb2b00062bec3e285f10bd637342338975126e24ec17182e707720a9a60cc45b1cca221260bc45708b639ba515cdeb16262c74129830516522cb42b28b0300061f14310862509ae1324267897506ca128448e891b19aa2c34603804517fa2fdc5f480b9145616dc167835f057a151c29d803894572c741298305000219c457d8aff16022bf44368a2b04f902e65818b0517c632145e88bc901721aac5df4c158a120452609c547181314ec2054bef963a094c1828b2316522cb42b28b0300062bec57f87c50a860e5c1d68d6b0c8216f42db85b90b7e005c196886d04fa0a1460482a906220ce40338deb0bba189458984c90bce0a9416149d793ae25d2054cb23163a21b45968b0300062bec57f825f1afa0ef4604834b005e082c109893f015a02a24ebcb2d1bd6275c5f74c0996462c744368b2d1606000c57d8aff04be35f41de82851b6e00bc2ee8255098e13342054bef965a2c7426b89530c420f0c6ec868717be094c142833906592f7e3e287c11d692c461298284806f00dc01a8d31160d2a6e49f834e912f225c58f4327965a2c0c0018afb15fe18844148575064d257e59286bd07a23b7c6f783011be22c8a327c5671631057e2e083f51652193c35e8b2b0a862c442d482550ac6057a488c9390ef5057e595854316562c0c0018aff0fea18141fa83230652094c58f883911ee2c344af815f090617c439185c51221257e5958b0300062bfc3fa878312bd1dee49d877a892b116c25784948d6324fc36b4095812a1ac458b484f90e221bc594844f16391dee5658b1281b72c5c04a8671109e036c54d418183022c9a35ac77b0d692f5e59384fb19f6137c38c8b2109262e225c8cb2709f633ec5c8871897672cac5938f0d1e1617aa35ac6b50dca011a0c2cb27164a0c3c0c287c50f8613ec0bd8cfb1c9a12fc5898b21076e1a1441687f70ff22c7c58e803514fd19965938b250cca0c3c42485271c5d2ec63e287c307620edc7254bab8d76216a5d1c3b11dc5243e4218845100a243a5cfcb0d1842247439e8748972f35ec47b4b95908621144038e6b1225123635e8df11bda2c8c6f783d286d70dac1b8848c97272c0c0018afb15fe1f0c136840b04d611cc02b816c91ef2c7c3e287c1124223da5c7c6851c3d1e4e3fa87c30afe160c3c94b8d96421fec3428dd897131fdc58f43f984aa0fe20c0c181163e094c2f04b81960e19cc597429180a60a420bdc17b164d191e32186370bea1e0c01c82c086db2ca40e7836c891f2c9c3e287c3060613f43238e4683032c9c3e287c30302123c181864709fa2c8458984bf0d0a3a825bfc18109260e3474184f88d7b0e4c35e4897912e38825bec64f07560e3c6b083ac96f320f40484b6f9af60c242824b2f960e1c6c406488588ae22144064a1b9bee2c5a4afc5f50b92171c48849518c1a183c0b548ad963e2c94595838f0f8a1f0440d881d107e19ec45649299c0e37ac6ff85048b17162c58f46bd871a0e3c35e48f596522c74700887d160e22142d18d410b823b941c983d091cb178436a458b9236162a471cb25061e199476f884907260e3435ece211655139658c899d0f39024641c8091163e094c20e445789ca115c593408181021af246cc6711e122c5a442c451092a2c9a439cb2310d639b2433c07300c624e449d816d1625200e734849112be))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x190c11c8edb02d6165c5908ec3118e05ca212cb27165212543388b070ce634e42848e010896110c22b873116362cb43288005001e1c0c42182451446162c4708b59168e24d41298b0d08be128426b817f008a1c4434982b909fe0af435e83990712239c475886b164615942128b811632398c0df8b311d651096596856516362c340bf8651108e000c57d884515fe1f1458989490422209c75986330c5a18bc764815902d6078c23a805308491a4e5968b2709ae125458386731a72142458d8651000a003c22b82cd0d262e0458c8e63037e08d2349c2cb0c6e0b3458d8b2d0ca2211c4228b131db625241088d5302d6165c02d8621118e3762122cb29164e2c1c700836f0ce61cc458d8651001e210c3388b2b0a8603fc20e824b0b6a120c58c8b2f162605e41228397073e23dc40d8dd5161a117c6e680491da909162fd8b2b164e17ac2f88dcd048a135c4bb44838ca206fc44c42458b8e17141268b0300062bec57f8b1302f208440b5805f00a6013c6ce840b017a022c122414796362cb459486510d7a051c1eb441d960e19cc3988b1b01fe30e47648341841630cc58941479bde30a44358b22800b2cb422b8b2716362c9435e80d70cae221421d836706160f2c1f680050f721eac3d98b19160e082c0c18234800b2cb458d8b250cae035c22b888508760d9c59386bd06160f2c1f783ed000a287c3df8b1f04a6051c22d8183006a0d046f584ed1382260c58b81c11d7a08d4586820b123a2c644b88e8b107a10721a0c457110a10ec0a3845b164e001450f8b2d16362c9432b80d706ce1af418583cb07ce0fb45898ec90422354c0cb812303762c5c76d8b1913062c844e089c90ffa21c44cd89351646135c69a414788ae221421d8005164e287c3df8b1f04a62cb458d8b250cae035c1b386bd06160f2c1f783e707ca0fc41f68b070ce61cc46988509024a2e046f58b190416049c0a38b2306821a641dd8239046a01ac0bf82b91bfa2c3448f87550fb21d2a1ddc4570b3e06dc3d78b1686832c9459683b1164e287c21d83671636195c06b86bd108619c426a897119ee247432789991b4e117a0a3cb2d07622c9c35e857f185a135c26a88ef1bfa019c20e412796362cb410583b108762c9c50f87bf163e094c18583670cae035c35e887111062c8c12f857f050630b40338ec6824b2c9c3df8b1f16362c4c76d8ec902f208446a98b21032e1ff458b893512e21c4438684d709422c341dd8147057100165968b1b164a195c06b8457110a10ec1b38b270d7a0c2c1e583f707de0f941f9860507da2cac61b80050de2060c0938deb07620d040928291963206ec6af4125964a0ec422b843b006a2c6c0c1844d088a2cac32b80d706ce1af418583cb07de0f9430283ed1d16097c5bc8e8d0506094c47b8b0d1bca07c40e481bb024a070411b8b17040a084c148869317be37343c1831e852310ec1298e8b164a0c2c1b382910d7634844cb89c50ef21e72148cb1b164a195c06b86bd07960fb459588f7161a07c411b8213040a2c7c1fb83e50c0a1f143e08db705220c7c49f8dcd0d9e1a5440e4341964e37ac22b843b006a2c6c0c1844d088a2cac581800315f62bfc438888306822c8c586825f16f237940f882831b6e049411b8257040a084c18f8dcd0906245c20584d7127a1a6e0288b32863f2c345958b0300062bec57f83df0bde07ec2e3840c85230f2c1fb86051c5a0d3c307831f0be1049e22b888508762c9c5968b1b164a035c32b83670d7a0c2c1e583ed0de200d42268445000a0fbc1f38001108a2c145898ec91aa607ac0f881c9024606ec0938b17161a1c9c76d8b1916421ff447b82530dee3a2c7468283136a1b4434d86d30d760a42368cb1b07da2c9406b8b2d0cae3b240f58b170da2348414846f796362c9c5968b2501ae195c21d83670d7a0c2c1e583ed0de2354c0dd8b19042221c459183ab05221e644d6899b185a135c4b94291965a2c9459183ab16360fb406b86571d9207d40f282110c7a2c0c0018afb15fe24fc35b82911b3a05cc41485751d86132446e80c308191bc658d8b07187219cc10582111a623a8c58c4005965a2c6c592865701ae115c442843b06ce2c9c35e830b07960fbc1f682151872060c01a8235046e048c0dd81f116322c340028deb06823a2c12f8b7911ee3a344f6434190e2220c591825f16f20a0c12988f6800b2c6c5968b250cae035c10a843b06ce2c9c35e830b07960fb461c8183046e07c4586823503762c640cb8b1703ee072401a83ef07ce0fd45898edb16421ff447b82530de21fc4002876f0dee3a2c74683ab050626d43c38551130e30ec196868b0682387261dc6cd0da21a347428dd8936b2cb458d8b250cae035c04a86af18751bde21d8b2716362cb4592865701ae0d9c35e830b07960fb461c8183046e07c458688f704a608d40cb8b1703ee00d41f783f50c7a21c443c888316460a0c1d58c3b136a02543c346f18dee1bc24dacb2d164e26d42a88973065a135c19e85dc98770eac1e583f50c7a129c19585e3067a05ca61ccb1b160e19cc39880ff1d9208e411b8b1302fe2e0436a81b7163130de22b843b163612542cf8c17160e354c07f8b1304722e041058b18910b2cb458d8b250cae035c59386bd16520da424a8b071c020c2c1e585c1110a1e9c3da87ad16322c5c2b38d4a910b) (ReplayFast.packedGroup 6 0x2c6c0c1843b0e06003c6f68e0502b621fc74882ff04be2c4c49b893b1632015c0808e631cf20bca19bc119164e2c9435e80d7061637bc1e58b7907e625cc49c89370ef507ee0028b270282285c22b843b16562c6c58386730e6234c407f81fb0e06003c6f68e0502b621fc4488dad05fe2c4c08889371276109412f8dcd00ae3a442cd82f30c0206542cb85ea85e72b2c0c68d1a83f72cac5838b1b08ae19cc39880ff164e050469880050876046450b884300122c9435e80d70616198c1e583ed0c0a0fbc0ca8839163e01ac11981b30b3e2c6475c8efb0aa2262c1ca8df680d720e458f82530ffa2c8441e811900d601c42768b76832b2c9c35e8b2b1a3a34346e689391b0617ac08885511d710506595800508ae2c9c58d88430ce22ca440084950a86197458386731c021cc469c8443089603fc28480830e0628740078ded1c0a056c4b88b13022224dc49d8dcd02f2015c43981411b0617ac1cb839f11ee37544758b0d08be0124465871116660bcc0a9414184be2c4c02b817905fe03fc594865d1606210c001867115f617dc2fc86010c1205bc0b58acb05ce077410783b908ea065458b845f038a1d143a0853d028106560018afb15fe1f14388870d161a380c0fd88fc81072cac58d80ff164e3804594865d0a8620040018afb164a1af406b830b07960fb430285c107d20fbc6c185f11b9a119c68e8839107a1ff403b8b1f1642094c1ca8b0d0e1a1c3c58b81c50466169c0ca80710a5a241c0414245960e380458d8b250d7a035c18583cb07da1072002c457164e2c6c5968005001e091419b8a230b1623845a384a1161a05fc022859908761ee43d587b30f620c141298b19160e2c5c73181e701ba054c12582c9047213fc32b88588b33115c5938b1b1652125432881d1160e38043d387ad06de2c6458b8e630ace15240f388f0866f09145938005001e2cb422b8b1b1656192c19b8a250f561ec44b88b19162e3734731854f167e07ac2fd85eb1532165a19bcb1b0c96115c5938b29092a150c5838e010f4e1eb41b78b19162e398c24182f78b6a2cfa122cb27000a003c3818b2d08ae2c6c122887f144a10ec4b8897309ae0bdc034807300ea035406b80d101a6216447487250bbe162c5ac84a113c63424451825313820ae42ce84950b32306460b8337160e1cac1ea83228bbf115c21d8b2d16362c0c0018afb15fe2cac3258dcd084a0e7c1e4845b088a11344e18d9d0e4e26644098b2287932cac1cf8b1b160e19cc39886cd01fe1b9c46c85eb0e1a1c442fb8e5e85ef115c5938005001e09145128971087621fc3818b2d16361a4c22d89c105ee162c4708b590942278c1828253161a216447980450d7a195c1b383c90bbe0ae217bc24508ae2c9c0028a2510fe10ec349845b13861134222800f165610943688b27001e28944b88b2b1b9a2c6c596864b12e6135c21d887f0e060bdc18582ff060a23a45908deb11ee1c9445d8b13161a2c8c10881f110262a0217bcb27001e28944b88b2b1b9a2c6c596864b087600d44b984d710fe3a34581800315f62bfc3e286471bd6249c17b820b04262c64745899b06ba0ef412f87270b8a17242e38d9d082e07d42f585fd0c020a0c1758253054d1c9e2fa86430c510bde58d8b2d1656192c581800315f62bfc39382f70bf618cc2f585f503ea36741e280550bba2ccc4cc8b228e4f2c6c596864b006a060c11a8237037607c458c8b0d1d16266c47b835d077a097c12985dd0c6a0a0a323cb27001e28944b88b2b1b9a2c6c596864b087600d40c1897309ae2c0c0018afb15fe2c4c1088647049a17ec41985eb0f0617d40f881f50b8e3674586840b00a623dc01f82428c8f2c6c5968b13042221144238b27001e28944b984d7129225c45958dcd0c96060c21d887f0e062c0c00187c51aa608dc0dd81f116322c34745899b11ee20ac1ae82530dee23a474088270c8e177237bc3ab18591a4e5938005001e115c1228a2512e625c421d887f165a2c6c4218671160e19cc39886f70b1623845ac84a1060a094c586845f02fe01143d7869309fe0ae435e88588def115c58386730e62289443f800f16362cac32586f101fe37342fd84250bd61b4635e8597873e2162212c5990aa22702122c005165a115c5938b29092a2c1c3398e011a72110c2258509084a01d4182858b048910965938b29092a2c1c3398d390a123804225844308ae1cc458d8b2d0ca200140078703084a01a4031807301ae034406985970d2a288c49a88a311ce23ac26b886b16461594361892707862e046f58b1904be398c6a146c3965a15943288b13042205ac3178eb28d2b19440078b031086000c3388afb15fe2cac2a180ff072e36741cf8b1f11ee206c586845f12461c4436185f28b2f2c6c21280d700d22c9c59484950ce22c1c3398d390a123804225844306de115c3988b2d0ca20014007870315fa165c5c08deb1632398c2b3862d1446162c4708b59168e24d426a825309421d5c15c86a50c6e1a0431088a1078e23aa316c0d301a22ca43288b0300062bec57f8b2b0a8603fc6ce84830c1217c22cbc07300c601a45938e01001e2cb422b8b1b162608442cb858b16b22d1c49a82530942135c15c82cb02d5165e58d8b2d1626084406980d100e6018c700844b08861944581800315f62bfc595854301fe36742f885fb0bf2))) ((.seq (ReplayFast.packedGroup 6 0x192c33980051432373c007808d010616d42d885b30b6e1074034806f00c601d406880d31af609f413f88f704aa03740398b13170237ac58c82610d2a18b206ecb0d160e2c6c6e780ff0e6614243258b2702f2084411d81bf038a2c6458b8b2f0e2205ac0a984d71b9a25da041cb2906be16a4009cb2310d6193a002cb2716362c0c001867115f62bfc22b8005001a1a7403e868f0d2e1d9c3b2870b0e0a2c1c5868b1308b600d459480830232285c0438825060a094c0228ecd00ae05040e686db0f561ec47468b19162e04040f380dd025e05f40b180d702c205d414a81331c063b6c2cb80130cd9050602b8253060a2ca450b8119006a2c6c6b78b2304be03e443f808d1d22270c1418b19132a0a740dd809f1a4503e659286bd01ae26f41b9408796521d9c5838705006a1c2c5898765161a1a5c03e800d16362cac0f88087039a1eac3d88b19162e040410380dd02fa09240b0823d1c0601a458f8bdf124607e2043cb29142e1c1408c870b16261d9c583869d001a1a8458d8d6f1646021c6f6887f04be3a444e18b19132a06ec04f8101040e0d5c6f78d1a810f2c6c3b28b0d165607c429c870502322ca43b38b0700fa2c9407880d70616198c0dd8edf1632181475c85510109020e59380050ece2c1c22b870508b62ca401a870b16261d9458686970d1e01f434e800d0d422c6c59682110106289407c882504a6011404381cd0f561ec458c8b170202079c06e817d0492058411e81530432247c26b8852810f2ca4512887f163608445838035161a27040aa898513062c5c0e081e70282195c42c87011146011c36680d506e2021c11e8333064505065838b0d162e037458d81e7038205740b181911632021c091c0950d8d03e63b38b0708ae1c1422d8b29001a01f4347870b0eca2c34041887f165a00d45898b1b165607c432580f9039a1eac3d88b19140a2c5a07ccb1b165a2cac3258765161a07c43b38b0708ae1c1422d8b29001a01f4347870b010628945898211089a11143508b0300062bec57f8425138603e44748725010a17ec3218ec90476034406981bb1b3a2c644cd8172810b1d945868b2b03e214e434b800d1b02021207ccb1b0eca2c3459581f10a721a5c03e800d01ae08dc2fd8ee7010b17ac6e68bde81072c6c5898b2d0422116c59484570f8a1f0c59286bd01ae0d9c185865707960fb41f382351d92073409181bb038207c476d8b19162e2cac5908dd91306287c41683b71392135c4cd8c2c800b115c5938b1b000a021404181cd092a060c594843b011e1b6c3d587b1142e046458c8b1701f22c9435e80d70616050459587bf02961ff45bc8b211646264404983d307e20f9c0fd8853127224ec70d847a82972c9c3df81831a3a25cc0fd8939126e24ec70d82cb08f62c820a0cb1b03d603c207ccb27142e10ec58d8703001e37b4702815b1122398c17f8b13126e24ec12f817700ae0bd417940f196362c9435e80d70616198c1e583ed0465020e042800508ae2c9c4218671160e19cc3d98e010f4e1ed43d68b2902322c6458b84430896020c50987bf163e0c140788e0511c204446f340f1964e2c6c59286bd01ae19a45b883ed1bc63af45898de11619020e5948b170a922c645938b071c02046458d8b2b0cba07ac0418ded1c0a056c7318b13022224ec59f817900ae1cdc126824f0b6a03c40b581a10b4d020e58b8b1b165607ac594865d0a922c9c5838e0102322c0c0018b2501061af406b830b16e2366c1f686050b820fa46e68b3f1bca17c42d38d1d033e119c296807701f102160028457164e2c6c0a08a130f7e2c7c0428495165235bc276843b16462c9408c8305006a37bc35e80d716f20f4c68e83f103f502160a08457164e001450987bf163e2c6c58386731c021cc469c8119060a14241648b250d7a035c0a580850b3635bc5918def1c4a0fc41f981fb1a3a214c3fe8910810b050458384570ce61cc45938d390a12052c58d800505922c9406b86bd14261efc58f8e0104a60c1408c8b0300062bec57f83cb07da0fc41f983e507ce0fbc0fd8d1d10a620f43fe808500d624e449d8b21162604442cb8057132611dc0b5816f041e080c2cc841f1ade270c22e8b22883f11ac20f8b1b0b3e0cdc11981490949052e22b800505922c9458d8b290cd2052a164cb2714261efc58f8e0104a60c1408c867316362c0c42180030ce22bec57f8703001e37b4702815b11c22d1c0468b13022224dc49d8b0d08be09640bc805710e60114388825f059207ec27f86bd07320e2447588cb136e2ccc107820305f2165c141802f01890b2612f8b1300ae05e45868b0300062bec57f82c905960b3c17d815302d6165c1418b3303c607bc107802f04e70ee4062414b964e3804594844b08ae001450987bf163e094c182811916362c0c0018afb15fe1fd43e18b250d7a035c1e583ed07e20fcc1f283e707de07ec68e8853107a1ff403b893912762c84589811102f2015c0b5816f041e080c19b859708ee166423584a502960f74139818d05c62c8c73683b30d923baa2cccb1f04a60c14581800315f62bfc15c8ab70581165e0158906866f2c6c07f8233038a2c5c388870d1c062c320fdcb1f04a60c1412c891d1c120ae20a0c00508ae2c9c58d8b2b028210ec50b81fb08b600d46b78b2309da2c94331833689db2c9c50b8d6f1646) (ReplayFast.packedGroup 6 0x2c3448e870d0fa21d244ba87a1027e1cfa09cc4c90aca121409c816d0c5e0b2c27f8eb282032c9c5838e0100e2005c2c58253060a288c007870300e6241458d8b2d165219441b78005010619042de85b70b7217046bd828500de097c0a38b210202050e1cc88a30712125c47583c3118a28aa080cb2d0aca19441b78b27007a275a061c70310ea2bca01ec91b03f5005e58d8b2d165219445938b071c020dbc0028b250d7a0c2c5b885c102022c9c5838e0116520dbc592830b1636001435e865b162e2dc42e08073120a2cb432880710ce600f41058211042a2c4c6f5871b116e1ce4586871102fe05542a185470a76005c11285a30332030a00bc3ef111e0f945938143163e20e400b4143961a223c581800315f62bfc1298d7b008a0a14017815304c212142054017961a0fbc1f28b271606000c3388afb15fe2c7c412891b0092050c23b802f04ae005c1ec415596362ca4328835f0b52030e59185690d761e6201ecb27160e3804594836f164a0c2c58d80050d7a196c58b8b7107da035c59686510ce600f46a9894b162605fc45b8b0c807b2c9c5838e0116520dbc592830b1636001435e865b162e2dc431e8073120a2cb432880710ce6073c06185470a76164c01e8b1302aa1ff44ac8b211762154a01ec3ef0c7a2c1c700830b165a2c0c001867115f62bfc6f5871b116e0ec44478739161a188438884c7099a102c0178257002e00f41ec41558a762c9c59286bd1c020c2c1b78b1b16e20fbc1fa863d01ae2cb43288673000a2c0c0018afb15fe1fd40a5868d0d0e20941298d7b050a00bc015831902aa2c8c35d8d070dae219404a832b062e0e9c1bf862482ab14ec2a3836f165a2c0c0018afb15fe26ec1328d1682972c9435e8b2d02662e8c67b41338f8a1f0c26b84d31c6d030e5948b1b039e06fc5938b071c020dbc592830b000a1af432d8b1716e20fbc2e083f501ae194433987f50f860d7c2d48b230c9e15a42b1855d0d76219442d83b701862c4c09986a310721b5c58f80951739030e59186bb164e2c9435e8b071c0219cc0028b0300062bec57f8b0115fa1fd46f5871b111e1ce43cd876f0eee1b5c137820114fe094c061802f065a0c6418b41339636073c0df8b27164a1af45838e0106160dbc5b883ef07ce194433980051606000c57d8aff026629fc485802f00563b6c08d8c1482672c6c0bc8b27164a1af4185836f16e20f9c06b8651000a2c0c0018afb15fe09bc41288f70dae01245868095094e095c12a813300c200ac2058139099205b2099c3ef1606000c57d8aff0f8609fc1ee802100ae3632039cb1b165a2ca43288b27160e38041b780710ce6001403988e1011a162c586825302fe04cc58c81bf0ace082c5a98b3682672c6c593807100e62384586817f168e12842c58045001e24d45ac8b070ce602343998509165a2ca43288e0106de00145978b13042204cc041814b0027168c0cc801282972c6c5968b1304222c9c26b8e010b16094c1828a23001e1c0c3288005039e164c0978b230282018426c86c3059613fa0a0c253060a0dbc6bd8d870c6a228c75941338b6616dc26c8d7a80e72c1c33987330a12373c58d8b2d165219445938e0106de001459286bd06162dc432d85c1162e1c3458680731702040658c81bf0ace168a039cb1b02fe2c945938b071c020c2c1b786bd16e20fbc1f3863d165a194403880051606000c3e18b131db6084459087fd126a135c26c89bb02d605c4591805b009e04e46ec83b70c42188c32785630aba21bc20a827f04ae09545c94071960e19cc5968b2716362cac32580710f6624046988dcf0a1201cc054870310fe28944e189c101ba1b3436c80d5127e1e543788b1904a2082c2c181bd0359037659585511086002442840a99636192c5838e01164a0d9c122407396562c1c58d867300e21ecc59389011b9e03fc596864b1c0200141b78543048a003c43f8d051b5a193c26b8dcd00e62c640df820b114e16aa039cb2d160e1ecc59589011636192c700836f048a21fc3278a25001e1c0c2a186731b9e03fc5978e8b162605e410880730de230d403480d507922162039c5fb0c6617ac1cf8eb280e32c6c5968b2b0c962c9c5838e01000a2ca41b7854300e21e9c3da87ad1632168458b820b05ed01c65958b290a862c9c5838e0106de2c6c596864b000a01cc48280dd001e020c2da86410b6616dc2dc85bf00e201bc03a80d501a2034c6bd827d04fe23dc12b8255161a07c40548b19037e36e2054cb271c020dbc58d8b2d0c960014581800315f62bfc054812f1bd62c8c589886d0aca099410e8d9d0bb63b0a038cb27001e2c1c700836f16362cb43258673000a04045898deb05fe04cc0548b19037e082c6f28235161a01c45cb413386de2c6c0e781671bca35ec61540a9965a2c6c0978b230aca02a2097c70310d6341a080cb071c020dbc58d8b2d0c961f143e182111d92354c0f880ff03ee07ac0df8b0d0e722c5c58c88f7116e14246bd830504a60e5c76d806709b22c8441686870e8e1bb477b40dd96562ca42a18b27160e38041b78b1b165a192c33980051086002459286bd01ae0c2c5be88490cb60eb459183ed0c0a170458b88650d920db4241898d02be2c6404a8ea70dae11847648d830d462c4c6e688b717be0e54586407396562ca42a18b27160e38041b78b1b165a))))))))) ((.seq ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x14c0538a2510fe2c6c00b81bb16323a2c3818b2d1d02003c47481c9020200d40028b031086000c57d8aff02262c4c6f58d7d0c6a2c2c2ee8625122e13346ce8dcd0a9a038408ec255084d044e3818b2d1d0200d4581884300062bec57f81130c6a177431284cf1b3a153407082550936109a089c703165a3a0458c8b0300062bec57f8b0115fa35f4436827d04fe2c8412b825504ca1c7433f80ad1b3a03040408173018a18ec188834c816321fc7458a250e062cb40048673120234bc09786cd1382270c40980dd111a1cea02ac005164e2c6c0e5864f0a8601542d540a7802e00d45938053001e2c6c0c18b2d000a2c0c0018afb15fe2ca40e5836f002616d430485ad0b5e16dc2dd81610cea21f4046864d1da2193c5b08167041608441028213042a2c645898deb10f60bfc4ed81770b16094c1438025086e097c0898b23023a046c35d80a7038e006458b87a31a5603540584177964e2c4c6f582ff1636060c01a8b19000a2ca40e5887b16c219d41b786511606000c57d8aff1656150c0ba8253072e0a1c012843704be044c591811b0d76071c00c8b171ad61e8c5428d2c82eb2cac17f8b1b1606000c57d8aff0f8a23dc5868de503e2037c070806301a61c8c06380c504c604341778d9d054e37ec2f94167965a2ca40298b27000a005c58d81cb002616d430485b702c221f4327800f1da219d42dc85af0c820dbc3288703030608d44a5823900d201d406a81671656288c3ae8e7d0e4a228c505803d1ddd059e5968b290c9e0dbc58d8651039600d40028b27108a00242a181f103d62c3458b88f704a60e5c14381630d8e2c644d28535162637ac12f8e73078e282c31282d30bca0b0a0b1cb29012a1abc6b5416196520dbc58d8651039600d40078b0300062bec57f8d7b0b1623dc5958b0d0a8605746f281f104220814109807501a61c8c589827d1bd6095c617401396520dbc58d865100250576594836f1636072c19280558b6a04fc11c88f71de5014e00b8b2d164e01c40808b1d164e2cb400b807102022c6c592865701ae1af40c18005006a0d9c18583cb07da0fc41f78d7b163e20e447b8b0d028207c4595803d024a245c26b8291164a0d9c002830b164e1af45968b1b0cae035c1e583ef006a01c4080827d04ae000c57f8afb160609fc0c18d7b163e20e447b8b0d028207c4595882500920f74010811b12021a1c71088a503e6079c58b898307e200f450f89f1112e1ec40f781e307c618f41f680530416084410982251626012c67a887b04c2044a029cb2d16362c9432b80d703062c0c0018afb15fe08d40dd80531bd60ec402a86230bae0312029cb2d16362c9432b80d71606000c57d8aff16022bf4589810500a6015c0a580c51bb2266c1d38e850f761e620a0cb27164a1af458d865701ae0d9c18583cb07da04040028ec903662c4c6f588811646049e4388e8b1631049650f87be82031f0c3e0888311fd01c658d8b250cae035c5938b2903960da40388b1d095e39ac4378b230aca37bc47a4071964a2ca41b48b1b0396195c06b8b270d7a060c0028035061601cc4df865b07da17041f18b23162e354c11a83791626082c10a864f0ad22c6436487a310f61e6200bcb2d164e2c6c421867115fa2c1c3398e0100e2005c3d98901143e34c46e787bf163e0c140808703001e21fc68288e109ae2c3422f80450f5e0dbc328864f024a2c64088820b1bd61d5c35286810e021af406b83b1185904965968017020221fc0388b27143e2c1c48088430ce61ecc6e7867111c2117c3d7864f163619444c189cb0f7e2c7c5868045001e36b42508d0509ae24343818d311c0200145978e8b0f2a2c4c697821102ce0502080cb27160e380403880171202287c3df8b1f04a60c1433987b31a6214246e78b2d000a2c6c59286bd01ae0d9c32b8edf07da0fc41f283e707de07ec092897110a62e046f5883d09ae2c641d889df024e082c11a8cf7037e160c4e1401780e22c9c5838e01165a001458d8b2906de194400b87a70f6a1eb458c8b170416062c2da85c10472079c586807311c2162c482813e80e70dbc59286bd06162dc200bcb1b165a2ca43288b27160e38041b78071000a01cc48280170b16040458c81bf0ace082c09f85a2820301c459380170b162c1c039890516362cb459486511c020dbc00281010416084410a8b131bd61c6c0a185b706b2020c0098b2906de2cb458d88450012073c2c9812f134e2c8c3cc825f077a27920a1c253060a35ec142803304be04bc591410180e22c9c00b858b160e01cc4828b1b165a2ca43288e0106de00140808013027f16d42db8d7b00de347a080cb27160e380403880170b16094c1828a23001e1c0c039890516362cb4594865106de00140e281cf162e04bc5918565018604045f7854b0a8e14ec09f8b131bd60ef412f82850c6a0b3c1ac862106a2135c18e803d12e904fe5948b2d0aca2c9c700858b04a60c14511800f0ca20dbc0bc815f164237ac09f815d0c6a1af40a1415f89a60ef412f86210c6a0a120aecb2d0aca2c5c5938a23001e3804423884516022bf409f8635059e00f44ba84d70c4e1884759815512920ef44638c1d0d0637620aac7c9028f274c4f8413f962e2c9c700858b04a60c14511800f06de2cb4581800315f62bfc57e8b051af60a14436806700c200bc132840b0272) (ReplayFast.packedGroup 6 0x97c10a8213040a060c57f8b0115f62bf40088bb718922c0c00180010ce2211458280750b8a17242e3861106ca33546038bfd17ee2fa4020825301160194215810f024204344ed84c505c6016c3b0873d17c22f646398bc7177230445f586ef184e0a22032cb2b073e0be42fe8b271bd60bfc581800315f62bfc0328051051a0bb402182b31b3a15342f5406584a62cac2e385c90b8a0e7c17c82cf164e37ac17f8b0300062bec57f84c500b2377417580cb057212646ce840b017a0192065cb2b0b8e17141cf85fd1606000c57d8aff113e0ad42f5854d1b3a0194205408b852e17f459581831606000c57d884515fe2c340228d811c060a342a6812101be0144215840a80830e7c0078b1f11ee227c0208b0c80eb2cac5968b270bde18a4036cdcd00ab135c48b4041852a0be431a8b131bd62cb4581800315f6211457f87c50b8a17242e386110082017c02880550856043c4ed82eb054e077c15480658116032a020c2f90c6a2cb40018afb15fe1f1414682ed0082077a02acb131bd62c64581800315f62bfc3e284f3025a1c844ed80d905d60ab4153404f96562c9c02980a7144a21fc0808017006a003c3818b1b03062cb4002804f00aa2c3447b830504a635ec1cb829f0c6a0a5411a823900d2035c0fb885911d201643928dad122e04a426b87150c461d1c2f2867d1b0d01560278b2b164e014c0538a2510fe040400b8035001e1c0c596800516362c0c0018afb15fe07c411c829f0c660154032807501ae0344069827d04fe23a412a87250bba18942188d9c80ab2c6c59581f1047217ec1248b2d164e003c080887f00aa289401a870303060014581800315f62bfc081806d06160bfc42c8b211bd60e7c38e8b13164615fc2c0857b0aea2c643d589c3138e24042a881291a2217c42e384f282071fd43e183550aae1fcc591406d800a0a7c593810104fe10d413e825504ae18cc43f8b2d1606000c57d8aff00da2c8c7458999163239cc50a88bb1642223c20585c7098e188a036c29f04fe10d43198b2d0aea05da032cb1b03e208e43198249164e014c0538a2510fe005c01a800f0e06060c59680051606000c57d8aff00ca0c2c17f88e91bd61c94589823f0c4a133c26b846d0b8a34140948d1109e5019658d82390c660fb414f825104922c9c02980a7144a21fc0808017006a003c3818b2d000a1fd43e1827d04fe05cc12b825516463a2c58c80651182281c42f83b1127e37ac13b8b1280cb2c9c0078183165a2c0c0018afb15fe08fc3128a1509ae11b42188d0506ea102a027cb2b164e014c0538a2510fe040400b8035001e1c0c596800516362c0c0018afb15fe07240e681bb03822c6474580651af60e5c2fe8635009e01a406b80d101a608b442c8e8100b2245c26b86210c46203c2bd85511b3a12642f54059872e094c1828dcd102a361a027cb27014e040400b8035000a35ec1f782cf066a0a7c1cb8253060a014c43f8e8b162e2cb40078055144a1c0c58d818315f62bfc11b816703ea07c40f2885911d23a04586883f00da266c407857b0aea1e942a8832d0646044c1a2831106860cf404a86b70d9a236c345804f162637746e689210572017c01f829300b1013e31a8397006a2cb4000867115f62bfc5808afd0266188c2e385e506ca33546038bfd17ee2fa405c815f17d6013c081415f859e094c1828b031086000c3e2803f00320b0c5b18427007101b658d801703062c9c0538101006a00146bd829f046e07c45868053144a21fc7458703165a0fbc18281671d0207940fa8359059e0cd431a839704a6003c2ee862509ae17242f285e3122e248415c82c100be00fc0368b131bd6097c089893f0d760d2a089ccff0da6025419140c7800219c457d8aff16022bf42cc8beb017e02e2036cb2d0c6a18942368b0300062bec57f87c502be04cc59082a50d060aa406380a1052501965938053014e2cb400b800f020221fc5958055163607240e681bb163202c451a8e8b03822c5c51f8a41148628bc5388a4714e629dc5128a7b14ba293c01a8703030629e40028a6514d629243e28a510fea295c3e18a4d0f82292c5808afd14a62c7c47b8a39161a07c45228113046e093414f85fb0c6601b44cd880f0af615d41aa8a6f0f4a15445308a5914da05dc032830b05fe298c42c88e914aa2c846f5839f113e22ec33f8a3b1626041452f85f10bd6296c3b78a3312a218346e68a3d0f3e1e6c0908a6914ce1db449f8a31146e19120bbcb2d1606000c57d8aff1afa21b413e8deb04ae09545898d17064d01b658d801703062c340f882370c660fb414f824b014e014c43f81bb16323a2c0e681c9164e28940808035001e1c0c59680051606000c0008afb15fe05cc036806506160bfc7408deb0bba189458984d70992133c09985c5122e1a2c6e68d3702a6196449f812104ce09020b9cb2d1606000c57d8aff1afa21b413e827f1bd6095c12a82651626059c74085dd0c4a13241d741678d7a37bc1eb411396362cac5938053001e23dc58681f1163e029c43f801703762c6474581cd144a040401a8703165a001403a80d701a2034c42c8e81073e227c089880f0af615d42a881730bfa35f40b38e2882e72cac581800315f62bfc2f885eb093636720b3cb2b165a2c0c0018afb15fe21b413e825704aa102c6ce84c90be2190c3114113964e))) ((.seq (ReplayFast.packedGroup 6 0x2c9c00788f7161a07c411c829f0c660a0450a826304c20102065c0a7164e014c0078a25002a0d9c42c8b2b073e2c6c596864b0e0621fc1ae8b230e3a2c8417f8e8b1632082c00b81bb11d222fc392883f04ba040401a8183000a08d414f82cd0c660a0450a826304c2010403a84d705a6245c6e68815058101d60298703164e029c512887f002a0d9c1ae8b230e3a2c8412e8005002e00d417f810116363a2c58c81bb165a192c1058183046a0a7c140826104c6003c47487250c6628541268249117e216441f8b0300062bec57f8b0115fa1fd43e186210c4611ec4cc85cb0b8e217449f80751b5a143c29a812909e62c3438a808b0dd61da43f5876b1b561a1c3b0408b961a2c0457e87490e861d1a03ac2cd073e0bfc6e68815057201b62cc805f048d010631985fb16560e7c596864b164e003c57f8b0115f62bf40088bb716062c1458f88f7113e2c3413d81f1178e31cc5ec8bdd17ce2fc45fd80410c4601b42f740418012066c58188471086000c57d884515fe17242e38c01181e13cc606854d09360f8200acb2700a6029c512887f0202005c01a800f0e062c6c0c18b2d000a2c0c57d8aff16022bf458280410cae0884325885911d22cac44d88951146228444e87250b160c141298d7b0c6a0cd416782f9052a0a641ac803d1b5a245c26b804f02520054034806301a2034c27f82bf08d20d9466a807516461c7445f8b2105422d9a03acb03160a302c5ff8bf917da326c5ed8bd3179a2c9c000867115f62bfc5808afd167a23146ee8b6717862c4c419831117d600641954015802e00d458d8183164e029c080800500a62cb4020864b1656162c6bd8295001e289432b885911460b3c01e8dad04421c0c43f88e90e4a18d419a82f906b2245c26b804f02520a7c12983051142226c423884516022bf411e8055002a2c8c745871d117e2c642878949183a14d43e689f110821eec3b0805b0d0e0a3402281ec802b029c58d8b2d0082192c5958053164e003c512865710b2226c451858b04a6040400b8035000a35ec19a8183052a0b3c01e8dad04421c0c43f88e90e4a18d417c8359122e135c027812900aa04ac44e86511606000c57d8aff16022bf400a8b190afe14d41ba81090c3e2c4c0ed805d1bd6377460e825f017e22fc6db82fd0b32007e27984230832129200acb2b1136228c593858b04a6040401a80051af60cd402a82cf007a0d6417c8635060a22744508a2510fe2cb4581800315f62bfc5808afd0f56203c4e3861f132e076c02e8c1d0cfe02fc5908b33003e097c02f85991b6e0bf40a78423094a156c23b801500321554191405d8f9a051a02ac98513060c8c0c78b16809f094c1828b2b1142228c43f8703165a2c6c5808afd039a06ec0e08b19162e3a2c4c1880f0c3e055460e867f017e2c84599825f00be014403284fe80832c9c02980a7144a21fc0808017006a003c58d8183165a0014020858b1af60b3c17c8295009e082c108821516322c4c7458deb077a017403180d70452216443d88a313b600f402a8b3280bb029c029887f16362cb4027820b16323a2c5938211162637ac1de825f0f5608541098101002e00d400280410b1635ec1ac829507de0be416783350c6a0a7c1298305144a003c38181831606000c57d8aff02ce216468488e9114600f46d68b47122e377426b8b3305fa017c02884ff00ba019443d8233025604a40a78423161a12943ec8715095a156c23b8b9f01b2005400c86ef08062c5c1918799130626c42aa406596323a2c3d58b1b0392072c0e08b171306203c4e389971b6e0d2c49f808102261564210855480bb279c2f3880f0c51013e59380a70202005c01a800500a601042c58d7b05f20b3c31a8253060a289443f800f0e062cb458d8b0315f62bfc5808afd160a013c034806301ae034406988590e0223a444a88a3113a13fc392803d057e11a448b836509ae3354311838116ce22fc4628b3d1645013e59380a70202005c01a800500a601042c58d7b07de0b3c31a829f060a289443f800f0e062c6c0c18b2d046a07340dd81c116322c5c745898302ce3a0440788590c42228c26b803d122d01065938053014e289443f8101002e00d40078b1b03062cb40028b2b009e082c108821516322c4c7458deb05fe0ef46be85fd0c6a0be414a804100c6035c114822710b221ec1cf89db1666186430880748083005c01a80a700a621fc58d8b2d009e082c58c8e8b164e04040028211162637ac17f8d7d052a0fbc17c8635053e0ef412f87ab042a084c1028b2b144a003c381818315f62bfc3fa87c30f822d140b38b4f10b223a45af883f0b9a010443d82331bca2da44ed81f503ee2c3447b825316ea2dec5c28b5117422e9c0328bad18062e945aa808b16922e2c30c857b19ea0c4400f805d01b1022e58989db165a18a459d84d7132e344c3ac4065964e003c58688f704a60e7c17f80350bca1844171805f00b2361c6d6881702521c543a340419656029c5938053001e289443f8b1b165a013c1058b191d16005c01a8101000a08445898deb05fe35f41f7816710b20e7c2fe87ab044a0104307880f0aa217c2020cb2700a6029c58d801703962cb4027820b16321eac0e480b1044a1c0c007887f144a3a2c01a8101000a08445898deb05fe35f41f7816711d2216441f8b2b073e0be431a85fd077a) (ReplayFast.packedGroup 6 0x245c5ef8901127224dc0248b0716262c8401a8b6c80831fa44c98b27142e040458d8b2b0cc60c2c35e8119000a2c0c0018afb15fe37346c185eb0bde14fc2a685510c2e3ae44e3890112a621c45838a0d164600d42e8886d04fa09fc12b8aac803f2c94185801502322c6c06b8b270d7a2cac3318edf0a4e0fbc1f383f10b8218140028b29055e196c192836d0a862c6458b8b070b5216843d68673003e010435188390dba212c5794041802a2c9c08c8b2b000a2c6c59280d7055e2c6418586bd0cc63b7c2e08b290a8616a44d08325160e19cc32d8b170f5a168429383ef07ce0fc41fa86051606000c57d8aff00ba094c7738041161a24ec30d842f0e1a006c6bd828500ce00bc0158ef908f21f3c12f8b231cda161c432852f0659017600a8b2702322cac0028b1b164a035c1578b1906161af43318edf0b822ca42a185a913420c9458383ef0c0a2c0c0018afb15fe1fd43e188f7161a07c42f585f11b9a37ec24d852d1a3a2f7c48286871d9a223c0298257081615ac5918e6d0d762194456885a80a72c0c0018afb15fe09f4142802f1781007e5838b2b0a86198c18586bd0232007c1298ee700822c3449d870d003609f414280671df2014c41c87fd057e0b4c5904053961a1f143e087cf05a60afc33e8822803f2c7c41c801e80832c1c595866306161af4581800315f62bfc1298ee7161a22dc69f870d1626142400d817904fa0a14030802f005610d40b582250bd617c424c84811421007e595866311ee206c5868dcd03e2360a00ac053002a005e58e887d1c9d00565938053001e1c0c58d801703062cb40028b0300062bec57f8b0115fa00d4053810110fe289400a836706ba097442c88e916463a2c41f87250e3a22fc58c8b2103760bfc020858b1146227460e80c1003e017426b860b098e13342698d05122e2c4c287891d03f6086c58682c7059e016c022837502520a0416284f301be0b4c06880d3018a0c541c2405d9602014c3818b27001e029c43f8a25002a0d9c474835d164622fc57e88590082307444e88a30e02162c38e8b2105fe2c6c5968e8b1632082c00b81bb0e4a20fc12e836f006a060c0028847108a01d4036805d1b5a245c319862b0c6e252411e81290f9a04b40a3814f057101d65908aff16022bec57e8011176e2c0c582806900c603440698b0f17922f446428be317d22fdc5fe810d057e0bec172405d80ea2c0c58280530e062c9c00780a710fe289400a836711d20d7459188bf15fe2c0457d8afd00222edc020870104f62f1c6398bd917ba2f9c5f88bfb10b2307444e88a30b161c7459082ff16362cb47458b190416005c0dd8725107e09741b78101006a060c0028847108a01b46d689171292017411e8249053e04a414080cb008a2c343e5814681970b341b0824280bb2c0457e8c1d113a228c2c582ff165a082c0dd8035030600243e6805d0c3e15f42bb819b025a032c16282c7059e0144094828105aa051c0a78120828f2c3438a808a82432c0c423800315f62bfc27981450871032e17f8035108e210c42282b9057e048415182a10502303c6008295019504b602480451b7a07b2090c8471086211415f82a305aa0a8460781351802032e6068423025101b617f8b1b165a2c6410581bb006a060c3388afd094224740fd89e3161a0b341658045047a11ec560868103ce016c02b8b170d4a1ec433989c10a1e254c10d401f80ea014c0538b27001e289400a836710b2010444e88a310fe1c042c5870306ba2c8c38e8b2105fe2c6c5968e8b1632082c00b81bb11d222fc392883f04ba0dbc1b88101000a2bfc5808afb15fa00445db8b03160a01b403480d101a62c3c5e48bd1190a2f8c5f48bf717fa043415f8637003e135c26a84d31a0a245c589850f0196086c42a89af0d1634da086c2a305420d9466a8c06803f001400b8053014e2c9c080801504ba003c512836710b21c0c43f88e9165a1c941ae8b230e3a22fc7458b19008201d40368069113a228c2c58b2105fe2c6c10581bb06de00d40c18847108a1884311857d133215dc0658dad122e252402e823904920b341ba8129003e0ae202ecb0115fa3074512805d0f9a260c58b80e903ce2e7a065cb1b123a07ec4f18b0d059a271c11c87b103ce2c5a036cb0115fa3074060889d11462c9c2c58b2105fe2c6c596820b037600d40078183108e211411a8249053e0b343198281007a098c1308dad122e04ac09484d712922c2c0d386230aee007c03684fe803f2c0c0018afb15fe119c00f407580a62c9c020858b0e06029c512887f002a0d9c1ae8b230e3a2c8417f8b1b165a3a2c58c820b002e06ec00788e9117e1c9442c883f13d2245c26b807500c60344069810c8083014c3818b27014e289443f801506ce0d74591871d16420bfc58d8b2d1d162c6410580170376003c47488bf0e4a216441f825d06de04040028b2b0c960e7c065806900c603440698041021e043426b89171b9a205415c82cd0bfe18dc59f85f50c4a2c5c2a889991b510436596810f16062c1457f8b0115f62bf40088bb7189230445e38c7317b22c6c3258b210c4618cc31c823905ca079415182a10219043e5818b0515fe2c0457d8afd00222edc6248c11178e31cc5ec85cb0b92171c086c36519aa301c5b38bfd0d562fdc5f48be080832c6c5968b2b0c960bfc10581bb006a))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x1fd43e180bb01362c1c0c181cb02f22c8c439886b117a055458c88610cd2267c2da85b9016a252a0bccb07006a2c9c6f682ff001e287408c825f050e0b3c17c803d168e25d4487813d927224dc49d8b1300ae0bca04dc0bb00da2ca4593801f001e005450e8119000a2c6c3fa87c302be026c591887310d622f40aa8b1910c219a40df899f0b7204fc05ac03d1c3625d204dcb27003e057c05d806d04a62ca400a8ded05fe003c50e87030232001458d8aff16022bec57e8011176e2c0c4238b0504be0a1419a85b7059e0be414c803d12ea24e449b893b16262b2c0bc805705e6232c1dc8def077e0b9c43a88eb1a4a0a8c08688a106ca2ff466a8bf717d202d40be809b162e05cc5b180d3177a2d9c5e386df18e62f645f08203027a05b409b8b0d0fa21c343a7409b838a152404d833b0b4905f6000867115f62bfc5808afd145902d65818b0517c632145e88bc917722efc5dd8bc7016a1b7c0d74173809201140d840bb80da094c5948015164e007c6f682ff0232001458d8b2b0cba05cc03780d702aa2c8c12f82870b6e0c94583815f017505ce5948b1b165619740368253002a2c9c00f8ded05fe003c50e8703023200140b98b07030600d419281cb0b6a16dc2dc8e15046609f414381e510fa098c12f8e6d16462c6438982091c362ae44ba8dcd0b3105ce5948b1b165619740368253002a2c9c00f8ded05fe003c50e8119000a057c05d8b2310e621ac45e8b191ce606fc4cf85b50b6e16e409f8de504fa386c58680671df225d205dc67316522cac2a18b1b0cba094c17f87031086002412f82850bfa0cd42db8d8103160c941b685a11ae62c3458b81d11632030c4c68323012a1e1436b406d96520054593801f1bda003c50e87030232001458d8afb15fe2c0457e87c50f822c7c2c588f716562c3432e854303e205fc03686bd073e0e2c1ce8155176a239c4f988eb1036207c591887d11723734024867b04be1b840608125053e17f42db82970be6062c19280830b52054c0ab89d5162e2c1c2b8855f0e2211cc2ec817301a202ea0b9cb1b02fe07c432e81b31bca08dc58c81d10fd228344a98dce824b0bfc42180010ce22bec4228aff00122c0457e827f111e0a140178beb04aa02e45f48bf717fa301c66a8365080210140cd8bf280db2c6c593801f001e23dc586817f0b162cac0f88b290a86197400a8ded05fe28743818119000a04940aa8b2304be01b4037806302e609fc43e815f12f223a458388cb064a072c2da86090b5e16ec11c812b0bd617c460d8b330c2e10cc6fd84e3127605a426e417396522cac2a18b2711ee2c3458180030bfa16dc17c85eb0b52306c6fd849b0abe15ac20b406d96522c6c00f8b270b162cac32e800f11ee2c3400a8119000a01b45838325039616d46f2406d964e005400f812502aa2c8c2c58ded001e2874002815f00d90556381886b161101b658d8b2711ee2c3459581f11652150c32e82ff0232097c0aa85fd0b6e0be42d4855f00d9055612f82ff023209fc01a815482bf003c43e8ed082ab097c58d8b2711ee2c3459581f11652150c32e82ff02322c0c0018afb15fe0a1413f888f04ae0954033806101fa0aa407b8dfb025216a430485bb183504a6581800315f62bfc75540f796362c340bf8b2b03e2150c32e8b030bd615142fb8b1702a61c4407b412596362c9c00f800f11ee2c340bf858b165607c4594865d002a37b450e8119000a035c0928b2310e621ac45e8b191ce606fc0d985b5133d049606b8b2b03e22ca42a1865d05fe0464593816704be18142e083f30be216a4296806d8ad6308200fc015023200145938b250d7a0c2c00f8a1300da040409683f107e60fbc09482531af6019c0308035011e00dc5838901024a37f43fe893912760444035833f1cd904a65938b1f107204a2096cb1b164a035c35e848d07a6389459188711322024a092c06d002a2c9c00f8a13164a0c2c58d80d70d7a04643d98901024a25c40fd83f100e638942944129964e01b4080801f164a0c2c58d80d70d7a005408c8005163e209447b891b024a01243438b0d122e2404766817f127224dc49d8b07162600d402b80e505e201ac1ee827f16460f4c4388991069101b6592830b1636035c59386bd002a04640028b290cb619a40398b170b820fc41f7806d0d461a7c41c883d0ffa2c7c59082531af6223c1428067006600d412f82b9057e2c1c23482d10f5a04840df8d410b4215842a3805282432c8c3fa87c31632267435d885b0dae2334053c6ad008101b6593801f164a1af458d8b2900e60fc401e83f30b820fb418580150232001432d8b170cd2284c06b87f50f8634744ba8941127224dc49d8b131642015c02e8b1900d61e8c7368b23121e1b244ce885b129e233439680410dfa1ab43e987750dae073c4c4406b9bde2cf202ecb1b037e378a020cb2316022bf458c86c10d761b843ed876f09c9007e592830b1636035c59386bd002a04640028b2b0cc63b7c1f683e507de007c0808a1700821a7c41c87fd00d62c7c59082531af60a1401a808f04be2c1c59189011ade0cdc6e74041964e04041f7860516362cac331830b002a0464002804104a635ec3a68035011e00dc58389011b9e03fc0ca404187de18141f68b1b1656198c18580d7002a2c9c47b8b0d02fe07c46f2823703661ee458c80411a3a) (ReplayFast.packedGroup 6 0x2cb458d8765161a07c40a0887f0202007c325800d0e162c4c3478133042200144aa896300da0bfc6be83bd053e18d431082390f72204a036c68f001a1f143e18e3680472cac3b38b0716520dbc2a183250c12021200fcb27002a1d9c583803516361d9458681f100fa259c00f8a250281007e58d864b164e00543858b1304221d9c583869d001a0014038808d02b900560028b2716362c0c5828aff16022bec57e8011176e31245e28bcf17aa211c421884500121f0c3e08015003e2c742578e6b1c0220f44438809020221bc43e8b0716522c8c592818300e2072c33486bd01ae37bc4af88f507da17041f883f30ade15c42af856b129608cc6d185a1064a2c640cd87e903b22c5c2a5854716561e8c3ea8a1300460c1c036809b1b3225d45068b0d04b2246c4e689cf008a322415d8be705460a845f88c0f15d22fea04dcb2b14262c6458d8b0300062bec57f8b0115fa24e449b893b12a62c4c08289f100ae083c77a89cd139e0b9435b86e105460a8405e840c80db0054593801f1cd62c744438e01160e2c6c43e8b2502022ca4334800501ae257c2e083251656284c0e5818307da08cc6d18b170faa21bc59184af1bde23d42b78b190f46252c3f4857100e220f45808afd16423b3c6f58ecd126e27bc08286870d0625d45068b0d1dea24cc4ee81ef0d961bca011c015164e007c7358b1d110e38045838b1b10fa2c940808b290cd2001406b895f0b820c945958a130396060c1f682331b462c5c3ea85a10a9621bc59184af1bde23d42b78b1912961fa441e8b0115fa2c7c710826f104a246c452868712ea27c44fb8933017e1adc37f401f802a00145938119003e1c0c50e800f1bda0bfc036810110fe224404d8b07006a35f416782f902fe008c02c8917007a1af41cd885880b337b412f82ff001e287409e402382fe094c593806d0202005400f8ded05fe046443f8891000a026c58380351afa0d6414a83ef05f20b3c19a85fd1636060c12f800f143a1c0c42180010ce22bec57f800916022bf45958397027621640aa897911d2232446588b91222245c6e6881500b20b0402f803f00860a8c0868b3d17fa2fdc5f480b917d6068458c87ab1326056c325865d03fe05e44e386e10aa22134373832d0646262c189811302563444219802309ba06541a5411396322c6c57f81c90382044c04b893f0b1a0d2c217858882b72c6c002809b160e2c9c0368101002a007c6f682ff023221fc44880351afa0a540bf8b2b001e28741f7813b10b21c0c4bc82f911d2232c488891700b200fc57e80010ce22c0457f8afb0086232445c82cf04a637341cb8815058204345fe8bf717d202e45f581a11632017c59e82a300d201244238843125e06240ad8155053e097c0c781988343060c0dd837483332cac1ac83350bfa0a7c58d8aff16022bec57e8011176e31245818001160a1eac4c98153138e07942a8884d0bea22ac19686130d560c4c5f08bd918e62f1c60880a106960a2c149842f035205a426e81958b2216220c7cb2b160e00d458d818316022bf40e58b61136226e42a28233046a34441ba8715162e07dc30e8b1316321dd43a887e50d5a001a09dc0d7027505fe0368b27003e003c00a8a1d0b162cac368806d000a2c9c0808015003e37b417f811910fe224404d8b07006a35f414a8b1b001e23dc5868649162e1ec42c58b2b03e22c7c1ac82f90bfa097c50e870316062bec57f8b0115fa2c140bf806301ae0344069885902aa25e4474889f112623244658911167a0ba448b846f12460d9466a8b6707020c442f683510a8615444ca89c682ff01b40028b270202005400f8ded05fe046443f889101362c1c01a8d7d052a2c6c00788f7161a192458b87b10b162cac0f88b1f06b20fbc17c85fd053e060c12f8a1d0e062c0457e813b10b205544bc88e9113e224c46488cb0dc2244448b892302a6192c32e8179163206ec0958e15034a068c1a5417993261f6c50689c713aa15442f6415396562c6c0c181b3046617ac58c81cb0aa23a4a09dc66302cd026e00a8b27003e37b4036887f1122097c08082ff001e28743818119000a19cc3d989011a0a381449b893b1626015c17982f9050a09fc1298033006a00dc2c58d370d9a373c088879501ba272a036c015164e007c6f682ff001e28743818119000a01b4129809b0d7a0e6c0aa88e711d63834591887d1196097c14282f912221164593801f001e1c0c00a809b0d7a01b41cb8b2b1a4a37b450e839b1c1a055459188eb11960bfc129811904be0014473887d050a0be448889750942246c1678d99161a011415e810d17fa2fdc5f482a306ca335458d817f06b20a5c2db829f13e60e241cc8b2915fe2c0457d8afd00222edc6248b03160a05e40688c1116ce2f1c3558c7317b22f840f1815302ae077409b813b162606540ea8199031e2c620ccc7e30e361d7a0cac67316522c6c24f818b04722c6458a8b170396064638d85e882f32c8c5958b29164e05e40ea8359059e16dc591825f16520bfc08c84a11236247405d8b0d163201140c7c56f0b4a1df41a841798b6e2cac5948119164e062c6b98b17163202ec59a897481770b3c12982ff0232128448d891d161a05fc02282bd021a2ff45fb8be9017205f405acb63051a2c4c02d8902813701b41298b29164e007c0078015143a1c0c08c80051636))) ((.seq (ReplayFast.packedGroup 6 0x150c1b7830d0cce061c3fa8add0d7a151458b87ad00ae04ec1eb8b2302420e9443581bf0d9a168404a86090b7a0ca42fa8531062d015e5958b2906de001422785c100ae0e8200dc045160e057c33980151bda003c0028b1b1652113c0118b2b00e2150c1b7830d0cce061c00d8155164635f42db82970a3a062c2d08d730a0a2c5c0e88b1909c213045898b81116e1c6c74c8965161a1ce434381f10e221fb45ef401b960e19cc0228703000a2c6c594844f00462cac03880150a860dbc1868667030e2a2c35e80d70a8a2c5c3d6801b0b6e0fbc1d085a1027606d4090401b960e2c6c00281871652199c2278023165601c435e80d70a8a2c5c3d680451516057c33980151bda003c381836f061a35f400d8b230242182443583ff074101160028b1b1652113c0118b2b00e200542a1836f061a199c59280730d7a035c30285c107de196c15783a1064a0db42d08b1703a20114017802b00ad01c6401896f0921015e0018aff15f62c0c07e8b070a4e18145958543000a113c1868b1b0cce061c42185051b0617d421781f101fe11b429680fb07f2102a022cb070ce62c6c06b836f00361a8c5bc812080372c1c3398b2b06de00142278b1b0cce12446c181f101fe2c3400d8b96802b2ca4595854306de0014227830d1636199c0c38b2d002a007c78580830b86123a00fcb1b000a061c59280d70cc900565968b291656150c1b78005089e0c3458d8667030e398400a8f0b1c16020a00acb2d000a398458d8b29089e008c595836f061a199c5928a270d7a200c5e5400596362c0c57d8aff16022bf45828b27000a0054350800d00fa1a3c34b87670eca1c2c5838b0d1626007c766805700e214dc0808a17023200d417f8081104a094c0228d7b01ca0a341678b2510b2349406880d310fe228444e839b09fe23a415f848511920a841b28cd516cd02065938015001a1a3c00f8ecd00e214dc17f8767160e00d408c8a1702021c2c58980570eca2c3434b807d0d42001458d8b2b03e20204331865d164a021c43f889112c625e44748d7d17be232c17c8295052e094c022849d16662d8c0ab823102ca04aa040cb1b164e00543b28b0d165607c429c800d0d1e007c76680710a6e0bfc3b38b07006a046450b81010d2e01f400280811afa35ec5918869163e2f7c4388b25025a03c449180d707da18143dc815281032cac5938015001a1a3c00f8ecd00e214dc17f8767160e00d408c8a170e162c4c3b28b0d000a2c6c2fe83ef052a021409686490a6a150c2a8887f162e2c643d88e9280e32c9c00a870b16260034347801f1d9a015c3b28b0d0ece2c1c34b807d0d3a2c6c581800315f62bfc59480711002072c0408b1d1cd61c1443e886f12ce256c4b18b2516462f7c35e80d70cd237bc1808e2501f223d41f6802d005215bc2b8894b1bca08cc58c87e9041e080c59581ef141a03144e689d105420c441c1408196362c9c00a8767160e2ca40e5801f10021c2c589800d0d1e3b3402b8765161a1a5c03e86a1000a2c0c0018afb15fe00d417f8023142620941298045013604cc12f8b6301c60a1c06a80d701a2034c117822b059e0be414a8299052e0d640aa853516c2344458c80e101be02b40408135026e214c487897911d20bcc46584cb02520d2a09bcb0300062bec57f893710ce244409b8272826b2c340228b0300062bec57f8259007a055c1c4842c82672c9c00a870b16260034347801f1d9a015c3b38b0700fa001458d8b2310e6055458c80d7026a14d2071cb0700ae2ca417f882501360114129803503962c0c0018afb15fe1f143e0825f050e16dc16782950b461e345b08d110ad613cc1518485057a13fc48d8822813700d4592807301ae26f2011cb2916561974011401f964e00543858b130ece2c1c34b868f00fa0034350800516362cb4099809b006a007c41280710202287c089887f027a195c0718b231d161c7458c8b2103761e5a071c0150d422cb40388b1b164e001404d8767160e00d40068697003e2094080811310fe287c09e865711d21c9442c839b113a1c043258765161a011412983050e162c4c3478133042201f45808afd06ba09f46c38635066a0b3c17c829506b2247c56586490a6a013c33f8b1716323adc3e4876f0f62260c0718788827b2cb40388b1b164e001404d80150ece2c1c01a800d0d2e007c4128101022621fc3858b130d1e04cc03e813d1d162c6429a81bb0df609240318d52827b2cb40388b1b164e001404d80150ece2c1c01a800d0d2e007c4128101022621fc50f8253060a1c2c589868f026608443b28b0d0d420d7413e8635052a192458b87b11306203c3108def1d01044e1828b250d7a035c1b386570df101c659380150ece2c1c04d8035001a1c2c589868f02662c6c1088765161a01f40028b2900e2072c32880130b6a16bc2d982391aa62d84031814502d9026e59380150ece2c1c58e8e6b0a6e21f4038401f96362cb4595864b164e00543b28b0d03e21c2c58982110ece2c1c03e8005006a008c0a0887f003e3a2c58c853503761c5a00fcb271636001400a8b2d1656192c01181010ece2c1c01a8765161a07c4006870b16261a3c09982110d2e01f4581800315f62bfc1ae801f17be12746bd829f0bfa18d414c8297046e0f7c10b88331c06034406980df0189007e1ae801500fa2c9c3b38b07006a) (ReplayFast.packedGroup 6 0x2c5c0e88b19095219dc58689430e1a01ec45b85071b9e1a1c76d895d1c6d00560058b2906de0014227830d1636199c0c38b2500e61af406b83ed0b820fc41f1803d0cb62c5c00a81cb006a0c941bc85a1129608cc4c4853b0faa011450989f1139a273c01180411b2e04ac29581a516321e8c053877480832c5c58d8005030e00245808b050ce62a0c3d68041152e06940cf81310ee21c443c4402380162c6c59480730b820dbc0028667089e005419283f1164a1af401e830d0cb62c5c06b83ed030e072c11987d5131200d41bc85a10a76011450989f112960f8c5808afd1ae6008c2b88b191b2e04ac3d1852b0eea1ab449986b717e9011659685650c9e2c8c4378044802b00141868b2906de2c6c2278b250d7a196c58b807307e617041f680d70016199c0c38b0300062bec57f8b070ce61eb400a807d00c200cc017802b01022c8c6f88087179601040df85a1133e252c2d1897b0a8e14ec70d820d0ada102c4ec846907662344172404196461fd43e18b190242267435d86fd10b623340204087802a02045918df100fa00ac0178033000a0c34594836f1636113c59286bd0cb62c5c58387ad0ece19cc03985c10cce138426084b709622c4c04285a10b5206d458c81210d1a3a62042cb0300062bec57f8c12810301f4015802f00c20054002830d16520dbc58d844f164a1af432d8b17160e1eb403983f1001600f41fb83ef07e617043338def1ae62c64040825f010a2f2c59e82ed15b22af4234828504aa04a46d94085960e1d9c002830d09c213045898e9917021a44343890516222f7a040c07d005e000c57f8afb160600ac154809d0066019c005801514262c1c3b38005061a2ca41b78b1b089e2c9435e865b162e01cc1f8803d0cce211459087fd126e3b344be8687120a2f7c129808108aa249458640819bd62c4c58d8b2501ae1af4002800315f62bfc3e28bcb05860ae425982a515a602dc4958095012d01f600a8005061a2ca41b78b1b089e2c9435e865b162e2c1c3d6807307e2002c01e83ef0b82035c33381871606000c57d8aff00462c8c6f8807d04fe09f46bd888f00d6098412b8255163e388444b8bcb1072229447b8041161a06fc23f8c090b4101ae1f787c50f8209fc6bd82df163e0f7441c80491039008e509876707e22c9435e803d07e62c6c06b8005061a061c6f78b7900463b344408905157a24444be402380b61a1c1ee817317bd00565838015000a0c34594836f1636113c59286bd0cb62c5c03983f1001600f41f385c107da035c3338187165a39845e5805700460184019802f005601ac59180811bd60ec404281bf12f502166f5800315fe2bec581811b000a2cb47308b070f5a1d9c339863d089e2c6c333884516321aec5c0871b116e25ac4b48739161a124c22a847f091609bc230840b1a0e1dfc35a856304c210a44f886291562045a040cb070ce62c6c0028667030e2c4c108805d1d9205ac0b68b190a0e05244598b0c80d72cb4594807307e61704592836f137635cc0358211042a2c64589871b13b5008e5948b1b000a199c227836f00e617045968057160e0fc40058b250d7a00f40118b23008a01f641e886f1da101160028b250d7a2c6c1b78667089e0c345968e61179601cc1f780d7030e2c0c0018afb15fe1f143e0827f04fa044c12b8255163e20e440e88f700921a1c58683dd08fe0084136840b04c2011202bc53b0aba16a2022cb2d164a035c00187c31bd609ac58985630422052a011c005165a39841868b2906de2c6c2278b250d7a196c58b8b070f5a1d9c03985c101ae199c4dd8d7304222c645898deb170224144404015800a0c34594836f1636113c59286bd0cb62c5c3d6876700e60fbc1f880d70016199c568807104e22f2c7308b2d002a019c00d8b1f1c42225c4528041000a2c9435e8b1b16520dbc333844f061a1d9c0388bcb1cc22cb40058a1309c201cc2e083a115ea0fc41f7865b162e1eb456880d704e20054033801b1c422784507868915b609bc44b8b1915c22a445718def1116340435b88de80370c3456b8f06802b00147308b2d16362c9406b830d1af62c7c71088970d122294440804080172ca41b78005089e0c3458d8667030e210c5958543002a006c03c838f01ae008c3818f0b09f2151430385230b86149c58b8bb307420c941b685a107ae07dc58381d1036a19cc06180ff0242002c19d80950651008e58d8015003601e406b8b2b071e2ca41b78005089e0c343338187108621141e5865b04e217042938b1716320c9420484f90f462c1c58688f90ce61d8c38689151b9d006e00a8b291656150c1b78005089e0c3458d8667004601c40228a1d001e37b400d81cb006a0c942da86090b6e015c0aa8b2304be35f4143887d04a639f447b8ac51161015e0078005061a2c6c06b8ac91b123794615401b802a01146f68703000a2c6c594844f00462cac038854306de0c3433381871606210c0018afb15fe2c1c339815f0036019c037802f005603f402b81551646097c03e85b70a3a0e840c585a11ae614142af856b162e074458c84c10962102c58982550322109a03ecb071bda003c50e8b2b06de0a1412a825311ee03dc1cf838b073a27cc47588b90249015e00d802b00062bfc57d8b03005e0c64019806f160e19cc00a80451bda1c0c0028b1b1652113c0118b2b00e2))))))) ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x11420c8d97029e128a03ecb251636001433381870b82170c5b884f907260e340ce4019960e19cc0118b25002a002c594836f000a113c1868b1b0cce061c421884503162c5c3d6807d164602041c68b710a4e13e427d80190942124c586876312861c3403d87d10e9e373c34c8687122a20140a88e511cda2c4c58c894701161d4c0df88cd133e2762040c07d1646008c58d8b2501ae2ca41b78005089e0c3433387f50f8602045b883cd072623543378087163206fc4cf809301131b2442d408796461fd43e1899d1755020658f807d16462c6c0028b290cce113c1b7818b160e008c59280d7002a002c186818715fe2c0457d8afd00222edc58188471086000c4228009160a0fb429384f909f6119400c8b5b0d12017440d84c3096e2c644528271037e06cc2d185a11296267c2b08547041a08244ec819b0832128c4698c0f03de2c3c6068bc9180a2f445fe8c8517ee2fa45f1407d80462c6c59280d716520dbc002830d0cce01f45cc8b7080fb2ca41b78b1b000a113c3338d731632062c58b8b070ce6008c00a800b061a061c1f7852709f213ec23284a1008a00bc015805d0912124c0948b0d0b5222dc04284b91625017634484c309822c4c3848e990d221a1c5ef404589422c6c59280d7000a0c340c387c50f8601141298493050e2c3412f876300f62c8434c868713fe20b2022cb25061a2c7c34488810986130441a8b1317be1c240444023802a2ca41b78005089e0c3458d8667165a006c2e085270316061400c401b965a2c6c59280d7000a199c42388450f8a1f0c5b883cd156a0e341db8bb116422c7c726894d0fee1a144174019960e2c5c3d68673002a2ca4002844f061a2c6c33381871086211427d848717222f5c25f891500da1b5200ac00b16520014227830d1636199c00a858b003201740e5803500362c8c439886b02aa2c641ff8ac91b1216dc1bc401b80ba00d458d8b290396005400c8ded0016162c1298a23001e1c0c1b78005089e0c343338b0115fa097c143829f0b6e0b3c1f78295031635cc19285a100462c5c58c854b1a4a1e8c0228d970a561e2c00d839b13e60a3c35687d30f01006e2c58a230e06001458d8b0115fa00f4040806901a2006c33b8b0d0eca1f443a3874f13d61a1c374807d108102063818b1b000a061c5808afd046608d43ea87e913d63074431871f017e1adc37f8b0d0d1e3532022c7a3001e1c0c69281550b16094c002830d006a37b412f828706b2288c5808afd0ce62a0c5508045154e0c744f988eb051e232c35686b1069d01163b3858b04a600141868ded04be0a1c1678a230e062c6c0c38b0115fa00f42f08173161a011403d87d10cf23b74068868713d61b8403ec8630d6e1f9c37f405d8032002c00a858b1446003c3818b2906de00142278b1b0cce2c0457e8b0702be0174591887310d622f40aa8041163239441ff88f315de168c4508c1d027e24cc3f08e1b1411017600a8b0702be00646f6800b0b16094c511800f0e062ca41b78005089e0c3458d866704be0a142db82cf05f20fbc0c58b170046349402e806700c205f403e84ff003627cc4758e0d073202e446582e917d2043415b407d80ba00ac0178b2906de2c6c002844f0cce0c3400a8b0702be002c2c58253003237b412f82850b6e35cc58c818b162e19cc422867708fa12245868129128622dc2d4850716261344042405d802a003c381801900162c6c0028b290cce0c341b78b0702be162c129844f1bda097c14283ef004634942db8d731632062c58b82f90ece288c5818afb15fe2c0457e8b0500ba0e641cd838913e623ac70688cb122201f403180d105d20b8c23784c106ca2c4c66a8e9916ce1a1c356877280fb1d9c1298005061a2c6c0c380bb02e6011202ecb1b000a2ca4333830d06de0054583815f0016162c129844f003237b412f828507de008c2db8d731632062c58b8299059e1d9c33981871606000c57d8aff007a05cc02280d101a6006c33b847d09122c344a1807b116e141c33e8b13183e0afc10182290542168c3c6856b0819006e01e858b04a6288c007830d16022bf43e287c1003613fc15c89f30f1e208c33d8932808b1d9c05a402381ae059a00cc00b002a162c1298a23001e1c0c594836f000a113c1868b1b0cce061c58180030ce22bec57f8b2d1cc2008c0e58035002616d430486410b5e16dc2e181610e9a0a1c2828a9f15122b24046887d0c9a2a4c012847d0912365c3ae8e7d0c9e10dc5638ac50c42084410580d91632046c15586c7003214ec0b186a680472cb400580150b16094c594836f000a113c1868b1b0cce061c583815f00462c8c435864f0082004c5a985b50b6e25ec13e8b19006604ba020cb1b039e06fc0978b1880470054583815f000a2cb4730800b0b16094c511800f0e062ca41b7844f061a2c6c33381871606000c57d8aff004609f4142886d00ce0184037802f04ca097c08d8deb1626084402e8d7300820e6c02286c280bb2c4c5838b1b000a199c0c38b030b6a16cc02e816b008b141c08a404196362cb46f58b13042200540af87670016162c1298a23001e1c0c594836f000a113c1868667030e062c0418b17010a11f409c8c23161a246c33e807a80472c1c3b38673000a398400a800f00162ca41b7844f061a2c6c33381870f8a1f0c2db82990a3a062c0098d730a0a) (ReplayFast.packedGroup 6 0x4c5948667030e2c0c00183ed0a4e252c11984f909f611943f481d90faa1284208841300ba124c58681fd0e1a1d8c05987470032087a00acb1b1652008c0e58b2501ae004c0058b1d000a2cb400a836303722e52011c005164a0c3c58d80d70026002c5948667160e380401180578b82011603e88491655008e5838015001638040028b25061e2c6c06b8013095e2c745948667030e1f040c58b1700462c8c43789191bae39b472b82750d322c6458f8b2104e206fc1c68b2b133e2dc4049852716fe13e4586825900f5008e58d80051652199c009818b162e2c1c00a8b25061e035c6b98b190046149c020c50116e1008e0058b071c02004c2578b1d163600145948667030e13e427d88f91656128402e8493161a1d8c45b807b1626006634c868702a100560058e01000a2c941878013163a2c6c5948667030e2cb400d85271721004e0058b1d16360014594866708ae38fc231845105b610fc3828279109e0ddc58386910ff22c945918b2101ae0ea44d9863d0b820fdc0098077002a12c402b8b190ade06fc2d3808504d2028c1a540159652001416d84630016115c3828451160e1a4458e87f904f22c9471f884f16460ddc58d866701ae2c844d9863d002601dc29383f30b8212bc4548b1f00fe142c21f8447030e2c0c0018afb15fe23ec27e8b2b04b211f42498b0d00f62c5c0e2853d08160144134818c80272c8458d80050cce211c4228b2d05c212ec4bf8211041608545898e871631002e58d80051652199c0c3830d089e0dbc00a8019001600d40098b2d00f2035c01185b70b82170c27c84fb00820c24129838d050e0b741eb402380262cb4005803516362ca40e58019002a0dbc002844f0cce210c42285a30b420114489827900462c8c439886b07fe2c62022cb1b00f200d454e8aa900462c8c45e808680472c6c03c80d7000a0c3401185270a3a09f413f8321068e0f5a011cb1b00f2035c002818709f2010418483a91afa0e341f783d680272c6c594800b0396006400a8005089e0c343338187186234cc009400b80320054594836f000a113c1868b1b0cce061c583802300f2035c00585b70b7217042e184f909f60c24129838d07ae010416e82d7050e0a140338ab9057d010658d8005030e2c844ff858e80172c1c011801916520dbc002844f1636199c3fa87c300162c8c43588bd0082267c430400b963600145948667089e0dbc0c58b17002a2c1c011807901ae19cc18681871ae62c64022838d00160ea41eb8b7f0a4e2c3427d88b714e9002e00a8b1b160e008c03c8045071a094c3d680d70ce600640058b2906de0014227830d0cce061c3e18b210956163c08f88c30ff627fc4a28dd90a46147c29385150a3a016c34383d707460224041827d157e2a1c04040898cee088a041c02b00062bfc57d8b03005e0aa40338b13071a094c5838843108a1f1415c82c315720a9423a891502de141c40640818e060014186828704fa0ce443e81230655011658387ad16360054011807901ae19cc00c800b16520dbc002844f061a199c0c387c1163e0c2441b8819113a13e441284e90a42149c289851d0a4a0124343866f07520f5c1c38057008a35f45438ac30071015e26184c11d350116015800315fe2bec581802f055201841d4825f09d22c345838843108a1f140c682ed15760a9c23a891502b21c44394403984be001418682871afa0c6c54d8d2a804719cc00c801500162ca41b78005089e0c3458d8667030e2c0c0018afb108a2bfc00487c5165a30c427d863f0b86147c28e818b0026020c02b8b1703a206fc02085470b262c8c4d380810112094c011887d10da09f41428067005e0994042847d008a175401c85d305860e6406283c11cfd011659686290c4e0f0c1088b8d1625008e00c8673165a2ca4002844f061a005458d8667030e30c427d85c3002601040408b210ff60dbc04181d1037e164c4228009134e008c58c81cf03162c5c31f870300161d7436388c70d5a12f402286851625022659087fb163e2094343867b008902065918b29000a113c00c830d002a2c6c3338187186213ec2e1801306de020c2c981cf03a2149428e825f077a0d2c6d9893f1a560a12022cb19165a211c4228b0115fa1f143e18b211bb220b4463867f129a18843b787dd0e361e7a011cb231632001458d8187165a30c427d85250a4e035c32983ab042208541eb8b13063a1c6c1a6893f0f31006600a800b16520dbc002844f061a2c6c33381871606000c59280d7004601f40c58019162e072c01a83250b4616842a3853b008a2c8c4cf808711aa23441e68b2107da0fbc2938081129608cc27d846504a62dfc0ec87d5085e104414381fd05be03241ee408796461fd43e180891ce5020658f8b1b03962c9406b80050cce061c581800307da0f8c293894b046613e427d818508ca2d6c21784070832161c25181a5029e04c2022cb29000a113c1b7830d0016005403e8b1b0cce00640e585a10a76151c2d18325006a062c58b8023164a035c0c38b03000626fc6b9856b16320204129838d16e20fb41f183ef0a4e252c14384f909f6119412f804508362c8409589ff02d2136a040cb1b03962c9406b836f000a113c186866701022dc44d983930cdd020658f803516362c9406b8005061a061c581800307da0f8c1f78527046613e427d846516b6))) ((.seq (ReplayFast.packedGroup 6 0xc45968005164a035c1878db107ce0fb42288b070f6619cc22b866b030e309439885070046139c0148b19165e2c4c6a982111d9205c40cb8149143500a61d580d70afe082c67b40238a4e0fc41f6800b000a114458387b30ce6115c21d8b1b00622cb418780d70cd6061c18184fd14fa2c8438c8b130fee2e0458f8b1904a625ec0db88e48043006c595852707da002c0028451160e1ecc3398457163600c4596830f01ae19ac0c388471086128418184fd14fa2c8438c8b13001a1fdc5c0873112622c643a2897b036e1b5200dc52707e20fb4005800508a22c1c3d9845708762c6c0188b2d061e035c335841d071e06043b18b0c8033004c0028b25061e2c6c06b866b00161af408083cb163a18141f183ef0036006450b8021006a35ec58f883911ee2c340118649162e1ec40148881164621c44c88d6f138e021c4b28983130e22b2014c00b02022c7458f883911ee2c3458d8649162e1ec401a80051bd63b3458986870a6a2f7c4128455163225945958eb903e2103a011c00b02022c740028b25061e2c6c06b866b0d7a0f2c1f7801b004200d46bd8b1f107223dc586827d04aa095c13f8019142e0fcc1f8860500262c0c0018afb15fe1ecc3b389011ade2c8c436802d11020994254803d1bd62f2c5958b1303e212cc1ed85ea8043002c00c8a1700360014592830f1636035c33586bd07960fbc1f983f10c0a0fb40808b1d00262c1c33987b30ece24046e78d6f164600b4254803d0045006600d8005164a0c3c58d80d70cd61af41e5852707de0fb40058101163a061c3e287c1165a398428284a9003200d46bd827f163e20e447b881d161a012423f83dd004200a459188711d162c64015c1bb12f500a658e8b2501ae1af41e583ef04fa095412b827f165a2c0c0018afb15fe37bc44082651bd6102c58985751d7500660028b2d1cc22c941878b1b01ae19ac35e83cb07da004c0058187160e00543d98767120230e411a82371656065c50f8b170f5e369c438801880370014592830f1636035c33586bd07960fcc1f8860507da002c0808b1d0026115c22884f509de2c1c33987b30ece373c00d8a171ade2c8c6f78023007a00a459e891100c202444be402380161ecc58d8005030e2cac07f85eb0366154475c8b18803700142288b070ece002c3d984ef08ae2c941878b1b01ae19ac35e83cb07da004c0c38b2d015200545958235046e287c0cb8b170f5e369c42780199646160437b4013800a2c941878b1b01ae002c009801f0032170447180310035007e58d8005164a19ac0058b1d095e02ac21d810110222c7c018838d07a22cb200cc013000a2c941878b1b0cd6002c00c801f0062006c59685270309007e01a8b1b0396004c0028b25061e035c335800b030e2c0c0018afb15fe2aac56780730d7a0fb41f883e307de252c1198eb7025609f46bd827f04ae2c7c012883911ee2c346f2814f029a2cac5e583dd007a01ac0b4805b019a012a00cc013000a2c941878b1b0cd6002c0c38b0300062bec57f8b07003200c400d8b2d07de149c00f8cfb09be05ec5eb84fb08ca2e445958b2109422c4c58687191c9a12d438486990fee0edc03d8b1f162e35ec4858489038a00bc015878d081500660058b070f6619cc0098005164a0c3c58d8adf159e01cc35e8767151a240469883ed0c0a0fd41f883f307de373c00c8a17004600f40168b2310e2264473689cb0222152c4c1893901b625f435186cc805b00a45908def1222097c4be82851072094c58f40298ffa3562011c767163600143358b2b00e203fc6c1401996360014592866b0016061c5968e61002a26ec4a58b23037e049a00acb07001624043b387b3163608441a040138016001422b844f0875002e594800b002e2c941b48013163600145948667164a035c18780150b82238c022401580162c740098019172a21bc591801516362ca401181cb000a2c9418784af0cce061c42188450b4616846b98547163200b448988a91db21c1458f86910ff201dc1c68b2116e20fb41f18527129613ec23287e9098613040948b1300521f5a016cb2900262c6c01181cb000a199c2d085470012002c58e8019172a21bc591878d0336210c42285a30ad62fcc66a8c0b17fe2fe45f6818b162e35cc58c87a30a9615c41928b2b164a035c1b18015061e12bc0c38b03160a20f435e895f14263b641f683e312ba25944a582330fd207643ea8a0d13b227ac4e689cf17ca32145e88bc90082015c02e802d0052021423e84b11795017600584af163a20f476c8b250d7a2c5c58c87a300262e5443b8b1b1652072c00281870c9a3adc29587750d5a1b2c4578a951de9015e58b8b1b000a061c000867115f62bfc5808afd164237ac46788d716261b9c688820f0f022eec2958beb005a3ada020cb19163600140c380010ce22bec57f8b0115fa2c7c47b88a5161a24cc0f786b7177e3bd4082872110f60a6c5144019800a2c941878b1b01ae004c0058b290cce380402b800b1c02005458d8b290046072c0028b25061e035c0098b1d0cce061c3fa87c303160c9458b8b2b00322c8c437899f1232375c72b88610d322c7c46a83cd16fe149c58684f9125a01ea00ccb2900262c6c01181cb000a199c2d0853b0a8e168c192818b002a2c9418780d71ae60d8c2b5804116322cac58b800b1c0200141878b1b01ae) (ReplayFast.packedGroup 6 0x6442c88e9003604046f68d7d05f201644bc88cb0a3a00ac2608b130e1625f427585fd006e26542c289c313962c64572859513c61f8c5958a0d007b2bdc2fa40378016004c43f80170e06008459680051c86005401a800f144a006442c88e9003604046f68d7d05f201644bc88cb0a3a00ac2608b130e1625f41ac82cf0b6e097c45e8b1b069624fc01b80410d16012c5728045007a2caa025cb131d22270c28789fb0eb101160e587bc808324fc005887f000a027c69b8b19151a3a4201bc673150634da015c00b144a003c002887f1c86005c58d81871596141458984a90e1625f2010c013002e005401a800b001e289400c88590e0621fc474801b020200147218b1b030e2c0457e8c311d0200844bc8ded1402280c6be82f90a3a2ccc565850500b62c4c33b8f0b0e162c34595875b0e7a218a010c013002e005401a80051862008c0058a2500321c0c43f8e81001e2164474801b0202390c58d818700522c643d58021120225940158621101615d4407884d006e0a7c19a82cf05f20a541ac851d0a0a3c2c1848b2b04a60e6c0278d9700aa08e201bcd7b02ee162c595402b800a002c58d80131862289400c870310fe3a0400b8015006a008c0148b190f5600844ae896d001e2164474801b0202390c0c382150422084c5898deb1afa0be428e85050056016c3428b328057002c009800f144a006442c80051e162cac45083090736005c1298677161a21fc72180350e0623a400d8101162637ac6be8359052a0be419a825f16323a046188b1b030e2c0457e875b0eb21cf443d867f0d360192014c57f1c7100860098017002a00d40028c310046002c51280190e0621fc740800f10b223a400d81011c862c6c0c38813004218a431082110416084c589870b1bd6097c6be829f066a0be414a83590a3a141425486771e160c246e0897d161a2cac129839b127a2ccc031805100ca365c11980550fb2270457b89f08047004c005800f144a006442c870310fe23a400d8101000a390c00b8b1b030e18d431f8b6e8043002c512887f0e060014338884500122c043398aab0ece2a0c5518aa513861b344d180950d661ebc058401580261c0c007800b10fe289400c88e910b22c1c33987b30ece24043988015165a22f44648023138200844e140238016289443f8703000a00043388b0115be2a3436786cd127e025435986c50efe3b1200ac00b160e24043d980130e06003c43f8a25003223a40028c311d020054409801f0c422be44fe89c2803f002c58387b30ce61d9c48087310026003c512801910b21c0c43f88e9003604040028e43002e2c6c0c386350c7e141433b8f0b061237045868b2b1af61c344508033008e1b3200dc00b144a21fc38180050ce2115c2298451160e19cc3d987670e6227044e1801f1646215400d8d36803f002c002887f08a6289422b8451160e1ecc4e189c10ce634e43b38731001e1c0c42b801f165a00864fc8e9112fa2c644f180a501ba1b6200fc85700161ecc339887f0e0619c442280090b0227f44d1888d1a5e006e36c80990efe1a9a00cc01300162894080800f000a21fc72180170e062c6c0c38b0315f62bfc5808afd0fea1f0c3e08b050cd6035c35e8b57175e2ea400c801f164621a47458b2d1632082c00d83d715ce0ec41da8bb1074e021c42f88f31bd637644b0895712ba1ae4088868b0d0e2d343f78bdf16aa094c56a8b8718462e0c33b8f0b08fa2dcc5868b2b06ca2dac44a88a1183a33545b28b670f962d74021874b169621045a189a9006e2ce200dc00b002621fc00f8e8b163221a45968b1b01ae00140c383ed0056006a00fc01300322c6c06b80050cd6002c080887f1c86005c0b383ef0a4e006c01a8d7b1afa0c24494401b87e20fd4009800b000a2bb456e8a8b0d7a289400b887f0e062c1c33987b30ece240436689c10e622bac06e877f007a036a00cc00b000a2bb45458a25001e21fc381867108ae114458386730f661d9c3678d390d9a27044e18731012a1dfc3ca86a7163223cc42a80a48027002c0028b1b108e2114592866b01ae0c3c00c8031165a006c59180210036004c58d800b003200c45968005164a0c3c335818707de149c27d8cfb1c9a12d459083b717221c644858b888037004c00f8b1b001600640188b2d000a2c9418780d70cd6061c581800315f62bfc6d883f507de149c27c84fb08ca061467d84bf096a2c1c590806d0ce61ecc5c88bd70e32376c4368b0d0d461a643fb8b2b125a01ec58f8b1704a60e346bd8489006600bc20583130a820cb4197887907a9004e58d800b003200c45968013000a2c9418780d70cd6211c4228029164621c4745801b00430f341e58ab511aa2ec41c68b211c9a25345c78b1e80372c640058871000a114458387b30ce6115c58d8031165a0c3c06b866b030e0fb431e83eb0a4e006c010897b03662cac01681bd077606dc72d898f0daa27140f781e31332010418184fd00462c8438c838d1711010658d8b2d1632082c005800508a22c1c3d9867308ae10ec22084490cd62c0c0018afb15fe139c249847f0c420df4313826f076a103429986bf035500a60028451160e2c6c005801900622cb4592830f01ae19ac6d88527004200b4014838d0726206a016cb1b001600c45968005030e003434b87630e322f7c586849309f900a658d800b0032))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x21fc7218187002a13ec31f802916321eac786860716563c2c3c180170a06149428e85111606000c57d8aff1a8a12f431482151626171c00d8035004238ec74689ab00463b5c0958d970f3224fc35d834b04ce099406c811b01d60aaa011c013002e0014005887f1c8600540038b1b00622cb432a8c31030e13ec28e8f0d0c0e2cac78587830c7e18a42e38035004219d42e48d45042608140148b190f5614943818b0300062bec57f81c9038208941148d2b0d9a2c5c2f5893f0d760254356854d0696099c132825b081600ec28640219606000c57d8aff10da09f4557827e80370014005801310fe390c0038015163600c45968655030e12f45898c311a8a084c102821509f618fc0148b190f563c343038b2b1e161e0c2928513002e2c1c33987090e362cbc3d489ab01fe1e642f5893f0d76153c2a6834b162e099445b8711063d005658d800b000e00c4596801310fe1c0c0108a21002a006c1d58e80802b002c00980211442001443f845308a22c1c22b87af162e1ecc4e18b1b000e00c459688130ce630c432a8e43030e18cc318863f09fa12840168c250a0e005458c820b013e0eec0d64015801600142288b070f6619cc58d800700622cb432a8013002a1e545898d3701aa070c6a9401b801600142288b070f66115c009887f1636001c0188b2d004228844098c310caa006a010c00b000a114458387b30ce6004c00b84410892115c58d800700622cb4618865510fe390c0c38b0300062bec57f8b2b1e1a3c2c27e851b0c0e00642f78021078218546ce80d3046d008658d800b000e00c45968457000a004c43f845308a22c1c3d98b2b0caa3c2c7868c31030e390c27e86070ce600642f58551138a160431f801b8052188458c8211002a2c4a00ccb0703e203fc58687631b9d0056005800508a22c1c3d984570e122e02003c0050016004c43f8e43002e1c0c58d800f0202289400c885911d2006c00384f709e2198432a8b2b165a162c44e88a3112225e46f688cb04a6097c14282cf05f20ae402f8b32800f004c005800f144a006442c870310fe23a400d883f0202001472180171636061c0038b2310d23a2c38e88c1117e2cb458c8c31041600543dc87b1011e2c5c00f80211655007e002800b10fe390c58d81871e162cfc28d8504802b002c009800710d22cb443f8e8b16321c0c0078a25003223a459188c11636082c0028c31002a18842c1864f117e1c7442c801b107e04047218017030e270c4808b07006a06ec00f80218b16228444e88a304a635ec03a829f12f5007e58d800b002621fc0038e8b163221a45968703001e289400c88e916462304105800518620054310864f0b06270c4808b070376005c01a89c70c461c74590885900360404721818716563c2c2e585510a0a146c30385210a22147411a812b1b2e35ec0688174802b0014009800b000e21a45968c31002e007c01a8022800f004c005800f144a006442c870310fe23a400d883f02020014721801716362c0457e8015006a008459689791bda23246be82f9052a147402c802b12da24044b2803709822c4c01e89af039a1eac3d8850f162e03a4720808b0dd61da4003875e807b00140098021165a37b4005800f144a006442c870310fe23a400d89791c86005c00a8035020235f417c851d00b200ac4b6803709822c4c4648b0115fa00fc4ca803d1142218c4998e74807b00fc002801300422cb46f6800b001e289400c88590e0621fc474801b12f2390c00b8015006a04046be82f90a3a0164015896d006e130458984b1096e25944808295053e232441f8b1b030e2c0c0018afb15fe2cac01e8b1903760dd42bc812b1b2e13cc0d2804a807b002c009800f144a006442c8b2b073e0084596803f132a00146f6870310fe23a400d89791c86005c00a8035020235f417c851d00b200ac4b6803709822c4c25884b709d6259448083590bfa097c46588c9117a20fc58d8b031086000c3f18a0d007a01044e3893f0aa20d3c2fa85eb06262acc0f881f70b12051c08e8406807b165401e403f800a004c0108b2d1bda002c0078a2500322164381887f11d2006c4bc8e43002e005401a81011afa0be428e8059005625b401b84b106ca33542758359059e097c46588c9117a20fc5818afb15fe2c0457e8b0506960d441888c0717fa2fdc5f4804f0b16228444e88a310c6094c6c380c1007e010c5b380a1018d013e002800b002621fc7218017002a00d40078a250032216438188e9003604040108b2d1bda35f41ac88cb117a097c1a88313069624fc4bc82f90a3a0164015896d006e130458984b1096e13ac4b28901052a16dc2fe829f119220fc58d81871606000c57d8aff165601140208b1903760dd40958d9709e6068c025c14703ee08e2020cb2b073e2cb40058a2510fe1c0c0028b0115fa264c3f189c7141a15442fa8a8f13aa2424369403791960014005887f1c86005c58d818716022bf45998acb0a0a016c58986771e162c3459588630e7a1f7c3ad402b8016004c43f80170e06008459680051c86005401a800f144a006442c88e9003604046f68d7d05f2016428e8359052a097c46588bd12f22c6c0c38b0300062bec57f802b096e12c401b81cd0f561ec43d9812b1b2e2c6458b81071a32039c1e740378016004c43f80170e06008459680051c86005401a800f144a) (ReplayFast.packedGroup 6 0x6c310855710be24fc39a845f0ec6309472d8111035a2e3412883b1046a23b406a88a111b21b3200dcb1b0016001c0188b2d002621fc0048e8b163200142288b070f66115c22980151442270c2c183bb0ce6082c5918c310caa390c38181870c6618c431f823509fa035425086bf005a396c0d64015801600142288b070f6619cc00980170882115c58d800700622cb443f80091d162c641058c310caa390c0c38b2b1e1a3c2c00c801189fa181c01d85ee801300140098b1b0016001c0188b2d1862195443f8e43002e061c00a84fb0c7e144c28e80110052002458c8a210f56006c01a8e3d0042228c42c838d015e0c245cd8049161a008c4078983162e079c30140238026001c58d800b006200145968c310022002401088a310fe390c32a8187002a13ec28e8017003600d471e8a2110b20e345cd8b0d163e02bc33d8bb5070e0e3c38188f30c7e00a458c87ab0a4a14445808afd1a8a18a41028213005638ec5668a871586192401c8b1716420fec33f4021800a002c009887f1c86001c58d8031165a19546188187002a13ec28e8017003600d471e863f002200a458c87ab0012288428885270a3e148c3818b0115fa008442c88e91142227444d8b1f04a635ec3a682870bc2097c5868b210cfe1f2c0118d45097a18a410a8b1313a61c1c342873d0ec21f1c43d8791039234aa011c80f067a2614196401b80162c6c002800700622cb432a8013186221fc7218187002a13ec31f801100522c643d580091442147428d8017108619c45838673121a21b40118575101e260c58b802f0036228c0198b1f1baa2e6c41b8697161a117c42c81e70f52035c7648b128067004c0038b1b001600c40028b2d186200440048b07121a005c43f8e43002a19540c384fb0a3a21b40118575005e006c4518a210c7e00a458c8143071a2c843fd8858805f0c2423e848904a6014a011c0050016004c43f8e43000e2c6c0188b2d0caa30c40c3801509f6147400b8b07121a21b40088009144218fc0148b190a422c0c0018afb15fe351425e8629040a084c589871b0046228c1bd802b00c200bc59e80c50ff60e4442c402b8026001c58d800b006200145968c3100220024451887f1c8619540c3801509f6147400b886d14422c0c0018afb15fe38f413e885904ae0e4406240238016004c583890d0ce62c6c002800700622cb432a8c3110fe390c0c3801509f618fc008802916321eac0048a210a3a149c00b87030ce2008400d867706122c346bd8143128600cc59086cd0ff60254353885880372c6c002800b002621fc721800700622cb432a8c31030e005427d8527002200840048a21002e140c00d889d10b1008606b83d68037197c58f4011965a211c42287c50f860f0c1de8b21171a253441840098026001c7868005001621fc7218b1b00622cb432a8c31030e005427d860716563c2c3c180170a06149428e85110a4e170c31f851b1606000c57d8aff00522c643d580091a8a12f4314801b04262c4c2e38011006a011401180211dae19d401585eb046615342a880d501a636744e38d2b04ca265c4f2402b96262c6c005800700622cb41098215000a1954009887f1c861c0c42281f103ea089c58683d70e0e2164474883f021e231437a85ce80232c6c005800700622cb459580050caa004c43f8e431862061c00a84fb0c7e002431485c90b8e12f45898d45042608140148b190f563c343038f0b0f06147400b87031606000c57d8aff160e19cc486870910da00843d4806700de00cc01780ff0d9a031404a80bd0a1900260058b1b000a001c0188b2d0caa004c618887f1c86061c00a84fb0c7e00a458c87ab00123c343038b2b1e161e0c0cd8511002e2bfc5808afb15fa00445db8b031086211458285650b0215ec0158035006e00f410a860f042208141098b410bea2c4c0f581f703ea08942a68551162e3b5c6cb8bf30f3e1e642958cd50ede1adc3ba8c0b0d5a2ffc5878bf917922fb46fc403d8026005c01580351636002c0038031165a15ec0028655186221fc7218187002a13ec31f802916321eac786860716563c2c3c1851d0a46146c3818b0300062bec57f86230b8e172c2e480210cea00ec0f581f50bc62c5c01e823501aa0344366840d012a1abc12a8322807b2cac58d800b000e00c459680131e1a001478586550c7e30c4311803b03d62c5c2f181f50cea171c3d586070f06148c00b887f0e062c0c0018afb15fe07241168d2b0d9a24fc35b80950d5e0c8c12b82550816367402680ce80772cac303851b1636001432a81871606000c57d8aff0bd608dc2a68e8e806f004c00b803500162c643d580071e1a001443f8e43163600c459686551862061c00a84fb0c0e2cac78587830a3a144431f8b0300062bec57f890d10da008413e83fd06a6171c12b854f0aa22d0441480fd023627140f880ff044a084439780f501b204c2015cb1b0016001c0188b2d0aca001432a8013186221fc7218187002a13ec31f802916322cac7858f0d160e19cc015860f04222d0458980ff0e121ea2015c0050016004c43f8e43000e2c6c0188b2d0caa30c40c3801509f6147400b8b07121a21b431f802916321eac786860716563c2c3c1851b1606000c57d8aff0c46171c010806f006600bc70a823703ae07ac0e9401b80162c6c002800700622cb432a80131862))) ((.seq (ReplayFast.packedGroup 6 0x40dd847b0006155c081885f140e24fc35c8691001a20840d6810b0435000e58d8005030e002c00388891c86004400b8119165a30c4004800f09f6146c1ae8e8b163200040dd897b01a60344031820b04721444290863f0e060d9c591801314421c745908b0300062bec57f8d450c460054172857d0aee076c0d080291b2d0006002800b000e22247218011002e04645968c3100122c6c0c3800f09f6147c33880010e060d9c1ae8b230026288438e8b2104ba0dac5808afd160e19cc3d98d370d9a1afc35c8095002a155c1e28a0711da1a640068837114630743538b1f0bc203040448b0d058213fc2cc8d3f05a20b640338507004d0056005800711120dac00887030f6619cc36680951a6e24340028e43002e04645968c3100122c6c0c3800f09f6147428b85130a42147c31f851b0ce20d9c1ae8b230026288438e8b211d162c64105825d06de2c0c421800315f62bfc6a2862301de1e4c2be8577100e0a044c289831302098c58b80470d4e06dc0f481e10dc61b9442c897b1baa003441b806301a203b4172801d08e20e0415880f2801f00443818007002e0d9c1ae8b23001622240098a210e3a2c843548b1b02322cb47458b1904160014618825d06de0024721836b030e2c0457e800f020239f4380858b140e22744518725117e01d460e8015160e00d40dd897b0492093414f851b1b2e11ec14085050e16032c024843c802b19cc3d98901032634da009cb1b000e004400b8119165a002c444835d1d162c64105800518622c8c0048e43030e2c0c0018afb15fe1fd43e18b2b1e16141428d86070c7e14640098f0d0f0600640dd897b0472034406981e5002a155c081885f06fa189c49f85c7035a0424083825a802b2c6c59580070022005c08c8b2d001622241ae8e8b1632082c00480051c86061c6188f0b0a0a146c00c81bb047207944bd80d301a2181c0098f0d0f06144431f8b0300062bec57f8d450c4600542be85c70b9219cc0d0825a803300440098f0d0012001400580071112390c58d8187002e04645968c3116563c2c282851d0a3e0d74591825d06ce1c0c5838673121a00542ab8087003226ac38e8a07164220dc58f82b90582019c41d40198016001c444836b0022005c1ae8e8b163200240028119165a30c458d820b1656007c58b87b1160e19cc69b80131c86061c78585050a36006200ac0070022005c1ae8b23001622241b58e8b163200240028119165a30c458d820b1656007c58b87b11a6e1ae438186bf00263c3472181871e16141431f8d450c461e4c2be88bb116a00ec59081f50035004e00480050016001c4448e431636061c008801702322cb46188b2b1e16141431f835d1d162c641058b2306ce1c0c3fa87c3001e289473e8a070e3a0e7c41f8725117e2c8431086230afa160c01d885d03ea0082008c0090016001c4448b1b000a061c3e08b2501ae0d9c198835b163a12bc7358b2304ea00c45908b2d13ea149c67d40098016001c444836b000a19c422b845308a210ec583836706ba19cc3d98b25164634dc38186cd012a002451087af13861a9c42a88ec8013002c0028451160e1ecc3398457000e22241b5843b06ce2c9469b835d1d162c6439a8b1b02322cb410587030d9a30c432a844108a6390c0c38b2b01ba3c2c07f89c1144a3c34008400780162c6c0028187108e21143fa87c300261c0c43f80171c86001c0188b2d0caa30c40048b231d162c64105801509f6146c288802314420094583850f006a06ec29a82351626035c38e82e10056155c42f8a070d721a44006821a8057004c381800b004628840048b2310fe2c6c0038031165a3a2c58c820b000a19540c38e431862005427d851b004a2c1c0dd823501ae1c745908511002e00d4095810901a603440318d9704720684290863f1606000c57d8aff1a8a188c172857703b600a623883810ae61032012c00b0026008c51080151636001c0188b2d10fe00247458b1904162c8c0028c310caa390c00b8703030e24340128b1700523514329855711da281c4518699001a022428140298046002c009890d004a2c5c4c187b3144221fc0048e8b16322c6c0038031165a193c2c189c6804b008c002800b002621fc7218007163600c459686551862061c00a84fb0a3a146c0048e8b1632082c00b87c1036e08e411a81e700de2c346bd8819163d008e002800b002621fc7218007163600c459686551862061c00a84fb0a3a146431f86070a3600247458b1904162c8c00b8b0300062bec57f87f50f862cac7868f0b0a06008c2ab8103010e217c3298627127e281c4d5802904f200d40dd827d04fe08e40d6825704aa00942f181090f6d00a60048b1b0016001c0188b2d0026008c2ab80871646001443f8e4316563c2c00b80150caa3c342818c311d162c6410581870206194c50389ab0fea1f0c42f801f162e1ec427d851b160e19cc00cc0190e6a06cc386871100d21ffc5864023802600145958f0b000e3c34005887f1c862c6c0188b2d0caa30c40c3801509f618fc0048e8b1632082c59187f50f86351431187930afa160c01d88bf117622d442e81f51642008649f801b821e034457840159636002c0038031165a004c43f80091d162c641058b23000a30c432a8703030e210c33887f50f86115c2298451160e19cc3d9801514420eec3d789c30b06) (ReplayFast.packedGroup 2 0x2c6c0028007000219ac32a8b25165a046400b40018012001400580071112390c58d8187108e21143fa87c300221c0c00b836706ba04645918e8b165a2c64618820b0026288438e8b21001e13ec17085190a2a))))))))))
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
    (h : ∀ a ∈ xs, Replay.Sat f (Replay.readBits 40 a)) :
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
  rows.all fun t => decide (t.1.good root) && (prune t.1.val cut == Replay.readBits 40 t.2)
theorem checkAppend (cut : Nat) (a b : List Row) :
    checkRows cut (a++b) = (checkRows cut a && checkRows cut b) := by
  simp only [checkRows,List.all_append]
theorem checkJoin (cut : Nat) (a b : List Row) (ha : checkRows cut a = true) (hb : checkRows cut b = true) :
    checkRows cut (a ++ b) = true := by
  rw [checkAppend,ha,hb]; rfl
theorem rowsSound {p : Path} {w d : List Nat} (h : Sheet p 6 w d) (c : crossings p=6)
    (sub : root ⊆ d) (cut : Nat) (rows : List Row) (checked : checkRows cut rows = true)
    (hf : ∀ k, cut.testBit k = true → model p d w (k/2) ≠ (k%2 == 0)) :
    ∀ u ∈ rows.map Prod.snd, Replay.Sat (model p d w) (Replay.readBits 40 u) := by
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
def cut : Nat := 0x9000000000200000000000000002000000000000000000000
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
((.up 2 [1, 4, 10]), 0x2a02402803),
((.up 2 [1, 10, 18]), 0x4a05402803),
((.up 2 [1, 10, 34]), 0x8a05402803),
((.low 2 [4, 6, 10, 18, 34, 66]), 0x2082102202402803004005),
((.up 3 [1, 7, 19]), 0x4e03c03803),
((.up 3 [1, 7, 35]), 0x8e03c03803),
((.up 3 [1, 11, 19]), 0x4e05c03803),
((.up 3 [1, 19, 35]), 0x8e09c03803),
((.low 3 [4, 7, 11, 19, 35, 67]), 0x20c2182302602c03804007),
((.up 4 [3, 8, 20]), 0x5204404807),
((.up 4 [3, 8, 36]), 0x9204404807),
((.up 4 [2, 8, 20]), 0x5204404805),
((.up 4 [2, 8, 36]), 0x9204404805),
((.up 4 [8, 12, 20]), 0x5206408809),
((.up 4 [8, 12, 36]), 0x9206408809),
((.up 4 [8, 20, 36]), 0x920a408809),
((.cycle [4, 8, 68, 72]), 0x12222408809),
((.up 5 [1, 13, 37]), 0x9606c05803),
((.up 6 [8, 2, 14]), 0x3a04406805),
((.up 6 [8, 2, 22]), 0x5a04406805),
((.up 6 [8, 2, 38]), 0x9a04406805)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows0OK : C6Projection.checkRows cut rows0 = true := by decide +kernel
private def rows1 : List C6Projection.Row := [((.up 6 [8, 14, 22]), 0x5a0740880d),
((.up 6 [8, 14, 38]), 0x9a0740880d),
((.up 6 [8, 22, 38]), 0x9a0b40880d),
((.low 6 [5, 2, 14, 22, 38, 70]), 0x2182302602c03803405004),
((.cycle [6, 8, 70, 72]), 0x1222340880d),
((.endpt 5 0), 0x86903),
((.up 7 [8, 3, 15]), 0x3e04407807),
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
((.up 8 [16, 24, 72]), 0x1220c410811),
((.up 8 [16, 40, 72]), 0x12214410811),
((.up 8 [24, 40, 72]), 0x12214418811),
((.low 8 [7, 6, 4, 16, 24, 40]), 0x2201401802002203806008),
((.cycle [8, 16, 72, 80]), 0x14224410811),
((.cycle [8, 24, 72, 88]), 0x16224418811),
((.cycle [8, 40, 72, 104]), 0x1a224428811)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows1OK : C6Projection.checkRows cut rows1 = true := by decide +kernel
private def rows2 : List C6Projection.Row := [((.up 9 [11, 13, 1]), 0x3605c09803),
((.up 9 [13, 1, 25]), 0x6606c09803),
((.up 10 [12, 2, 42]), 0x640a805),
((.up 10 [12, 26, 42]), 0xd40c815),
((.up 10 [12, 42, 74]), 0x2540c815),
((.up 10 [14, 2, 42]), 0x740a805),
((.up 10 [14, 26, 42]), 0xd40e815),
((.up 10 [14, 42, 74]), 0x2540e815),
((.up 10 [2, 26, 42]), 0xd40a805),
((.up 10 [2, 42, 74]), 0x2540a805),
((.up 10 [26, 42, 74]), 0x2541a815),
((.low 10 [9, 12, 14, 2, 26, 74]), 0x2282501a01c03005409004),
((.cycle [10, 12, 74, 76]), 0x2540c815),
((.cycle [10, 26, 42, 58]), 0x1d41a815),
((.endpt 9 0), 0x8a903),
((.up 11 [12, 27, 43]), 0xae0dc0c817),
((.up 11 [15, 3, 43]), 0xae07c0b807),
((.up 11 [3, 27, 43]), 0xae0dc0b807),
((.up 11 [27, 43, 75]), 0x12e15c1b817),
((.low 11 [9, 15, 3, 27, 43, 75]), 0x22c2582b03603c05c09006),
((.low 11 [12, 9, 15, 3, 27, 75]), 0x22c2581b01e03005c09006),
((.cycle [11, 27, 43, 59]), 0xee15c1b817),
((.endpt 10 0), 0x8b903),
((.up 12 [4, 28, 76]), 0xe40c809),
((.low 12 [11, 10, 16, 4, 28, 44]), 0x2301601c0200320580a008),
((.up 13 [14, 15, 77]), 0x13607c0e81b),
((.up 13 [14, 29, 77]), 0x1360ec0e81b),
((.up 13 [14, 45, 77]), 0x13616c0e81b),
((.up 13 [15, 29, 77]), 0x1360ec0f81b),
((.low 13 [14, 15, 9, 5, 29, 45]), 0x2341681d01e03806c0900a),
((.cycle [13, 14, 77, 78]), 0x13a26c0e81b),
((.cycle [13, 15, 77, 79]), 0x13e26c0f81b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows2OK : C6Projection.checkRows cut rows2 = true := by decide +kernel
private def rows3 : List C6Projection.Row := [((.cycle [13, 29, 77, 93]), 0x17626c1d81b),
((.cycle [13, 45, 77, 109]), 0x1b626c2d81b),
((.endpt 12 0), 0x8d903),
((.endpt 12 9), 0x8d915),
((.up 14 [13, 6, 30]), 0x7a0740d80d),
((.low 14 [16, 10, 6, 30, 46, 78]), 0x2382702e03c0400740a00c),
((.up 15 [13, 7, 31]), 0x7e07c0d80f),
((.low 15 [16, 11, 7, 31, 47, 79]), 0x23c2782f03e04007c0b00e),
((.up 16 [15, 8, 32]), 0x820840f811),
((.up 16 [14, 8, 32]), 0x820840e811),
((.up 16 [12, 8, 32]), 0x820840c811),
((.up 16 [8, 32, 48]), 0xc210410811),
((.up 17 [19, 1, 49]), 0xc609c11803),
((.up 17 [25, 1, 49]), 0xc60cc11803),
((.up 18 [20, 22, 26]), 0x6a0b414825),
((.up 18 [20, 22, 2]), 0x5a0a412805),
((.up 18 [20, 22, 50]), 0xca0b414825),
((.up 18 [20, 22, 82]), 0x14a0b414825),
((.up 18 [20, 26, 2]), 0x6a0a412805),
((.up 18 [20, 26, 50]), 0xca0d414825),
((.up 18 [20, 26, 82]), 0x14a0d414825),
((.up 18 [20, 2, 50]), 0xca0a412805),
((.up 18 [22, 26, 2]), 0x6a0b412805),
((.up 18 [22, 26, 50]), 0xca0d416825),
((.up 18 [22, 26, 82]), 0x14a0d416825),
((.up 18 [26, 2, 50]), 0xca0d412805),
((.low 18 [17, 22, 26, 2, 50, 82]), 0x2482903203405809411004),
((.low 18 [17, 20, 26, 2, 50, 82]), 0x2482903203405009411004),
((.low 18 [17, 20, 22, 2, 50, 82]), 0x2482903202c05009411004),
((.low 18 [17, 20, 22, 26, 2, 82]), 0x2482901a02c05009411004),
((.endpt 17 0), 0x92903),
((.endpt 17 5), 0x9290d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows3OK : C6Projection.checkRows cut rows3 = true := by decide +kernel
private def rows4 : List C6Projection.Row := [((.up 19 [20, 23, 27]), 0x6e0bc14827),
((.up 19 [20, 23, 3]), 0x5e0a413807),
((.up 19 [20, 23, 83]), 0x14e0bc14827),
((.up 19 [20, 27, 3]), 0x6e0a413807),
((.up 19 [20, 27, 51]), 0xce0dc14827),
((.up 19 [20, 27, 83]), 0x14e0dc14827),
((.up 19 [20, 3, 51]), 0xce0a413807),
((.up 19 [20, 51, 83]), 0x14e19c14827),
((.up 19 [23, 27, 83]), 0x14e0dc17827),
((.low 19 [17, 23, 27, 3, 51, 83]), 0x24c2983303605c09c11006),
((.low 19 [20, 17, 27, 3, 51, 83]), 0x24c2983303605009c11006),
((.low 19 [20, 17, 23, 27, 3, 83]), 0x24c2981b02e05009c11006),
((.cycle [19, 20, 27, 28]), 0x720dc14827),
((.endpt 18 0), 0x93903),
((.endpt 18 10), 0x93917),
((.endpt 18 12), 0x9391b),
((.up 20 [19, 18, 28]), 0x720a413825),
((.up 20 [19, 28, 52]), 0xd20e414827),
((.up 20 [18, 28, 52]), 0xd20e414825),
((.up 20 [28, 52, 84]), 0x1521a41c829),
((.low 20 [18, 24, 28, 4, 52, 84]), 0x2502a0340380600a412008),
((.low 20 [19, 24, 28, 4, 52, 84]), 0x2502a0340380600a413008),
((.low 20 [19, 18, 24, 4, 52, 84]), 0x2502a03403005209812008),
((.low 20 [19, 18, 24, 28, 4, 84]), 0x2502a01c03005209812008),
((.low 20 [19, 18, 24, 28, 4, 52]), 0x2501a01c03005209812008),
((.endpt 19 1), 0x94905),
((.endpt 19 7), 0x94911),
((.up 21 [22, 23, 29]), 0x760bc1682b),
((.up 21 [22, 23, 53]), 0xd60bc1682b),
((.up 21 [22, 29, 85]), 0x1560ec1682b),
((.up 21 [23, 29, 85]), 0x1560ec1782b),
((.up 21 [23, 53, 85]), 0x1561ac1782b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows4OK : C6Projection.checkRows cut rows4 = true := by decide +kernel
private def rows5 : List C6Projection.Row := [((.low 21 [22, 17, 29, 5, 53, 85]), 0x2542a83503a0580ac1100a),
((.cycle [21, 22, 53, 54]), 0xda1ac1682b),
((.up 22 [21, 18, 30]), 0x7a0b415825),
((.up 22 [21, 30, 6]), 0x7a0b41580d),
((.up 22 [21, 30, 54]), 0xda0f41682b),
((.up 22 [21, 6, 54]), 0xda0b41580d),
((.up 22 [18, 30, 6]), 0x7a0b41280d),
((.up 22 [18, 30, 54]), 0xda0f416825),
((.up 22 [30, 54, 86]), 0x15a1b41e82d),
((.low 22 [24, 18, 30, 6, 54, 86]), 0x2582b03603c0600b41200c),
((.low 22 [21, 18, 30, 6, 54, 86]), 0x2582b03603c05a0a81200c),
((.low 22 [21, 24, 30, 6, 54, 86]), 0x2582b03603c0600b41500c),
((.low 22 [21, 24, 18, 6, 54, 86]), 0x2582b03603005a0a81200c),
((.low 22 [21, 24, 18, 30, 54, 86]), 0x2582b03603c0600b415024),
((.low 22 [21, 24, 18, 30, 6, 86]), 0x2582b01e03005a0a81200c),
((.cycle [22, 30, 54, 62]), 0xfa1b41e82d),
((.endpt 21 19), 0x96929),
((.up 23 [21, 19, 31]), 0x7e0bc15827),
((.up 23 [21, 19, 55]), 0xde0bc15827),
((.up 23 [21, 31, 55]), 0xde0fc1782b),
((.up 23 [19, 31, 55]), 0xde0fc17827),
((.low 23 [24, 19, 31, 7, 55, 87]), 0x25c2b83703e0600bc1300e),
((.low 23 [24, 21, 31, 7, 55, 87]), 0x25c2b83703e0600bc1500e),
((.low 23 [24, 21, 19, 7, 55, 87]), 0x25c2b83703005e0a81300e),
((.low 23 [24, 21, 19, 31, 55, 87]), 0x25c2b83703e0600bc15026),
((.cycle [23, 31, 55, 63]), 0xfe1bc1f82f),
((.endpt 22 19), 0x97929),
((.up 24 [23, 20, 8]), 0x620bc14811),
((.up 24 [23, 32, 8]), 0x820c417811),
((.up 24 [23, 8, 56]), 0xe20c417811),
((.up 24 [22, 20, 8]), 0x620b414811),
((.up 24 [22, 32, 8]), 0x820c416811)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows5OK : C6Projection.checkRows cut rows5 = true := by decide +kernel
private def rows6 : List C6Projection.Row := [((.up 24 [22, 8, 56]), 0xe20c416811),
((.up 24 [20, 32, 8]), 0x820c414811),
((.up 24 [20, 8, 56]), 0xe20c414811),
((.up 24 [32, 8, 56]), 0xe210418811),
((.up 25 [26, 27, 57]), 0xe60dc1a833),
((.up 25 [26, 27, 89]), 0x1660dc1a833),
((.up 26 [25, 30, 10]), 0x7a0d419815),
((.up 26 [30, 18, 10]), 0x7a0d412815),
((.low 26 [28, 30, 18, 10, 58, 90]), 0x2682d03a03c0700d412014),
((.low 26 [25, 28, 30, 10, 58, 90]), 0x2682d03a03c0700d419014),
((.low 26 [25, 28, 30, 18, 58, 90]), 0x2682d03a03c0700d419024),
((.cycle [26, 28, 30, 32]), 0x820f41c835),
((.endpt 25 19), 0x9a929),
((.endpt 25 21), 0x9a92d),
((.up 27 [25, 31, 19]), 0x7e0dc19827),
((.up 27 [25, 31, 59]), 0xee0fc1b833),
((.up 27 [25, 19, 59]), 0xee0dc19827),
((.up 27 [31, 19, 11]), 0x7e0dc13817),
((.up 27 [31, 19, 59]), 0xee0fc1b827),
((.up 27 [19, 11, 59]), 0xee0dc13817),
((.up 27 [19, 59, 91]), 0x16e1dc1b827),
((.low 27 [25, 31, 19, 11, 59, 91]), 0x26c2d83b03e06e0c813016),
((.low 27 [28, 31, 19, 11, 59, 91]), 0x26c2d83b03e0700dc13016),
((.low 27 [28, 25, 19, 11, 59, 91]), 0x26c2d83b03806e0c813016),
((.low 27 [28, 25, 31, 11, 59, 91]), 0x26c2d83b03e0700dc19016),
((.cycle [27, 28, 31, 32]), 0x820fc1c837),
((.cycle [27, 28, 59, 60]), 0xf21dc1c837),
((.up 28 [27, 26, 32]), 0x820e41b835),
((.up 28 [27, 26, 60]), 0xf20e41b835),
((.up 28 [27, 32, 20]), 0x820e41b829),
((.up 28 [27, 32, 12]), 0x820e41b819),
((.up 28 [27, 32, 60]), 0xf21041c837)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows6OK : C6Projection.checkRows cut rows6 = true := by decide +kernel
private def rows7 : List C6Projection.Row := [((.up 28 [26, 32, 20]), 0x820e41a829),
((.up 28 [26, 32, 12]), 0x820e41a819),
((.up 28 [26, 32, 60]), 0xf21041c835),
((.up 28 [26, 20, 60]), 0xf20e41a829),
((.up 28 [32, 20, 12]), 0x820e414819),
((.up 28 [32, 20, 60]), 0xf21041c829),
((.up 28 [32, 20, 92]), 0x1721041c829),
((.up 28 [32, 12, 60]), 0xf21041c819),
((.up 28 [32, 60, 92]), 0x1721e420839),
((.low 28 [27, 26, 20, 12, 60, 92]), 0x2702e03c03906c0d014018),
((.cycle [28, 32, 60, 64]), 0x1021e420839),
((.endpt 27 0), 0x9c903),
((.up 29 [30, 31, 13]), 0x7e0f41d81b),
((.up 29 [30, 13, 61]), 0xf60f41d81b),
((.up 29 [31, 21, 13]), 0x7e0ec1581b),
((.up 29 [31, 13, 61]), 0xf60fc1d81b),
((.up 30 [29, 32, 26]), 0x820f41d835),
((.up 30 [29, 32, 22]), 0x820f41d82d),
((.up 30 [29, 32, 62]), 0xfa1041e83b),
((.up 30 [32, 26, 22]), 0x820f41a82d),
((.up 30 [32, 26, 14]), 0x820f41a81d),
((.up 30 [32, 26, 62]), 0xfa1041e835),
((.up 30 [32, 26, 94]), 0x17a1041e835),
((.up 30 [32, 22, 14]), 0x820f41681d),
((.up 30 [32, 22, 62]), 0xfa1041e82d),
((.up 30 [32, 22, 94]), 0x17a1041e82d),
((.up 30 [32, 14, 62]), 0xfa1041e81d),
((.up 30 [32, 62, 94]), 0x17a1f42083d),
((.up 30 [26, 22, 62]), 0xfa0f41a82d),
((.up 30 [22, 14, 62]), 0xfa0f41681d),
((.low 30 [29, 26, 22, 14, 62, 94]), 0x2782f03e03d0740d01601c),
((.cycle [30, 32, 62, 64]), 0x1021f42083d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows7OK : C6Projection.checkRows cut rows7 = true := by decide +kernel
private def rows8 : List C6Projection.Row := [((.up 31 [32, 29, 27]), 0x820fc1d837),
((.up 31 [32, 29, 23]), 0x820fc1d82f),
((.up 31 [32, 29, 63]), 0xfe1041f83b),
((.up 31 [32, 27, 23]), 0x820fc1b82f),
((.up 31 [32, 27, 15]), 0x820fc1b81f),
((.up 31 [32, 27, 63]), 0xfe1041f837),
((.up 31 [32, 27, 95]), 0x17e1041f837),
((.up 31 [32, 23, 15]), 0x820fc1781f),
((.up 31 [32, 23, 63]), 0xfe1041f82f),
((.up 31 [32, 15, 63]), 0xfe1041f81f),
((.up 31 [32, 63, 95]), 0x17e1fc2083f),
((.up 31 [29, 23, 63]), 0xfe0fc1d82f),
((.up 31 [27, 23, 63]), 0xfe0fc1b82f),
((.up 31 [27, 63, 95]), 0x17e1fc1f837),
((.up 31 [23, 15, 63]), 0xfe0fc1781f),
((.low 31 [29, 27, 23, 15, 63, 95]), 0x27c2f83f03f0740d81701e),
((.cycle [31, 32, 63, 64]), 0x1021fc2083f),
((.endpt 30 0), 0x9f903),
((.up 32 [31, 30, 28]), 0x820fc1e839),
((.up 32 [31, 30, 16]), 0x820fc1e821),
((.up 32 [31, 28, 16]), 0x820fc1c821),
((.up 32 [31, 16, 64]), 0x1021041f821),
((.up 32 [30, 28, 16]), 0x820f41c821),
((.up 32 [30, 16, 64]), 0x1021041e821),
((.up 32 [28, 16, 64]), 0x1021041c821),
((.low 32 [30, 28, 24, 16, 64, 96]), 0x500400410780e018020),
((.low 32 [31, 28, 24, 16, 64, 96]), 0x5004004107c0e018020),
((.low 32 [31, 30, 24, 16, 64, 96]), 0x5004004107c0f018020),
((.low 32 [31, 30, 28, 16, 64, 96]), 0x5004004107c0f01c020),
((.low 32 [31, 30, 28, 24, 64, 96]), 0x5004004107c0f01c030),
((.low 32 [31, 30, 28, 24, 16, 96]), 0x5002083e0780e018020),
((.low 32 [31, 30, 28, 24, 16, 64]), 0x2802002083e0780e018020)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows8OK : C6Projection.checkRows cut rows8 = true := by decide +kernel
private def rows9 : List C6Projection.Row := [((.endpt 31 2), 0xa0907),
((.endpt 31 7), 0xa0911),
((.endpt 31 13), 0xa091d),
((.endpt 31 14), 0xa091f),
((.endpt 31 19), 0xa0929),
((.endpt 31 21), 0xa092d),
((.endpt 31 22), 0xa092f),
((.endpt 31 25), 0xa0935),
((.endpt 31 26), 0xa0937),
((.up 34 [36, 38, 42]), 0x13424845),
((.up 34 [36, 42, 50]), 0x19424845),
((.up 34 [36, 42, 2]), 0x12422805),
((.up 34 [38, 42, 2]), 0x13422805),
((.up 34 [42, 50, 2]), 0x19422805),
((.cycle [34, 36, 42, 44]), 0x16424845),
((.up 35 [36, 39, 43]), 0xae13c24847),
((.up 35 [36, 39, 51]), 0xce13c24847),
((.up 35 [36, 39, 3]), 0x9e12423807),
((.up 35 [36, 43, 51]), 0xce15c24847),
((.up 35 [36, 43, 3]), 0xae12423807),
((.up 35 [39, 43, 3]), 0xae13c23807),
((.low 35 [33, 39, 43, 51, 3, 99]), 0x28c3183305609c11c21006),
((.endpt 34 0), 0xa3903),
((.up 36 [35, 34, 52]), 0xd212423845),
((.up 36 [35, 44, 4]), 0xb212423809),
((.up 36 [35, 52, 4]), 0xd212423809),
((.up 36 [35, 4, 100]), 0x19212423809),
((.up 36 [34, 52, 4]), 0xd212422809),
((.up 36 [34, 4, 100]), 0x19212422809),
((.up 36 [44, 52, 4]), 0xd216424809),
((.low 36 [34, 40, 44, 52, 4, 100]), 0x290320340580a012422008),
((.low 36 [35, 40, 44, 52, 4, 100]), 0x290320340580a012423008)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows9OK : C6Projection.checkRows cut rows9 = true := by decide +kernel
private def rows10 : List C6Projection.Row := [((.low 36 [35, 34, 40, 52, 4, 100]), 0x2903203405009211822008),
((.low 36 [35, 34, 40, 44, 4, 100]), 0x2903202c05009211822008),
((.low 36 [35, 34, 40, 44, 52, 100]), 0x290320340580a012423044),
((.low 36 [35, 34, 40, 44, 52, 4]), 0x2901a02c05009211822008),
((.endpt 35 1), 0xa4905),
((.endpt 35 2), 0xa4907),
((.endpt 35 7), 0xa4911),
((.endpt 35 11), 0xa4919),
((.endpt 35 13), 0xa491d),
((.endpt 35 14), 0xa491f),
((.endpt 35 19), 0xa4929),
((.endpt 35 21), 0xa492d),
((.endpt 35 22), 0xa492f),
((.endpt 35 25), 0xa4935),
((.endpt 35 26), 0xa4937),
((.endpt 35 31), 0xa4941),
((.up 37 [38, 39, 45]), 0xb613c2684b),
((.up 37 [38, 39, 53]), 0xd613c2684b),
((.low 37 [39, 33, 45, 53, 5, 101]), 0x2943283505a09c12c2100a),
((.low 37 [38, 33, 45, 53, 5, 101]), 0x2943283505a09812c2100a),
((.endpt 36 0), 0xa5903),
((.endpt 36 12), 0xa591b),
((.endpt 36 18), 0xa5927),
((.up 38 [37, 34, 46]), 0xba13425845),
((.up 38 [37, 46, 54]), 0xda1742684b),
((.up 38 [37, 54, 6]), 0xda1342580d),
((.up 38 [37, 54, 102]), 0x19a1b42684b),
((.up 38 [46, 54, 6]), 0xda1742680d),
((.low 38 [40, 34, 46, 54, 6, 102]), 0x2983303605c0a01342200c),
((.low 38 [37, 40, 46, 54, 6, 102]), 0x2983303605c0a01342500c),
((.low 38 [37, 40, 34, 54, 6, 102]), 0x2983303605009a1282200c),
((.low 38 [37, 40, 34, 46, 6, 102]), 0x2983302e05009a1282200c)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows10OK : C6Projection.checkRows cut rows10 = true := by decide +kernel
private def rows11 : List C6Projection.Row := [((.low 38 [37, 40, 34, 46, 54, 102]), 0x2983303605c0a013425044),
((.low 38 [37, 40, 34, 46, 54, 6]), 0x2981b02e05009a1282200c),
((.endpt 37 7), 0xa6911),
((.endpt 37 19), 0xa6929),
((.endpt 37 21), 0xa692d),
((.endpt 37 22), 0xa692f),
((.endpt 37 31), 0xa6941),
((.endpt 37 35), 0xa6949),
((.up 39 [37, 35, 47]), 0xbe13c25847),
((.up 39 [37, 35, 55]), 0xde13c25847),
((.up 39 [37, 35, 7]), 0x9e12c2380f),
((.up 39 [37, 47, 55]), 0xde17c2784b),
((.up 39 [37, 47, 7]), 0xbe13c2580f),
((.up 39 [37, 55, 7]), 0xde13c2580f),
((.up 39 [35, 47, 55]), 0xde17c27847),
((.up 39 [35, 55, 7]), 0xde13c2380f),
((.up 39 [35, 55, 103]), 0x19e1bc27847),
((.low 39 [40, 35, 47, 55, 7, 103]), 0x29c3383705e0a013c2300e),
((.low 39 [40, 37, 47, 55, 7, 103]), 0x29c3383705e0a013c2500e),
((.low 39 [40, 37, 35, 55, 7, 103]), 0x29c3383705009e1282300e),
((.low 39 [40, 37, 35, 47, 7, 103]), 0x29c3382f05009e1282300e),
((.low 39 [40, 37, 35, 47, 55, 103]), 0x29c3383705e0a013c25046),
((.low 39 [40, 37, 35, 47, 55, 7]), 0x29c1b82f05009e1282300e),
((.cycle [39, 47, 55, 63]), 0xfe1bc2f84f),
((.endpt 38 7), 0xa7911),
((.endpt 38 21), 0xa792d),
((.endpt 38 22), 0xa792f),
((.endpt 38 31), 0xa7941),
((.endpt 38 35), 0xa7949),
((.endpt 38 37), 0xa794d),
((.up 40 [39, 38, 8]), 0xa213c26811),
((.up 40 [39, 36, 8]), 0xa213c24811)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows11OK : C6Projection.checkRows cut rows11 = true := by decide +kernel
private def rows12 : List C6Projection.Row := [((.up 40 [39, 48, 8]), 0xc214427811),
((.up 40 [39, 56, 8]), 0xe214427811),
((.up 40 [38, 36, 8]), 0xa213424811),
((.up 40 [38, 48, 8]), 0xc214426811),
((.up 40 [38, 56, 8]), 0xe214426811),
((.up 40 [36, 48, 8]), 0xc214424811),
((.up 40 [36, 56, 8]), 0xe214424811),
((.up 40 [48, 56, 8]), 0xe218428811),
((.up 41 [42, 43, 45]), 0x16c2b853),
((.up 41 [42, 43, 57]), 0x1cc2b853),
((.up 41 [42, 45, 57]), 0x1cc2d853),
((.low 41 [43, 45, 33, 57, 9, 105]), 0x2a43483905a0ac14c21012),
((.endpt 40 0), 0xa9903),
((.up 42 [41, 46, 34]), 0x17429845),
((.up 42 [41, 46, 58]), 0x1d42e853),
((.up 42 [41, 34, 58]), 0x1d429845),
((.up 42 [46, 34, 58]), 0x1d42e845),
((.low 42 [44, 46, 34, 58, 10, 106]), 0x5506a0740b816022014),
((.low 42 [41, 46, 34, 58, 10, 106]), 0x5506a0740b814822014),
((.low 42 [41, 44, 34, 58, 10, 106]), 0x5506a0740b014822014),
((.low 42 [41, 44, 46, 58, 10, 106]), 0x5506a0740b816029014),
((.low 42 [41, 44, 46, 34, 10, 106]), 0x5506a05c0b014822014),
((.low 42 [41, 44, 46, 34, 58, 106]), 0x5506a0740b816029044),
((.low 42 [41, 44, 46, 34, 58, 10]), 0x5503a05c0b014822014),
((.cycle [42, 44, 46, 48]), 0x1842e859),
((.endpt 41 31), 0xaa941),
((.endpt 41 35), 0xaa949),
((.endpt 41 37), 0xaa94d),
((.up 43 [41, 47, 35]), 0xbe15c29847),
((.up 43 [41, 47, 59]), 0xee17c2b853),
((.up 43 [41, 35, 59]), 0xee15c29847),
((.up 43 [41, 35, 11]), 0xae14c23817)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows12OK : C6Projection.checkRows cut rows12 = true := by decide +kernel
private def rows13 : List C6Projection.Row := [((.up 43 [41, 35, 107]), 0x1ae15c29847),
((.up 43 [41, 59, 11]), 0xee15c29817),
((.up 43 [41, 59, 107]), 0x1ae1dc2b853),
((.up 43 [47, 35, 59]), 0xee17c2b847),
((.up 43 [47, 35, 107]), 0x1ae17c2b847),
((.low 43 [44, 47, 35, 59, 11, 107]), 0x2ac3583b05e0b015c23016),
((.low 43 [44, 41, 47, 59, 11, 107]), 0x2ac3583b05e0b015c29016),
((.low 43 [44, 41, 47, 35, 11, 107]), 0x2ac3582f0580ae14823016),
((.low 43 [44, 41, 47, 35, 59, 107]), 0x2ac3583b05e0b015c29046),
((.low 43 [44, 41, 47, 35, 59, 11]), 0x2ac1d82f0580ae14823016),
((.cycle [43, 47, 59, 63]), 0xfe1dc2f857),
((.endpt 42 26), 0xab937),
((.endpt 42 35), 0xab949),
((.up 44 [43, 42, 48]), 0x1842c857),
((.up 44 [43, 42, 36]), 0x1642b849),
((.up 44 [43, 42, 60]), 0x1e42c857),
((.up 44 [43, 42, 108]), 0x3642c857),
((.up 44 [43, 48, 60]), 0xf21842c857),
((.up 44 [43, 36, 60]), 0xf21642b849),
((.up 44 [42, 48, 36]), 0x1842c849),
((.up 44 [42, 48, 60]), 0x1e430859),
((.up 44 [42, 48, 12]), 0x1842c819),
((.up 44 [42, 48, 108]), 0x36430859),
((.up 44 [42, 36, 60]), 0x1e42c849),
((.up 44 [42, 36, 12]), 0x16424819),
((.up 44 [42, 36, 108]), 0x3642c849),
((.up 44 [42, 60, 12]), 0x1e42c819),
((.up 44 [42, 60, 108]), 0x3643c859),
((.up 44 [48, 36, 60]), 0xf21842c849),
((.up 45 [46, 61, 13]), 0xf61742d81b),
((.up 45 [47, 61, 13]), 0xf617c2d81b),
((.up 45 [41, 61, 13]), 0xf616c2981b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows13OK : C6Projection.checkRows cut rows13 = true := by decide +kernel
private def rows14 : List C6Projection.Row := [((.up 45 [37, 61, 13]), 0xf616c2581b),
((.low 45 [46, 47, 41, 37, 61, 109]), 0x2b43683d05e0b816c2904a),
((.endpt 44 37), 0xad94d),
((.up 46 [45, 48, 42]), 0x1842e85b),
((.up 46 [45, 42, 38]), 0x1742d84d),
((.up 46 [45, 42, 62]), 0x1f42e85b),
((.up 46 [48, 42, 38]), 0x1842e84d),
((.up 46 [48, 42, 62]), 0x1f43085d),
((.up 46 [48, 42, 14]), 0x1842e81d),
((.up 46 [48, 42, 110]), 0x3743085d),
((.up 46 [48, 38, 62]), 0xfa1842e84d),
((.up 46 [42, 38, 62]), 0x1f42e84d),
((.up 46 [42, 38, 14]), 0x1742681d),
((.up 46 [42, 38, 110]), 0x3742e84d),
((.up 46 [42, 62, 14]), 0x1f42e81d),
((.up 46 [42, 62, 110]), 0x3743e85d),
((.up 46 [38, 62, 110]), 0x1ba1f42e84d),
((.up 47 [48, 45, 43]), 0xc217c2d857),
((.up 47 [48, 45, 39]), 0xc217c2d84f),
((.up 47 [48, 45, 63]), 0xfe1842f85b),
((.up 47 [48, 43, 39]), 0xc217c2b84f),
((.up 47 [48, 43, 63]), 0xfe1842f857),
((.up 47 [48, 43, 15]), 0xc217c2b81f),
((.up 47 [48, 43, 111]), 0x1be1842f857),
((.up 47 [48, 39, 63]), 0xfe1842f84f),
((.up 47 [48, 39, 111]), 0x1be1842f84f),
((.up 47 [48, 63, 15]), 0xfe1842f81f),
((.up 47 [48, 63, 111]), 0x1be1fc3085f),
((.up 47 [45, 43, 39]), 0xbe16c2b84f),
((.up 47 [45, 43, 63]), 0xfe17c2d857),
((.up 47 [43, 39, 63]), 0xfe17c2b84f),
((.up 47 [43, 39, 15]), 0xbe15c2781f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows14OK : C6Projection.checkRows cut rows14 = true := by decide +kernel
private def rows15 : List C6Projection.Row := [((.up 47 [43, 63, 15]), 0xfe17c2b81f),
((.up 47 [43, 63, 111]), 0x1be1fc2f857),
((.up 47 [39, 63, 15]), 0xfe17c2781f),
((.up 47 [39, 63, 111]), 0x1be1fc2f84f),
((.cycle [47, 48, 111, 112]), 0x1c237c3085f),
((.low 48 [46, 44, 40, 64, 16, 112]), 0x2c0380400610b816028020),
((.low 48 [47, 44, 40, 64, 16, 112]), 0x2c0380400610bc16028020),
((.low 48 [47, 46, 40, 64, 16, 112]), 0x2c0380400610bc17028020),
((.low 48 [47, 46, 44, 64, 16, 112]), 0x2c0380400610bc1702c020),
((.low 48 [47, 46, 44, 40, 16, 112]), 0x2c03803085e0b816028020),
((.low 48 [47, 46, 44, 40, 64, 112]), 0x2c0380400610bc1702c050),
((.low 48 [47, 46, 44, 40, 64, 16]), 0x2c02003085e0b816028020),
((.endpt 47 1), 0xb0905),
((.endpt 47 2), 0xb0907),
((.endpt 47 7), 0xb0911),
((.endpt 47 11), 0xb0919),
((.endpt 47 14), 0xb091f),
((.endpt 47 19), 0xb0929),
((.endpt 47 21), 0xb092d),
((.endpt 47 22), 0xb092f),
((.endpt 47 25), 0xb0935),
((.endpt 47 26), 0xb0937),
((.endpt 47 31), 0xb0941),
((.endpt 47 35), 0xb0949),
((.endpt 47 37), 0xb094d),
((.endpt 47 38), 0xb094f),
((.endpt 47 41), 0xb0955),
((.endpt 47 42), 0xb0957),
((.endpt 47 44), 0xb095b),
((.up 49 [50, 51, 113]), 0x1c619c32863),
((.up 49 [50, 53, 113]), 0x1c61ac32863),
((.up 49 [50, 57, 113]), 0x1c61cc32863)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows15OK : C6Projection.checkRows cut rows15 = true := by decide +kernel
private def rows16 : List C6Projection.Row := [((.up 49 [51, 53, 113]), 0x1c61ac33863),
((.up 49 [51, 57, 113]), 0x1c61cc33863),
((.up 49 [53, 57, 113]), 0x1c61cc35863),
((.low 49 [50, 51, 53, 57, 33, 17]), 0x2c41c8350660c818c21022),
((.cycle [49, 50, 113, 114]), 0x1ca38c32863),
((.endpt 48 0), 0xb1903),
((.endpt 48 12), 0xb191b),
((.endpt 48 17), 0xb1925),
((.endpt 48 18), 0xb1927),
((.endpt 48 20), 0xb192b),
((.endpt 48 29), 0xb193d),
((.endpt 48 30), 0xb193f),
((.endpt 48 34), 0xb1947),
((.endpt 48 36), 0xb194b),
((.endpt 48 40), 0xb1953),
((.up 50 [49, 52, 54]), 0xda1a432863),
((.up 50 [49, 54, 58]), 0xea1b432863),
((.up 50 [49, 54, 18]), 0xda19431825),
((.low 50 [52, 54, 58, 34, 18, 114]), 0x2c83903a06c0d019422024),
((.endpt 49 31), 0xb2941),
((.endpt 49 35), 0xb2949),
((.endpt 49 47), 0xb2961),
((.up 51 [52, 49, 55]), 0xde1a433863),
((.up 51 [49, 55, 59]), 0xee1bc33863),
((.up 51 [49, 55, 35]), 0xde19c31847),
((.up 51 [49, 55, 19]), 0xde19c31827),
((.up 51 [49, 59, 35]), 0xee19c31847),
((.up 51 [49, 35, 19]), 0xce18c23827),
((.low 51 [52, 55, 59, 35, 19, 115]), 0x2cc3983b06e0d019c23026),
((.endpt 50 35), 0xb3949),
((.endpt 50 47), 0xb3961),
((.up 52 [51, 56, 60]), 0xf21c434867)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows16OK : C6Projection.checkRows cut rows16 = true := by decide +kernel
private def rows17 : List C6Projection.Row := [((.up 52 [51, 56, 36]), 0xe21a433849),
((.up 52 [51, 60, 36]), 0xf21a433849),
((.up 52 [51, 36, 20]), 0xd219c24829),
((.up 52 [50, 56, 60]), 0xf21c434865),
((.up 52 [50, 56, 36]), 0xe21a432849),
((.up 52 [50, 60, 36]), 0xf21a432849),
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
((.cycle [52, 56, 116, 120]), 0x1e23a438869),
((.up 53 [54, 55, 49]), 0xde1b435863),
((.up 53 [54, 49, 61]), 0xf61b435863),
((.up 53 [54, 49, 37]), 0xda1ac3184b),
((.up 53 [54, 49, 21]), 0xda1ac3182b),
((.up 53 [55, 49, 61]), 0xf61bc35863),
((.up 53 [55, 49, 37]), 0xde1ac3184b),
((.up 53 [49, 61, 37]), 0xf61ac3184b),
((.up 53 [49, 61, 21]), 0xf61ac3182b),
((.up 53 [49, 37, 21]), 0xd618c2582b),
((.low 53 [54, 55, 61, 37, 21, 117]), 0x2d43a83d06e0d81ac2502a),
((.endpt 52 37), 0xb594d),
((.up 54 [53, 56, 62]), 0xfa1c43686b),
((.up 54 [53, 56, 38]), 0xe21b43584d),
((.up 54 [53, 56, 22]), 0xe21b43582d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows17OK : C6Projection.checkRows cut rows17 = true := by decide +kernel
private def rows18 : List C6Projection.Row := [((.up 54 [53, 62, 38]), 0xfa1b43584d),
((.up 54 [53, 62, 22]), 0xfa1b43582d),
((.up 54 [53, 38, 22]), 0xda1ac2682d),
((.up 54 [56, 50, 62]), 0xfa1c436865),
((.up 54 [56, 50, 38]), 0xe21b43284d),
((.up 54 [56, 50, 22]), 0xe21b43282d),
((.up 54 [56, 62, 38]), 0xfa1c43684d),
((.up 54 [56, 62, 22]), 0xfa1c43682d),
((.up 54 [56, 62, 118]), 0x1da1f43886d),
((.up 54 [56, 38, 22]), 0xe21b42682d),
((.up 54 [56, 38, 118]), 0x1da1c43684d),
((.up 54 [56, 22, 118]), 0x1da1c43682d),
((.up 54 [50, 62, 38]), 0xfa1b43284d),
((.up 54 [50, 62, 22]), 0xfa1b43282d),
((.up 54 [62, 38, 22]), 0xfa1b42682d),
((.up 54 [62, 38, 118]), 0x1da1f43684d),
((.up 54 [38, 22, 118]), 0x1da1b42682d),
((.low 54 [53, 50, 62, 38, 22, 118]), 0x2d83b03e06d0d41902602c),
((.low 54 [53, 56, 50, 62, 22, 118]), 0x2d83b03e0700da1a83202c),
((.low 54 [53, 56, 50, 62, 38, 118]), 0x2d83b03e0700da1a83204c),
((.cycle [54, 56, 118, 120]), 0x1e23b43886d),
((.endpt 53 0), 0xb6903),
((.endpt 53 18), 0xb6927),
((.endpt 53 48), 0xb6963),
((.up 55 [56, 53, 39]), 0xe21bc3584f),
((.up 55 [56, 53, 23]), 0xe21bc3582f),
((.up 55 [56, 51, 63]), 0xfe1c437867),
((.up 55 [56, 51, 39]), 0xe21bc3384f),
((.up 55 [56, 51, 23]), 0xe21bc3382f),
((.up 55 [56, 63, 39]), 0xfe1c43784f),
((.up 55 [56, 63, 23]), 0xfe1c43782f),
((.up 55 [56, 63, 119]), 0x1de1fc3886f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows18OK : C6Projection.checkRows cut rows18 = true := by decide +kernel
private def rows19 : List C6Projection.Row := [((.up 55 [56, 39, 23]), 0xe21bc2782f),
((.up 55 [56, 39, 119]), 0x1de1c43784f),
((.up 55 [56, 23, 119]), 0x1de1c43782f),
((.up 55 [53, 63, 39]), 0xfe1bc3584f),
((.up 55 [53, 63, 23]), 0xfe1bc3582f),
((.up 55 [53, 39, 23]), 0xde1ac2782f),
((.up 55 [51, 63, 39]), 0xfe1bc3384f),
((.up 55 [51, 63, 23]), 0xfe1bc3382f),
((.up 55 [51, 39, 23]), 0xde19c2782f),
((.up 55 [63, 39, 23]), 0xfe1bc2782f),
((.up 55 [63, 39, 119]), 0x1de1fc3784f),
((.up 55 [63, 23, 119]), 0x1de1fc3782f),
((.up 55 [39, 23, 119]), 0x1de1bc2782f),
((.low 55 [53, 51, 63, 39, 23, 119]), 0x2dc3b83f06f0d41982702e),
((.low 55 [56, 53, 51, 63, 23, 119]), 0x2dc3b83f0700de1a83302e),
((.cycle [55, 56, 63, 64]), 0x1021fc3886f),
((.cycle [55, 56, 119, 120]), 0x1e23bc3886f),
((.endpt 54 36), 0xb794b),
((.endpt 54 48), 0xb7963),
((.up 56 [55, 54, 52]), 0xe21bc36869),
((.up 56 [55, 54, 64]), 0x1021c43786d),
((.up 56 [55, 54, 120]), 0x1e21c43786d),
((.up 56 [55, 52, 64]), 0x1021c437869),
((.up 56 [55, 52, 120]), 0x1e21c437869),
((.up 56 [55, 64, 120]), 0x1e22043886f),
((.up 56 [54, 52, 64]), 0x1021c436869),
((.up 56 [54, 52, 120]), 0x1e21c436869),
((.up 56 [54, 64, 120]), 0x1e22043886d),
((.low 56 [54, 52, 64, 40, 24, 120]), 0x2e03c0400710d81a028030),
((.low 56 [55, 52, 64, 40, 24, 120]), 0x2e03c0400710dc1a028030),
((.low 56 [55, 54, 64, 40, 24, 120]), 0x2e03c0400710dc1b028030),
((.low 56 [55, 54, 52, 40, 24, 120]), 0x2e03c03886e0d81a028030)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows19OK : C6Projection.checkRows cut rows19 = true := by decide +kernel
private def rows20 : List C6Projection.Row := [((.low 56 [55, 54, 52, 64, 24, 120]), 0x2e03c0400710dc1b034030),
((.low 56 [55, 54, 52, 64, 40, 120]), 0x2e03c0400710dc1b034050),
((.low 56 [55, 54, 52, 64, 40, 24]), 0x2e02003886e0d81a028030),
((.endpt 55 1), 0xb8905),
((.endpt 55 2), 0xb8907),
((.endpt 55 7), 0xb8911),
((.endpt 55 13), 0xb891d),
((.endpt 55 14), 0xb891f),
((.endpt 55 19), 0xb8929),
((.endpt 55 21), 0xb892d),
((.endpt 55 22), 0xb892f),
((.endpt 55 25), 0xb8935),
((.endpt 55 26), 0xb8937),
((.endpt 55 31), 0xb8941),
((.endpt 55 35), 0xb8949),
((.endpt 55 37), 0xb894d),
((.endpt 55 38), 0xb894f),
((.endpt 55 41), 0xb8955),
((.endpt 55 42), 0xb8957),
((.endpt 55 47), 0xb8961),
((.endpt 55 49), 0xb8965),
((.up 57 [58, 59, 49]), 0xee1d439863),
((.up 57 [59, 61, 49]), 0xf61dc39863),
((.up 57 [59, 49, 41]), 0xee1cc31853),
((.up 57 [61, 49, 41]), 0xf61cc31853),
((.up 57 [61, 49, 25]), 0xf61cc31833),
((.low 57 [58, 59, 61, 41, 25, 121]), 0x2e43c83d0760e81cc29032),
((.endpt 56 35), 0xb9949),
((.endpt 56 47), 0xb9961),
((.up 58 [57, 60, 42]), 0x1e43a873),
((.up 58 [57, 60, 26]), 0xf21d439835),
((.up 58 [57, 62, 42]), 0x1f43a873)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows20OK : C6Projection.checkRows cut rows20 = true := by decide +kernel
private def rows21 : List C6Projection.Row := [((.up 58 [57, 42, 26]), 0x1d439835),
((.up 58 [60, 62, 42]), 0x1f43c875),
((.up 58 [60, 62, 26]), 0xfa1e43a835),
((.up 58 [60, 50, 42]), 0x1e43a865),
((.up 58 [60, 42, 26]), 0x1e43a835),
((.up 58 [60, 42, 122]), 0x3d43c875),
((.up 58 [62, 50, 42]), 0x1f43a865),
((.up 58 [62, 42, 26]), 0x1f43a835),
((.up 58 [62, 42, 122]), 0x3d43e875),
((.up 58 [42, 26, 122]), 0x3d43a835),
((.low 58 [57, 60, 62, 50, 26, 122]), 0x2e83d03e0780ea1c832034),
((.cycle [58, 60, 122, 124]), 0x1f23d43c875),
((.endpt 57 10), 0xba917),
((.endpt 57 53), 0xba96d),
((.up 59 [60, 57, 63]), 0xfe1e43b873),
((.up 59 [60, 57, 43]), 0xf21dc39857),
((.up 59 [60, 57, 27]), 0xf21dc39837),
((.up 59 [60, 63, 51]), 0xfe1e43b867),
((.up 59 [60, 63, 43]), 0xfe1e43b857),
((.up 59 [60, 63, 27]), 0xfe1e43b837),
((.up 59 [60, 63, 123]), 0x1ee1fc3c877),
((.up 59 [60, 51, 43]), 0xf21dc33857),
((.up 59 [60, 51, 27]), 0xf21dc33837),
((.up 59 [60, 43, 27]), 0xf21dc2b837),
((.up 59 [60, 43, 123]), 0x1ee1e43b857),
((.up 59 [60, 27, 123]), 0x1ee1e43b837),
((.up 59 [57, 63, 43]), 0xfe1dc39857),
((.up 59 [57, 63, 27]), 0xfe1dc39837),
((.up 59 [57, 43, 27]), 0xee1cc2b837),
((.up 59 [63, 51, 43]), 0xfe1dc33857),
((.up 59 [63, 51, 27]), 0xfe1dc33837),
((.up 59 [63, 43, 27]), 0xfe1dc2b837)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows21OK : C6Projection.checkRows cut rows21 = true := by decide +kernel
private def rows22 : List C6Projection.Row := [((.up 59 [63, 43, 123]), 0x1ee1fc3b857),
((.up 59 [63, 27, 123]), 0x1ee1fc3b837),
((.up 59 [43, 27, 123]), 0x1ee1dc2b837),
((.low 59 [57, 63, 51, 43, 27, 123]), 0x2ec3d83f0770e41982b036),
((.low 59 [60, 57, 63, 51, 27, 123]), 0x2ec3d83f0780ee1c833036),
((.endpt 58 0), 0xbb903),
((.endpt 58 9), 0xbb915),
((.endpt 58 48), 0xbb963),
((.endpt 58 54), 0xbb96f),
((.up 60 [59, 58, 28]), 0xf21dc3a839),
((.up 60 [59, 58, 124]), 0x1f21e43b875),
((.up 60 [59, 52, 28]), 0xf21dc34839),
((.up 60 [58, 52, 124]), 0x1f21e43a869),
((.up 60 [64, 52, 124]), 0x1f22043c869),
((.up 60 [52, 44, 124]), 0x1f21e434859),
((.up 60 [52, 28, 124]), 0x1f21e434839),
((.low 60 [58, 64, 52, 44, 28, 124]), 0x2f03e0400790e81a02c038),
((.low 60 [59, 64, 52, 44, 28, 124]), 0x2f03e0400790ec1a02c038),
((.low 60 [59, 58, 52, 44, 28, 124]), 0x2f03e03c8760e81a02c038),
((.low 60 [59, 58, 64, 44, 28, 124]), 0x2f03e0400790ec1d02c038),
((.low 60 [59, 58, 64, 52, 44, 124]), 0x2f03e0400790ec1d034058),
((.low 60 [59, 58, 64, 52, 44, 28]), 0x2f02003c8760e81a02c038),
((.endpt 59 11), 0xbc919),
((.endpt 59 19), 0xbc929),
((.endpt 59 21), 0xbc92d),
((.endpt 59 22), 0xbc92f),
((.endpt 59 31), 0xbc941),
((.endpt 59 35), 0xbc949),
((.endpt 59 37), 0xbc94d),
((.endpt 59 38), 0xbc94f),
((.endpt 59 41), 0xbc955),
((.endpt 59 42), 0xbc957)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows22OK : C6Projection.checkRows cut rows22 = true := by decide +kernel
private def rows23 : List C6Projection.Row := [((.endpt 59 47), 0xbc961),
((.endpt 59 55), 0xbc971),
((.up 61 [62, 63, 57]), 0xfe1f43d873),
((.up 61 [62, 63, 53]), 0xfe1f43d86b),
((.up 61 [62, 63, 45]), 0xfe1f43d85b),
((.up 61 [62, 63, 29]), 0xfe1f43d83b),
((.up 61 [62, 63, 125]), 0x1f61fc3e87b),
((.up 61 [62, 57, 125]), 0x1f61f43d873),
((.up 61 [62, 53, 125]), 0x1f61f43d86b),
((.up 61 [63, 53, 45]), 0xfe1ec3585b),
((.up 61 [63, 53, 29]), 0xfe1ec3583b),
((.up 61 [63, 45, 125]), 0x1f61fc3d85b),
((.low 61 [63, 57, 53, 45, 29, 125]), 0x2f43e83f07b0e41a82d03a),
((.low 61 [62, 63, 53, 45, 29, 125]), 0x2f43e83f07c0f61a82d03a),
((.cycle [61, 62, 63, 64]), 0x1021fc3e87b),
((.endpt 60 0), 0xbd903),
((.endpt 60 12), 0xbd91b),
((.up 62 [61, 58, 30]), 0xfa1ec3a83d),
((.up 62 [61, 54, 30]), 0xfa1ec3683d),
((.up 62 [61, 54, 126]), 0x1fa1f43d86d),
((.up 62 [54, 30, 126]), 0x1fa1f43683d),
((.low 62 [64, 58, 54, 46, 30, 126]), 0x2f83f04007d0e81b02e03c),
((.low 62 [61, 58, 54, 46, 30, 126]), 0x2f83f03e87a0e81b02e03c),
((.low 62 [61, 64, 54, 46, 30, 126]), 0x2f83f04007d0f41b02e03c),
((.low 62 [61, 64, 58, 46, 30, 126]), 0x2f83f04007d0f41d02e03c),
((.low 62 [61, 64, 58, 54, 30, 126]), 0x2f83f04007d0f41d03603c),
((.low 62 [61, 64, 58, 54, 46, 126]), 0x2f83f04007d0f41d03605c),
((.endpt 61 21), 0xbe92d),
((.endpt 61 22), 0xbe92f),
((.endpt 61 31), 0xbe941),
((.endpt 61 35), 0xbe949),
((.endpt 61 37), 0xbe94d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows23OK : C6Projection.checkRows cut rows23 = true := by decide +kernel
private def rows24 : List C6Projection.Row := [((.endpt 61 38), 0xbe94f),
((.endpt 61 42), 0xbe957),
((.endpt 61 47), 0xbe961),
((.endpt 61 55), 0xbe971),
((.endpt 61 59), 0xbe979),
((.up 63 [64, 61, 55]), 0x1021fc3d86f),
((.up 63 [61, 59, 55]), 0xfe1ec3b86f),
((.up 63 [61, 59, 31]), 0xfe1ec3b83f),
((.up 63 [61, 55, 31]), 0xfe1ec3783f),
((.up 63 [61, 55, 127]), 0x1fe1fc3d86f),
((.up 63 [61, 47, 31]), 0xfe1ec2f83f),
((.up 63 [61, 31, 127]), 0x1fe1fc3d83f),
((.up 63 [59, 55, 31]), 0xfe1dc3783f),
((.up 63 [59, 55, 127]), 0x1fe1fc3b86f),
((.up 63 [55, 31, 127]), 0x1fe1fc3783f),
((.low 63 [61, 59, 55, 47, 31, 127]), 0x2fc3f83f87a0ec1b82f03e),
((.low 63 [64, 59, 55, 47, 31, 127]), 0x2fc3f84007f0ec1b82f03e),
((.low 63 [64, 61, 55, 47, 31, 127]), 0x2fc3f84007f0f41b82f03e),
((.low 63 [64, 61, 59, 47, 31, 127]), 0x2fc3f84007f0f41d82f03e),
((.low 63 [64, 61, 59, 55, 31, 127]), 0x2fc3f84007f0f41d83703e),
((.low 63 [64, 61, 59, 55, 47, 127]), 0x2fc3f84007f0f41d83705e),
((.endpt 62 19), 0xbf929),
((.endpt 62 21), 0xbf92d),
((.endpt 62 22), 0xbf92f),
((.endpt 62 26), 0xbf937),
((.endpt 62 31), 0xbf941),
((.endpt 62 35), 0xbf949),
((.endpt 62 37), 0xbf94d),
((.endpt 62 38), 0xbf94f),
((.endpt 62 42), 0xbf957),
((.endpt 62 47), 0xbf961),
((.endpt 62 55), 0xbf971)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows24OK : C6Projection.checkRows cut rows24 = true := by decide +kernel
private def rows25 : List C6Projection.Row := [((.endpt 62 59), 0xbf979),
((.endpt 62 61), 0xbf97d),
((.up 64 [63, 62, 60]), 0x1021fc3e879),
((.up 64 [63, 62, 56]), 0x1021fc3e871),
((.up 64 [63, 62, 48]), 0x1021fc3e861),
((.up 64 [63, 62, 32]), 0x1021fc3e841),
((.up 64 [63, 60, 56]), 0x1021fc3c871),
((.up 64 [63, 60, 48]), 0x1021fc3c861),
((.up 64 [63, 60, 32]), 0x1021fc3c841),
((.up 64 [63, 56, 48]), 0x1021fc38861),
((.up 64 [63, 56, 32]), 0x1021fc38841),
((.up 64 [63, 48, 32]), 0x1021fc30841),
((.up 64 [62, 60, 56]), 0x1021f43c871),
((.up 64 [62, 60, 48]), 0x1021f43c861),
((.up 64 [62, 60, 32]), 0x1021f43c841),
((.up 64 [62, 56, 48]), 0x1021f438861),
((.up 64 [62, 56, 32]), 0x1021f438841),
((.up 64 [62, 48, 32]), 0x1021f430841),
((.up 64 [60, 56, 48]), 0x1021e438861),
((.up 64 [60, 56, 32]), 0x1021e438841),
((.up 64 [60, 48, 32]), 0x1021e430841),
((.up 64 [56, 48, 32]), 0x1021c430841),
((.low 64 [63, 62, 60, 56, 48, 128]), 0x3004004087e0f81e038060),
((.endpt 63 0), 0xc0903),
((.up 65 [66, 97, 1]), 0x21441803),
((.up 65 [67, 97, 1]), 0x21c41803),
((.up 68 [72, 76, 84]), 0x2a448889),
((.up 68 [72, 76, 100]), 0x32448889),
((.up 68 [72, 84, 100]), 0x1922a448889),
((.up 70 [72, 78, 86]), 0x15a2744888d),
((.up 70 [72, 78, 102]), 0x19a2744888d),
((.up 70 [72, 86, 102]), 0x19a2b44888d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows25OK : C6Projection.checkRows cut rows25 = true := by decide +kernel
private def rows26 : List C6Projection.Row := [((.low 70 [69, 66, 78, 86, 102, 6]), 0x3305609c11a2284200c),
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
((.up 72 [68, 88, 8]), 0x16224444811),
((.up 72 [68, 104, 8]), 0x1a224444811),
((.up 72 [80, 88, 8]), 0x16228448811),
((.up 72 [80, 104, 8]), 0x1a228448811),
((.up 72 [88, 104, 8]), 0x1a22c448811),
((.low 72 [71, 70, 68, 80, 88, 104]), 0x340580a012223846088),
((.up 73 [74, 77, 65]), 0x13625449883),
((.up 74 [76, 78, 90]), 0x2d44e895),
((.up 74 [76, 90, 106]), 0x3545a895),
((.up 74 [76, 90, 10]), 0x2d44a815),
((.low 74 [73, 78, 66, 90, 106, 10]), 0x3505a09c12a24842014),
((.cycle [74, 76, 106, 108]), 0x3646a895),
((.up 75 [76, 79, 91]), 0x2dc4f897),
((.up 75 [76, 79, 107]), 0x35c4f897),
((.up 75 [76, 91, 107]), 0x35c5b897),
((.up 75 [76, 91, 11]), 0x2dc4b817),
((.up 75 [76, 107, 11]), 0x35c4b817)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows26OK : C6Projection.checkRows cut rows26 = true := by decide +kernel
private def rows27 : List C6Projection.Row := [((.up 75 [79, 91, 107]), 0x1ae2dc4f897),
((.up 75 [91, 107, 11]), 0x1ae2dc4b817),
((.low 75 [73, 79, 67, 91, 107, 11]), 0x3585b09e12e24843016),
((.cycle [75, 76, 91, 92]), 0x2e45b897),
((.cycle [75, 76, 107, 108]), 0x3646b897),
((.up 76 [75, 74, 108]), 0x3644b895),
((.low 76 [74, 80, 68, 92, 108, 12]), 0x6c0b814025044018),
((.low 76 [75, 80, 68, 92, 108, 12]), 0x6c0b814025844018),
((.low 76 [75, 74, 68, 92, 108, 12]), 0x6c0b812c25044018),
((.low 76 [75, 74, 80, 92, 108, 12]), 0x6c0b81402584a018),
((.low 76 [75, 74, 80, 68, 108, 12]), 0x6c0a012c25044018),
((.low 76 [75, 74, 80, 68, 92, 12]), 0x5c0a012c25044018),
((.low 76 [75, 74, 80, 68, 92, 108]), 0x6c0b81402584a088),
((.cycle [76, 92, 108, 124]), 0x3e46c8b9),
((.up 77 [78, 79, 13]), 0x13e2744d81b),
((.up 77 [78, 93, 13]), 0x1762744d81b),
((.up 77 [78, 109, 13]), 0x1b62744d81b),
((.up 77 [79, 93, 13]), 0x17627c4d81b),
((.up 77 [93, 109, 13]), 0x1b62ec4d81b),
((.low 77 [78, 79, 73, 69, 93, 109]), 0x3685d09e13826c4908a),
((.up 78 [77, 74, 70]), 0x13a26c4a88d),
((.up 78 [77, 74, 94]), 0x17a2744d895),
((.up 78 [77, 74, 110]), 0x1ba2744d895),
((.up 78 [77, 70, 110]), 0x1ba2744d88d),
((.up 78 [77, 94, 110]), 0x1ba2f44e89b),
((.low 78 [80, 74, 70, 94, 110, 14]), 0x3705e0a013a2504601c),
((.up 79 [77, 75, 95]), 0x17e27c4d897),
((.up 79 [77, 75, 111]), 0x1be27c4d897),
((.up 79 [77, 71, 95]), 0x17e27c4d88f),
((.up 79 [77, 71, 111]), 0x1be27c4d88f),
((.up 79 [77, 95, 111]), 0x1be2fc4f89b),
((.low 79 [80, 75, 71, 95, 111, 15]), 0x3785f0a013e2584701e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows27OK : C6Projection.checkRows cut rows27 = true := by decide +kernel
private def rows28 : List C6Projection.Row := [((.up 80 [79, 76, 72]), 0x2844f891),
((.up 80 [79, 72, 112]), 0x1c22844f891),
((.up 80 [78, 76, 72]), 0x2844e891),
((.up 80 [78, 72, 112]), 0x1c22844e891),
((.up 80 [76, 72, 112]), 0x38450891),
((.up 81 [82, 65, 113]), 0x1c629451883),
((.up 82 [84, 86, 90]), 0x16a2b4548a5),
((.up 82 [84, 86, 18]), 0x15a2a452825),
((.up 82 [84, 90, 18]), 0x16a2a452825),
((.up 82 [86, 90, 18]), 0x16a2b452825),
((.low 82 [81, 86, 90, 66, 114, 18]), 0x3905a0ac14a28842024),
((.low 82 [81, 84, 90, 66, 114, 18]), 0x3905a0a814a28842024),
((.cycle [82, 86, 90, 94]), 0x17a2d4568a5),
((.up 83 [84, 87, 91]), 0x16e2bc548a7),
((.up 83 [84, 87, 19]), 0x15e2a453827),
((.up 83 [84, 91, 19]), 0x16e2a453827),
((.up 83 [87, 91, 19]), 0x16e2bc53827),
((.low 83 [81, 87, 91, 67, 115, 19]), 0x3985b0ae14e28843026),
((.low 83 [84, 81, 91, 67, 115, 19]), 0x3985b0a814e28843026),
((.low 83 [84, 81, 87, 67, 115, 19]), 0x398570a814e28843026),
((.cycle [83, 84, 91, 92]), 0x1722dc548a7),
((.up 84 [83, 82, 68]), 0x15229c52889),
((.up 84 [83, 82, 116]), 0x1d22a4538a5),
((.up 84 [83, 116, 20]), 0x1d22a453829),
((.low 84 [82, 88, 92, 68, 116, 20]), 0x3a05c0b015229044028),
((.low 84 [83, 88, 92, 68, 116, 20]), 0x3a05c0b015229844028),
((.low 84 [83, 82, 92, 68, 116, 20]), 0x3a05c0a914c29044028),
((.low 84 [83, 82, 88, 68, 116, 20]), 0x3a0580a914c29044028),
((.low 84 [83, 82, 88, 92, 68, 20]), 0x2e0580a914c29044028),
((.low 84 [83, 82, 88, 92, 68, 116]), 0x3a05c0b015229852088),
((.up 85 [86, 87, 93]), 0x1762bc568ab),
((.low 85 [87, 81, 93, 69, 117, 21]), 0x3a85d0ae1562884502a)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows28OK : C6Projection.checkRows cut rows28 = true := by decide +kernel
private def rows29 : List C6Projection.Row := [((.up 86 [85, 82, 118]), 0x1da2b4558a5),
((.up 86 [88, 118, 22]), 0x1da2c45682d),
((.up 86 [82, 118, 22]), 0x1da2b45282d),
((.low 86 [88, 82, 94, 70, 118, 22]), 0x3b05e0b015a2904602c),
((.low 86 [85, 82, 94, 70, 118, 22]), 0x3b05e0ad1542904602c),
((.low 86 [85, 88, 94, 70, 118, 22]), 0x3b05e0b015a2a84602c),
((.low 86 [85, 88, 82, 70, 118, 22]), 0x3b0580ad1542904602c),
((.low 86 [85, 88, 82, 94, 118, 22]), 0x3b05e0b015a2a85202c),
((.low 86 [85, 88, 82, 94, 70, 22]), 0x2f0580ad1542904602c),
((.up 87 [85, 83, 95]), 0x17e2bc558a7),
((.up 87 [85, 83, 119]), 0x1de2bc558a7),
((.up 87 [83, 71, 119]), 0x1de2bc5388f),
((.low 87 [88, 83, 95, 71, 119, 23]), 0x3b85f0b015e2984702e),
((.low 87 [88, 85, 95, 71, 119, 23]), 0x3b85f0b015e2a84702e),
((.low 87 [88, 85, 83, 71, 119, 23]), 0x3b8580af1542984702e),
((.low 87 [88, 85, 83, 95, 119, 23]), 0x3b85f0b015e2a85302e),
((.low 87 [88, 85, 83, 95, 71, 23]), 0x2f8580af1542984702e),
((.up 88 [87, 86, 72]), 0x1622bc56891),
((.up 88 [87, 84, 72]), 0x1622bc54891),
((.up 88 [87, 72, 120]), 0x1e22c457891),
((.up 88 [86, 84, 72]), 0x1622b454891),
((.up 88 [86, 72, 120]), 0x1e22c456891),
((.up 88 [84, 72, 120]), 0x1e22c454891),
((.up 89 [90, 91, 93]), 0x1762dc5a8b3),
((.low 89 [91, 93, 81, 73, 121, 25]), 0x3c85d0b616628849032),
((.low 89 [90, 91, 81, 73, 121, 25]), 0x3c85b0b416628849032),
((.cycle [89, 90, 91, 92]), 0x1722dc5a8b3),
((.up 90 [89, 82, 74]), 0x16a2cc52895),
((.up 90 [89, 74, 122]), 0x1ea2d459895),
((.up 90 [94, 82, 74]), 0x17a2d452895),
((.up 90 [94, 74, 122]), 0x1ea2f45a895),
((.up 90 [82, 74, 122]), 0x1ea2d452895)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows29OK : C6Projection.checkRows cut rows29 = true := by decide +kernel
private def rows30 : List C6Projection.Row := [((.low 90 [92, 94, 82, 74, 122, 26]), 0x3d05e0b816a2904a034),
((.low 90 [89, 94, 82, 74, 122, 26]), 0x3d05e0b51642904a034),
((.low 90 [89, 92, 82, 74, 122, 26]), 0x3d05c0b51642904a034),
((.low 90 [89, 92, 94, 74, 122, 26]), 0x3d05e0b816a2c84a034),
((.low 90 [89, 92, 94, 82, 122, 26]), 0x3d05e0b816a2c852034),
((.low 90 [89, 92, 94, 82, 74, 26]), 0x2f05c0b51642904a034),
((.cycle [90, 92, 122, 124]), 0x1f23d45c8b5),
((.cycle [90, 94, 122, 126]), 0x1fa3d45e8b5),
((.up 91 [89, 83, 75]), 0x16e2cc53897),
((.up 91 [95, 75, 27]), 0x17e2dc4b837),
((.up 91 [83, 75, 123]), 0x1ee2dc53897),
((.up 91 [83, 75, 27]), 0x16e29c4b837),
((.low 91 [92, 95, 83, 75, 123, 27]), 0x3d85f0b816e2984b036),
((.low 91 [92, 89, 83, 75, 123, 27]), 0x3d85c0b71642984b036),
((.low 91 [92, 89, 95, 75, 123, 27]), 0x3d85f0b816e2c84b036),
((.low 91 [92, 89, 95, 83, 123, 27]), 0x3d85f0b816e2c853036),
((.up 92 [91, 90, 84]), 0x1722dc5a8a9),
((.up 92 [91, 90, 76]), 0x2e45b8b5),
((.up 92 [91, 90, 124]), 0x1f22e45b8b5),
((.up 92 [91, 84, 76]), 0x2e45b8a9),
((.up 92 [91, 84, 124]), 0x1f22e45b8a9),
((.up 92 [91, 76, 124]), 0x3e45c8b7),
((.up 92 [90, 84, 76]), 0x2e45a8a9),
((.up 92 [90, 84, 124]), 0x1f22e45a8a9),
((.up 92 [90, 76, 124]), 0x3e45c8b5),
((.up 92 [84, 76, 124]), 0x3e45c8a9),
((.up 92 [84, 76, 28]), 0x2e454839),
((.up 92 [84, 124, 28]), 0x1f22e454839),
((.up 92 [76, 124, 28]), 0x3e45c839),
((.up 93 [94, 95, 77]), 0x17e2f45d89b),
((.up 93 [94, 85, 77]), 0x17a2ec5589b),
((.up 93 [95, 85, 77]), 0x17e2ec5589b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows30OK : C6Projection.checkRows cut rows30 = true := by decide +kernel
private def rows31 : List C6Projection.Row := [((.up 93 [95, 77, 125]), 0x1f62fc5d89b),
((.up 93 [89, 77, 125]), 0x1f62ec5989b),
((.up 93 [85, 77, 125]), 0x1f62ec5589b),
((.low 93 [94, 95, 89, 85, 125, 29]), 0x3e85f0bc1762c85503a),
((.up 94 [93, 90, 126]), 0x1fa2f45d8b5),
((.up 94 [93, 86, 126]), 0x1fa2f45d8ad),
((.up 94 [93, 126, 30]), 0x1fa2f45d83d),
((.up 94 [90, 86, 78]), 0x17a2d45689d),
((.up 94 [90, 86, 126]), 0x1fa2f45a8ad),
((.up 94 [90, 78, 126]), 0x1fa2f45a89d),
((.up 94 [90, 126, 30]), 0x1fa2f45a83d),
((.up 94 [86, 78, 126]), 0x1fa2f45689d),
((.up 94 [86, 126, 30]), 0x1fa2f45683d),
((.up 95 [93, 91, 127]), 0x1fe2fc5d8b7),
((.up 95 [93, 91, 31]), 0x17e2ec5b83f),
((.up 95 [93, 87, 127]), 0x1fe2fc5d8af),
((.up 95 [93, 127, 31]), 0x1fe2fc5d83f),
((.up 95 [91, 87, 127]), 0x1fe2fc5b8af),
((.up 95 [91, 87, 31]), 0x17e2dc5783f),
((.up 95 [91, 79, 127]), 0x1fe2fc5b89f),
((.up 95 [91, 127, 31]), 0x1fe2fc5b83f),
((.up 95 [87, 79, 127]), 0x1fe2fc5789f),
((.up 95 [87, 127, 31]), 0x1fe2fc5783f),
((.low 95 [96, 91, 87, 79, 127, 31]), 0x7f0bf16c2b84f03e),
((.low 95 [96, 93, 87, 79, 127, 31]), 0x7f0bf1742b84f03e),
((.low 95 [96, 93, 91, 79, 127, 31]), 0x7f0bf1742d84f03e),
((.up 97 [98, 113, 65]), 0x38c62883),
((.up 97 [99, 113, 65]), 0x38c63883),
((.up 97 [101, 113, 65]), 0x38c65883),
((.up 97 [105, 113, 65]), 0x38c69883),
((.up 97 [113, 65, 33]), 0x38c41843),
((.up 99 [100, 103, 107]), 0x1ae33c648c7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows31OK : C6Projection.checkRows cut rows31 = true := by decide +kernel
private def rows32 : List C6Projection.Row := [((.up 100 [104, 108, 36]), 0x1b234464849),
((.up 100 [104, 116, 36]), 0x1d234464849),
((.up 100 [108, 116, 36]), 0x1d236464849),
((.low 100 [99, 98, 108, 116, 68, 36]), 0x3a06c0c918c31044048),
((.low 100 [99, 98, 104, 116, 68, 36]), 0x3a0680c918c31044048),
((.low 100 [99, 98, 104, 108, 68, 36]), 0x360680c918c31044048),
((.low 100 [99, 98, 104, 108, 116, 36]), 0x3a06c0d019231862048),
((.low 100 [99, 98, 104, 108, 116, 68]), 0x3a06c0d019231862088),
((.cycle [100, 108, 116, 124]), 0x1f23a46c8c9),
((.up 102 [104, 110, 38]), 0x1ba3446684d),
((.up 102 [110, 118, 38]), 0x1da3746684d),
((.up 102 [110, 70, 38]), 0x1ba3344684d),
((.low 102 [104, 98, 110, 118, 70, 38]), 0x3b06e0d019a3104604c),
((.low 102 [101, 98, 110, 118, 70, 38]), 0x3b06e0cd1943104604c),
((.low 102 [101, 104, 98, 118, 70, 38]), 0x3b0680cd1943104604c),
((.low 102 [101, 104, 98, 110, 70, 38]), 0x370680cd1943104604c),
((.low 102 [101, 104, 98, 110, 118, 38]), 0x3b06e0d019a3286204c),
((.low 102 [101, 104, 98, 110, 118, 70]), 0x3b06e0d019a3286208c),
((.cycle [102, 110, 118, 126]), 0x1fa3b46e8cd),
((.up 103 [111, 119, 39]), 0x1de37c6784f),
((.low 103 [101, 99, 111, 119, 71, 39]), 0x3b86f0cf1943184704e),
((.low 103 [104, 99, 111, 119, 71, 39]), 0x3b86f0d019e3184704e),
((.low 103 [104, 101, 99, 119, 71, 39]), 0x3b8680cf1943184704e),
((.low 103 [104, 101, 99, 111, 71, 39]), 0x378680cf1943184704e),
((.low 103 [104, 101, 99, 111, 119, 39]), 0x3b86f0d019e3286304e),
((.low 103 [104, 101, 99, 111, 119, 71]), 0x3b86f0d019e3286308e),
((.up 104 [103, 102, 72]), 0x1a233c66891),
((.up 104 [103, 100, 72]), 0x1a233c64891),
((.up 104 [103, 112, 72]), 0x1c234467891),
((.up 104 [103, 120, 72]), 0x1e234467891),
((.up 104 [102, 100, 72]), 0x1a233464891),
((.up 104 [102, 112, 72]), 0x1c234466891)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows32OK : C6Projection.checkRows cut rows32 = true := by decide +kernel
private def rows33 : List C6Projection.Row := [((.up 104 [102, 120, 72]), 0x1e234466891),
((.up 104 [100, 112, 72]), 0x1c234464891),
((.up 104 [100, 120, 72]), 0x1e234464891),
((.up 104 [112, 120, 72]), 0x1e238468891),
((.low 104 [103, 102, 100, 112, 120, 40]), 0x3c0700d119c33064050),
((.up 106 [108, 110, 42]), 0x3746c8d5),
((.up 106 [110, 122, 42]), 0x3d46e8d5),
((.up 106 [110, 74, 42]), 0x3746a895),
((.up 106 [122, 74, 42]), 0x3d46a895),
((.cycle [106, 108, 122, 124]), 0x1f23d46c8d5),
((.up 107 [111, 123, 75]), 0x1ee37c6b897),
((.up 107 [111, 123, 43]), 0x1ee37c6b857),
((.up 107 [111, 75, 43]), 0x1be35c4b857),
((.low 107 [105, 111, 99, 123, 75, 43]), 0x3d86f0d71a43184b056),
((.low 107 [108, 105, 99, 123, 75, 43]), 0x3d86c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 75, 43]), 0x3786c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 123, 43]), 0x3d86f0d81ae34863056),
((.cycle [107, 111, 123, 127]), 0x1fe3dc6f8d7),
((.up 108 [107, 106, 76]), 0x3646b8d5),
((.up 108 [107, 112, 100]), 0x1c23646b8c9),
((.up 108 [107, 112, 124]), 0x1f23846c8d7),
((.up 108 [107, 112, 76]), 0x3846c8d7),
((.up 108 [107, 100, 124]), 0x1f23646b8c9),
((.up 108 [107, 100, 76]), 0x3646b8c9),
((.up 108 [107, 124, 76]), 0x3e46c8d7),
((.up 108 [107, 124, 44]), 0x1f23646b859),
((.up 108 [106, 112, 76]), 0x3846c8d5),
((.up 108 [106, 100, 76]), 0x3646a8c9),
((.up 108 [106, 124, 76]), 0x3e46c8d5),
((.up 108 [112, 100, 124]), 0x1f23846c8c9),
((.up 108 [112, 100, 76]), 0x3846c8c9),
((.up 108 [112, 124, 76]), 0x3e4708d9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows33OK : C6Projection.checkRows cut rows33 = true := by decide +kernel
private def rows34 : List C6Projection.Row := [((.up 108 [112, 124, 44]), 0x1f23846c859),
((.up 108 [100, 124, 76]), 0x3e46c8c9),
((.up 108 [100, 124, 44]), 0x1f236464859),
((.up 108 [100, 76, 44]), 0x36464859),
((.up 108 [124, 76, 44]), 0x3e46c859),
((.low 108 [107, 106, 112, 100, 124, 44]), 0x3e0700d91ac35064058),
((.up 109 [110, 111, 77]), 0x1be3746d89b),
((.up 109 [110, 125, 77]), 0x1f63746d89b),
((.up 109 [111, 125, 77]), 0x1f637c6d89b),
((.up 110 [109, 112, 102]), 0x1c23746d8cd),
((.up 110 [109, 112, 126]), 0x1fa3846e8db),
((.up 110 [109, 102, 126]), 0x1fa3746d8cd),
((.up 110 [112, 106, 102]), 0x1c23746a8cd),
((.up 110 [112, 106, 126]), 0x1fa3846e8d5),
((.up 110 [112, 102, 126]), 0x1fa3846e8cd),
((.up 110 [112, 102, 78]), 0x1c23746689d),
((.up 110 [112, 126, 78]), 0x1fa3846e89d),
((.up 110 [112, 126, 46]), 0x1fa3846e85d),
((.up 110 [102, 126, 78]), 0x1fa3746689d),
((.up 110 [102, 126, 46]), 0x1fa3746685d),
((.low 110 [112, 106, 102, 126, 78, 46]), 0x3f0700dd1a83304e05c),
((.low 110 [109, 106, 102, 126, 78, 46]), 0x3f06e8da1a83304e05c),
((.low 110 [109, 112, 106, 126, 78, 46]), 0x3f0700dd1b43504e05c),
((.low 110 [109, 112, 106, 102, 78, 46]), 0x3806e8da1a83304e05c),
((.low 110 [109, 112, 106, 102, 126, 46]), 0x3f0700dd1b43506605c),
((.cycle [110, 112, 126, 128]), 0x2023f4708dd),
((.up 111 [112, 109, 107]), 0x1c237c6d8d7),
((.up 111 [112, 109, 103]), 0x1c237c6d8cf),
((.up 111 [112, 109, 127]), 0x1fe3846f8db),
((.up 111 [112, 107, 103]), 0x1c237c6b8cf),
((.up 111 [112, 107, 127]), 0x1fe3846f8d7),
((.up 111 [112, 107, 79]), 0x1c237c6b89f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows34OK : C6Projection.checkRows cut rows34 = true := by decide +kernel
private def rows35 : List C6Projection.Row := [((.up 111 [112, 107, 47]), 0x1c237c6b85f),
((.up 111 [112, 103, 127]), 0x1fe3846f8cf),
((.up 111 [112, 103, 79]), 0x1c237c6789f),
((.up 111 [112, 103, 47]), 0x1c237c6785f),
((.up 111 [112, 127, 79]), 0x1fe3846f89f),
((.up 111 [112, 127, 47]), 0x1fe3846f85f),
((.up 111 [109, 107, 127]), 0x1fe37c6d8d7),
((.up 111 [109, 103, 127]), 0x1fe37c6d8cf),
((.up 111 [107, 103, 127]), 0x1fe37c6b8cf),
((.up 111 [107, 127, 79]), 0x1fe37c6b89f),
((.up 111 [107, 127, 47]), 0x1fe37c6b85f),
((.up 111 [103, 127, 79]), 0x1fe37c6789f),
((.up 111 [103, 127, 47]), 0x1fe37c6785f),
((.low 111 [109, 107, 103, 127, 79, 47]), 0x3f86f8da1ac3384f05e),
((.low 111 [112, 109, 107, 127, 79, 47]), 0x3f8700df1b43584f05e),
((.low 111 [112, 109, 107, 103, 79, 47]), 0x3806f8da1ac3384f05e),
((.up 112 [111, 110, 104]), 0x1c237c6e8d1),
((.up 112 [110, 108, 104]), 0x1c23746c8d1),
((.up 112 [108, 104, 48]), 0x1c236468861),
((.low 112 [110, 108, 104, 128, 80, 48]), 0x400708dc1b034050060),
((.low 112 [111, 108, 104, 128, 80, 48]), 0x400708de1b034050060),
((.low 112 [111, 110, 104, 128, 80, 48]), 0x400708de1b834050060),
((.low 112 [111, 110, 108, 128, 80, 48]), 0x400708de1b836050060),
((.low 112 [111, 110, 108, 104, 80, 48]), 0x3846f0dc1b034050060),
((.low 112 [111, 110, 108, 104, 128, 48]), 0x400708de1b836068060),
((.low 112 [111, 110, 108, 104, 128, 80]), 0x400708de1b8360680a0),
((.up 113 [114, 97, 49]), 0x39471863),
((.up 113 [115, 97, 49]), 0x39c71863),
((.up 113 [117, 97, 49]), 0x3ac71863),
((.up 113 [121, 97, 49]), 0x3cc71863),
((.up 115 [113, 123, 83]), 0x1ee39c718a7),
((.up 116 [120, 124, 100]), 0x1f23c4748c9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows35OK : C6Projection.checkRows cut rows35 = true := by decide +kernel
private def rows36 : List C6Projection.Row := [((.up 116 [120, 124, 84]), 0x1f23c4748a9),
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
((.up 117 [119, 113, 85]), 0x1de3ac718ab),
((.up 118 [120, 126, 102]), 0x1fa3c4768cd),
((.up 118 [120, 126, 86]), 0x1fa3c4768ad),
((.up 118 [120, 126, 54]), 0x1fa3c47686d),
((.up 118 [120, 102, 86]), 0x1e23b4668ad),
((.up 118 [120, 102, 54]), 0x1e23b46686d),
((.up 118 [114, 126, 86]), 0x1fa3b4728ad),
((.up 118 [126, 102, 86]), 0x1fa3b4668ad),
((.up 118 [126, 102, 54]), 0x1fa3b46686d),
((.up 118 [126, 86, 54]), 0x1fa3b45686d),
((.up 118 [102, 86, 54]), 0x1da3345686d),
((.low 118 [117, 114, 126, 102, 86, 54]), 0x3f0768ea1c83305606c),
((.low 118 [117, 120, 114, 102, 86, 54]), 0x3c0768ea1c83305606c),
((.low 118 [117, 120, 114, 126, 86, 54]), 0x3f0780ed1d43905606c),
((.cycle [118, 120, 126, 128]), 0x2023f4788ed),
((.up 119 [120, 127, 103]), 0x1fe3c4778cf),
((.up 119 [120, 127, 87]), 0x1fe3c4778af),
((.up 119 [120, 127, 55]), 0x1fe3c47786f),
((.up 119 [120, 103, 87]), 0x1e23bc678af),
((.up 119 [120, 103, 55]), 0x1e23bc6786f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows36OK : C6Projection.checkRows cut rows36 = true := by decide +kernel
private def rows37 : List C6Projection.Row := [((.up 119 [120, 87, 55]), 0x1e23bc5786f),
((.up 119 [127, 103, 87]), 0x1fe3bc678af),
((.up 119 [127, 103, 55]), 0x1fe3bc6786f),
((.up 119 [127, 87, 55]), 0x1fe3bc5786f),
((.low 119 [117, 115, 127, 103, 87, 55]), 0x3f8778ea1cc3385706e),
((.low 119 [120, 117, 115, 103, 87, 55]), 0x3c0778ea1cc3385706e),
((.low 119 [120, 117, 115, 127, 87, 55]), 0x3f8780ef1d43985706e),
((.low 119 [120, 117, 115, 127, 103, 55]), 0x3f8780ef1d43986706e),
((.cycle [119, 120, 127, 128]), 0x2023fc788ef),
((.up 120 [119, 118, 116]), 0x1e23bc768e9),
((.up 120 [119, 118, 88]), 0x1e23bc768b1),
((.up 120 [119, 118, 56]), 0x1e23bc76871),
((.up 120 [119, 116, 104]), 0x1e23bc748d1),
((.up 120 [119, 116, 88]), 0x1e23bc748b1),
((.up 120 [119, 116, 56]), 0x1e23bc74871),
((.up 120 [119, 104, 56]), 0x1e23bc68871),
((.up 120 [119, 88, 56]), 0x1e23bc58871),
((.up 120 [118, 116, 88]), 0x1e23b4748b1),
((.up 120 [118, 116, 56]), 0x1e23b474871),
((.up 120 [116, 128, 88]), 0x2023c4748b1),
((.up 120 [116, 128, 56]), 0x2023c474871),
((.up 120 [116, 104, 56]), 0x1e23a468871),
((.up 120 [116, 88, 56]), 0x1e23a458871),
((.up 120 [128, 104, 56]), 0x2023c468871),
((.low 120 [118, 116, 128, 104, 88, 56]), 0x400788ec1d034058070),
((.low 120 [119, 116, 128, 104, 88, 56]), 0x400788ee1d034058070),
((.low 120 [119, 118, 128, 104, 88, 56]), 0x400788ee1d834058070),
((.low 120 [119, 118, 116, 104, 88, 56]), 0x3c4770ec1d034058070),
((.low 120 [119, 118, 116, 128, 88, 56]), 0x400788ee1d83a058070),
((.low 120 [119, 118, 116, 128, 104, 56]), 0x400788ee1d83a068070),
((.low 120 [119, 118, 116, 128, 104, 88]), 0x400788ee1d83a0680b0),
((.up 121 [122, 113, 89]), 0x1ea3cc718b3)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows37OK : C6Projection.checkRows cut rows37 = true := by decide +kernel
private def rows38 : List C6Projection.Row := [((.up 122 [124, 126, 106]), 0x1fa3e47a8d5),
((.up 122 [124, 126, 90]), 0x1fa3e47a8b5),
((.up 122 [124, 126, 58]), 0x1fa3e47a875),
((.up 122 [124, 106, 90]), 0x1f23d46a8b5),
((.up 122 [126, 90, 58]), 0x1fa3d45a875),
((.low 122 [121, 126, 114, 106, 90, 58]), 0x3f07a8f21c83505a074),
((.low 122 [121, 124, 126, 114, 106, 58]), 0x3f07c0f51e43906a074),
((.cycle [122, 124, 126, 128]), 0x2023f47c8f5),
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
((.up 124 [123, 122, 92]), 0x1f23dc7a8b9),
((.up 124 [123, 128, 116]), 0x2023e47b8e9),
((.up 124 [123, 128, 108]), 0x2023e47b8d9),
((.up 124 [123, 116, 92]), 0x1f23dc748b9),
((.up 124 [123, 116, 60]), 0x1f23dc74879),
((.up 124 [123, 108, 60]), 0x1f23dc6c879),
((.up 124 [122, 128, 108]), 0x2023e47a8d9),
((.up 124 [122, 116, 92]), 0x1f23d4748b9),
((.up 124 [122, 116, 60]), 0x1f23d474879),
((.up 124 [122, 108, 92]), 0x1f23d46c8b9),
((.up 124 [122, 108, 60]), 0x1f23d46c879),
((.up 124 [116, 108, 92]), 0x1f23a46c8b9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows38OK : C6Projection.checkRows cut rows38 = true := by decide +kernel
private def rows39 : List C6Projection.Row := [((.low 124 [122, 128, 116, 108, 92, 60]), 0x4007c8f41d03605c078),
((.low 124 [123, 128, 116, 108, 92, 60]), 0x4007c8f61d03605c078),
((.low 124 [123, 122, 116, 108, 92, 60]), 0x3e47b0f41d03605c078),
((.low 124 [123, 122, 128, 108, 92, 60]), 0x4007c8f61e83605c078),
((.low 124 [123, 122, 128, 116, 92, 60]), 0x4007c8f61e83a05c078),
((.low 124 [123, 122, 128, 116, 108, 92]), 0x4007c8f61e83a06c0b8),
((.up 125 [126, 127, 109]), 0x1fe3f47d8db),
((.up 125 [126, 127, 93]), 0x1fe3f47d8bb),
((.up 125 [126, 127, 61]), 0x1fe3f47d87b),
((.up 125 [126, 93, 61]), 0x1fa3ec5d87b),
((.up 125 [127, 93, 61]), 0x1fe3ec5d87b),
((.low 125 [126, 127, 121, 117, 109, 61]), 0x3f87e0fb1e43a86d07a),
((.cycle [125, 126, 127, 128]), 0x2023fc7e8fb),
((.up 126 [125, 122, 110]), 0x1fa3ec7a8dd),
((.up 126 [125, 118, 110]), 0x1fa3ec768dd),
((.up 126 [125, 110, 94]), 0x1fa3ec6e8bd),
((.up 126 [125, 110, 62]), 0x1fa3ec6e87d),
((.up 126 [122, 118, 110]), 0x1fa3d4768dd),
((.up 126 [122, 110, 94]), 0x1fa3d46e8bd),
((.up 126 [122, 110, 62]), 0x1fa3d46e87d),
((.up 126 [118, 110, 62]), 0x1fa3b46e87d),
((.low 126 [128, 122, 118, 110, 94, 62]), 0x4007e8f41d83705e07c),
((.low 126 [125, 128, 118, 110, 94, 62]), 0x4007e8fa1d83705e07c),
((.low 126 [125, 128, 122, 110, 94, 62]), 0x4007e8fa1e83705e07c),
((.low 126 [125, 128, 122, 118, 94, 62]), 0x4007e8fa1e83b05e07c),
((.low 126 [125, 128, 122, 118, 110, 62]), 0x4007e8fa1e83b06e07c),
((.up 127 [125, 123, 111]), 0x1fe3ec7b8df),
((.up 127 [125, 119, 111]), 0x1fe3ec778df),
((.up 127 [123, 119, 111]), 0x1fe3dc778df),
((.up 127 [123, 111, 95]), 0x1fe3dc6f8bf),
((.up 127 [123, 111, 63]), 0x1fe3dc6f87f),
((.up 127 [119, 111, 95]), 0x1fe3bc6f8bf)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows39OK : C6Projection.checkRows cut rows39 = true := by decide +kernel
private def rows40 : List C6Projection.Row := [((.up 127 [119, 111, 63]), 0x1fe3bc6f87f),
((.up 127 [111, 95, 63]), 0x1fe37c5f87f),
((.low 127 [125, 123, 119, 111, 95, 63]), 0x3fc7d0f61dc3785f07e),
((.low 127 [128, 123, 119, 111, 95, 63]), 0x4007f8f61dc3785f07e),
((.low 127 [128, 125, 119, 111, 95, 63]), 0x4007f8fa1dc3785f07e),
((.low 127 [128, 125, 123, 111, 95, 63]), 0x4007f8fa1ec3785f07e),
((.low 127 [128, 125, 123, 119, 95, 63]), 0x4007f8fa1ec3b85f07e),
((.low 127 [128, 125, 123, 119, 111, 63]), 0x4007f8fa1ec3b86f07e),
((.up 128 [127, 126, 124]), 0x2023fc7e8f9),
((.up 128 [127, 126, 120]), 0x2023fc7e8f1),
((.up 128 [127, 126, 112]), 0x2023fc7e8e1),
((.up 128 [127, 124, 120]), 0x2023fc7c8f1),
((.up 128 [127, 124, 112]), 0x2023fc7c8e1),
((.up 128 [127, 124, 64]), 0x2023fc7c881),
((.up 128 [127, 120, 112]), 0x2023fc788e1),
((.up 128 [126, 124, 120]), 0x2023f47c8f1),
((.up 128 [126, 124, 112]), 0x2023f47c8e1),
((.up 128 [126, 120, 112]), 0x2023f4788e1),
((.up 128 [124, 120, 112]), 0x2023e4788e1),
((.low 128 [127, 126, 124, 112, 96, 64]), 0x808fe1f83e070080),
((.low 128 [127, 126, 124, 120, 96, 64]), 0x808fe1f83e078080),
((.extra 9 [10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d51a834c690cc196),
((.dbl 10 0), 0xcb816),
((.dbl 11 0), 0xcc818),
((.dbl 17 0), 0xd2824),
((.dbl 18 1), 0xd38a6),
((.dbl 19 1), 0xd48a8),
((.dbl 20 1), 0xd58aa),
((.dbl 21 1), 0xd68ac),
((.dbl 22 1), 0xd78ae),
((.dbl 24 1), 0xd98b2),
((.dbl 25 0), 0xda834)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows40OK : C6Projection.checkRows cut rows40 = true := by decide +kernel
private def rows41 : List C6Projection.Row := [((.dbl 26 0), 0xdb836),
((.dbl 27 1), 0xdc8b8),
((.dbl 29 0), 0xde83c),
((.dbl 30 0), 0xdf83e),
((.dbl 31 1), 0x1c1),
((.dbl 33 1), 0xe28c4),
((.dbl 34 1), 0xe38c6),
((.dbl 35 1), 0xe48c8),
((.dbl 36 1), 0xe58ca),
((.dbl 37 0), 0xe684c),
((.dbl 38 0), 0xe784e),
((.dbl 40 1), 0xe98d2),
((.dbl 41 1), 0xea8d4),
((.dbl 42 1), 0xeb8d6),
((.dbl 43 1), 0xec8d8),
((.dbl 45 0), 0xee85c),
((.dbl 46 0), 0xef85e),
((.dbl 47 0), 0xf0860),
((.dbl 51 0), 0xf4868),
((.dbl 53 1), 0xf68ec),
((.dbl 54 0), 0xf786e),
((.dbl 55 0), 0xf8870),
((.dbl 57 0), 0xfa874),
((.dbl 58 1), 0xfb8f6),
((.dbl 59 0), 0xfc878),
((.dbl 60 0), 0xfd87a),
((.dbl 60 1), 0xfd8fa),
((.dbl 61 1), 0xfe8fc),
((.dbl 62 1), 0xff8fe),
((.dbl 63 1), 0x100900),
((.nth 9 35 59), 0x7c8c912a1e424815),
((.nth 9 37 47), 0x708cd12a18426815)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows41OK : C6Projection.checkRows cut rows41 = true := by decide +kernel
private def rows42 : List C6Projection.Row := [((.nth 9 47 59), 0x7c8e112a1e430815),
((.nth 11 19 55), 0xf11521c414819),
((.nth 11 35 41), 0x1aa32424819),
((.nth 11 35 47), 0xe119218424819),
((.nth 11 35 55), 0xf11921c424819),
((.nth 11 47 55), 0xf11c21c430819),
((.nth 11 55 59), 0xf91e21e438819),
((.nth 11 55 60), 0xfb1e21ec38819),
((.nth 11 55 61), 0xfd1e21f438819),
((.nth 18 35 55), 0x788c914e1c424827),
((.nth 18 37 55), 0x788cd14e1c426827),
((.nth 19 26 55), 0x788b71521c41b829),
((.nth 19 29 59), 0x7c8bd1521e41e829),
((.nth 19 30 59), 0x7c8bf1521e41f829),
((.nth 19 35 47), 0x708c915218424829),
((.nth 19 35 55), 0x788c91521c424829),
((.nth 19 37 55), 0x788cd1521c426829),
((.nth 19 41 55), 0xf11aa2a438829),
((.nth 19 42 55), 0x788d71521c42b829),
((.nth 19 45 55), 0x788dd1521c42e829),
((.nth 19 47 58), 0x7b8e11521dc30829),
((.nth 19 55 59), 0x7c8f11521e438829),
((.nth 19 59 61), 0x7e8f91521f43c829),
((.nth 21 35 59), 0x7c8c915a1e42482d),
((.nth 22 55 60), 0x7d8f115e1ec3882f),
((.nth 26 55 60), 0x7d8f116e1ec38837),
((.nth 29 35 47), 0x708c917a1842483d),
((.nth 29 47 59), 0x7c8e117a1e43083d),
((.nth 35 37 47), 0x708cd19218426849),
((.nth 35 38 47), 0x708cf19218427849),
((.nth 35 38 55), 0x788cf1921c427849),
((.nth 35 41 47), 0xe11aa32430849)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows42OK : C6Projection.checkRows cut rows42 = true := by decide +kernel
private def rows43 : List C6Projection.Row := [((.nth 35 41 59), 0xf91aa3243c849),
((.nth 35 42 47), 0x708d71921842b849),
((.nth 35 45 55), 0x788dd1921c42e849),
((.nth 35 46 55), 0x788df1921c42f849),
((.nth 35 47 55), 0x788e11921c430849),
((.nth 35 47 59), 0x7c8e11921e430849),
((.nth 35 47 60), 0x7d8e11921ec30849),
((.nth 35 55 59), 0x7c8f11921e438849),
((.nth 35 55 61), 0x7e8f11921f438849),
((.nth 37 41 55), 0xf11aa3343884d),
((.nth 37 47 55), 0x788e119a1c43084d),
((.nth 37 55 61), 0x7e8f119a1f43884d),
((.nth 38 42 55), 0x788d719e1c42b84f),
((.nth 38 55 61), 0x7e8f119e1f43884f),
((.nth 41 47 55), 0xf11c235438861),
((.nth 41 55 59), 0xf91e23543c871),
((.nth 41 55 61), 0xfd1e23543e871),
((.nth 42 55 61), 0x7e8f11ae1f438857),
((.nth 45 55 59), 0x7c8f11ba1e43885d),
((.nth 46 47 55), 0x788e11be1c43085f),
((.nth 47 53 59), 0x7c8ed1c21e436861),
((.nth 47 55 57), 0x7a8f11c21d438861),
((.nth 47 55 59), 0x7c8f11c21e438861),
((.nth 47 55 62), 0x7f8f11c21fc38861),
((.nth 47 59 61), 0x7e8f91c21f43c861),
((.nth 47 59 62), 0x7f8f91c21fc3c861),
((.nth 55 58 61), 0x7e8f71e21f43b871),
((.nth 55 59 60), 0x7d8f91e21ec3c871),
((.nth 55 59 62), 0x7f8f91e21fc3c871),
((.pair 4 0 32 1), 0xb),
((.pair 4 1 32 1), 0x8b),
((.pair 8 0 32 1), 0x13)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows43OK : C6Projection.checkRows cut rows43 = true := by decide +kernel
private def rows44 : List C6Projection.Row := [((.pair 8 1 32 1), 0x93),
((.pair 16 0 32 1), 0x23),
((.pair 16 1 32 1), 0xa3),
((.pair 19 0 32 1), 0x54028),
((.pair 19 0 35 0), 0x1902a024028),
((.pair 19 0 59 0), 0x1f02a03c028),
((.pair 21 0 32 1), 0x5602c),
((.pair 21 0 37 0), 0x1982b02602c),
((.pair 21 0 55 0), 0x1e02b03802c),
((.pair 22 0 32 1), 0x5702e),
((.pair 25 0 26 0), 0x16c2d01b034),
((.pair 25 0 32 1), 0x5a034),
((.pair 26 0 32 1), 0x5b036),
((.pair 31 0 32 1), 0x40),
((.pair 32 1 35 0), 0x64048),
((.pair 32 1 37 0), 0x6604c),
((.pair 32 1 38 0), 0x6704e),
((.pair 32 1 42 0), 0x6b056),
((.pair 32 1 47 0), 0x70060),
((.pair 32 1 55 0), 0x78070),
((.pair 32 1 59 0), 0x7c078),
((.pair 32 1 61 0), 0x7e07c),
((.pair 32 1 62 0), 0x7f07e),
((.pair 35 0 42 0), 0x1ac3202b048),
((.pair 35 0 59 0), 0x1f03203c048),
((.pair 37 0 55 0), 0x1e03303804c),
((.pair 38 0 42 0), 0x1ac3382b04e),
((.pair 38 0 62 0), 0x1fc3383f04e),
((.hole 3), 0x82044008),
((.firstc false 1 3), 0x155209),
((.hole 5), 0x8304600c),
((.stayc false 2 1), 0x15f2ab)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows44OK : C6Projection.checkRows cut rows44 = true := by decide +kernel
private def rows45 : List C6Projection.Row := [((.firstc false 2 5), 0x15f20d),
((.incc false 2 2 5), 0xb0155a0d),
((.hole 6), 0x8384700e),
((.stayc false 3 1), 0x1692bf),
((.stayc false 3 2), 0x16a2c1),
((.incc false 3 2 6), 0xb515fa0f),
((.stayc false 4 1), 0x1732d3),
((.stayc false 4 2), 0x1742d5),
((.stayc false 5 1), 0x17d2e7),
((.stayc false 5 2), 0x17e2e9),
((.stayc false 6 1), 0x1872fb),
((.stayc false 6 2), 0x1882fd),
((.hole 15), 0x88050020),
((.firstc false 7 15), 0x191221),
((.incc false 7 2 15), 0xc9187a21),
((.incc false 7 3 15), 0xc9988a21),
((.stayc false 8 1), 0x19b323),
((.stayc false 8 2), 0x19c325),
((.stayc false 8 3), 0x19d327),
((.stayc false 9 1), 0x1a5337),
((.stayc false 9 2), 0x1a6339),
((.stayc false 9 3), 0x1a733b),
((.stayc false 10 1), 0x1af34b),
((.stayc false 10 2), 0x1b034d),
((.stayc false 10 3), 0x1b134f),
((.hole 23), 0x8c058030),
((.incc false 11 2 23), 0xdd1afa31),
((.incc false 11 3 23), 0xdd9b0a31),
((.incc false 11 4 23), 0xde1b1a31),
((.hole 24), 0x8c859032),
((.stayc false 12 2), 0x1c4375),
((.stayc false 12 3), 0x1c5377)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows45OK : C6Projection.checkRows cut rows45 = true := by decide +kernel
private def rows46 : List C6Projection.Row := [((.stayc false 12 4), 0x1c6379),
((.incc false 12 4 24), 0xe31bba33),
((.incc false 12 5 24), 0xe39bca33),
((.hole 27), 0x8e05c038),
((.incc false 13 3 27), 0xe79c4a39),
((.stayc false 13 4), 0x1d038d),
((.incc false 13 4 27), 0xe81c5a39),
((.stayc false 13 5), 0x1d138f),
((.incc false 13 5 27), 0xe89c6a39),
((.stayc false 14 3), 0x1d939f),
((.stayc false 14 4), 0x1da3a1),
((.stayc false 14 5), 0x1db3a3),
((.hole 30), 0x8f85f03e),
((.stayc false 15 3), 0x1e33b3),
((.stayc false 15 4), 0x1e43b5),
((.stayc false 15 5), 0x1e53b7),
((.incc false 15 5 30), 0xf29daa3f),
((.hole 33), 0x91062044),
((.incc false 16 4 33), 0xf71e3a45),
((.incc false 16 5 33), 0xf79e4a45),
((.incc false 16 6 33), 0xf81e5a45),
((.hole 34), 0x91863046),
((.stayc false 17 5), 0x1f93df),
((.incc false 17 5 34), 0xfc9eea47),
((.stayc false 17 6), 0x1fa3e1),
((.incc false 17 7 34), 0xfd9f0a47),
((.hole 36), 0x9286504a),
((.stayc false 18 5), 0x2033f3),
((.stayc false 18 6), 0x2043f5),
((.incc false 18 6 36), 0x1021f9a4b),
((.stayc false 18 7), 0x2053f7),
((.incc false 18 7 36), 0x1029faa4b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows46OK : C6Projection.checkRows cut rows46 = true := by decide +kernel
private def rows47 : List C6Projection.Row := [((.hole 39), 0x94068050),
((.incc false 19 6 39), 0x107203a51),
((.stayc false 19 7), 0x20f40b),
((.incc false 19 7 39), 0x107a04a51),
((.incc false 19 8 39), 0x108205a51),
((.hole 40), 0x94869052),
((.stayc false 20 6), 0x21841d),
((.stayc false 20 7), 0x21941f),
((.incc false 20 7 40), 0x10ca0ea53),
((.stayc false 20 8), 0x21a421),
((.incc false 20 8 40), 0x10d20fa53),
((.hole 43), 0x9606c058),
((.incc false 21 7 43), 0x111a18a59),
((.incc false 21 8 43), 0x112219a59),
((.incc false 21 9 43), 0x112a1aa59),
((.hole 45), 0x9706e05c),
((.stayc false 22 7), 0x22d447),
((.stayc false 22 8), 0x22e449),
((.stayc false 22 9), 0x22f44b),
((.incc false 22 9 45), 0x117a24a5d),
((.stayc false 23 7), 0x23745b),
((.stayc false 23 8), 0x23845d),
((.stayc false 23 9), 0x23945f),
((.stayc false 24 7), 0x24146f),
((.stayc false 24 8), 0x242471),
((.stayc false 24 9), 0x243473),
((.hole 51), 0x9a074068),
((.stayc false 25 7), 0x24b483),
((.stayc false 25 8), 0x24c485),
((.incc false 25 8 51), 0x126241a69),
((.stayc false 25 9), 0x24d487),
((.incc false 25 9 51), 0x126a42a69)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows47OK : C6Projection.checkRows cut rows47 = true := by decide +kernel
private def rows48 : List C6Projection.Row := [((.stayc false 26 7), 0x255497),
((.stayc false 26 8), 0x256499),
((.stayc false 26 9), 0x25749b),
((.stayc false 27 7), 0x25f4ab),
((.stayc false 27 8), 0x2604ad),
((.stayc false 27 9), 0x2614af),
((.stayc false 28 7), 0x2694bf),
((.stayc false 28 8), 0x26a4c1),
((.stayc false 28 9), 0x26b4c3),
((.hole 58), 0x9d87b076),
((.stayc false 29 8), 0x2744d5),
((.incc false 29 8 58), 0x13a269a77),
((.stayc false 29 9), 0x2754d7),
((.hole 60), 0x9e87d07a),
((.stayc false 30 9), 0x27f4eb),
((.incc false 30 9 60), 0x13fa74a7b),
((.hole 63), 0xa0080080),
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
((.incc true 4 3 8), 0x15fab4a13)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows48OK : C6Projection.checkRows cut rows48 = true := by decide +kernel
private def rows49 : List C6Projection.Row := [((.incc true 4 4 8), 0x1602b5a13),
((.stayc true 5 3), 0x2c957f),
((.stayc true 5 4), 0x2ca581),
((.hole 13), 0x8704e01c),
((.stayc true 6 3), 0x2d3593),
((.stayc true 6 4), 0x2d4595),
((.incc true 6 4 13), 0x16a2c9a1d),
((.incc true 6 5 13), 0x16aacaa1d),
((.hole 14), 0x8784f01e),
((.stayc true 7 3), 0x2dd5a7),
((.stayc true 7 4), 0x2de5a9),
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
((.stayc true 11 7), 0x3095ff)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows49OK : C6Projection.checkRows cut rows49 = true := by decide +kernel
private def rows50 : List C6Projection.Row := [((.stayc true 12 4), 0x31060d),
((.stayc true 12 5), 0x31160f),
((.stayc true 12 6), 0x312611),
((.stayc true 12 7), 0x313613),
((.stayc true 13 4), 0x31a621),
((.stayc true 13 5), 0x31b623),
((.stayc true 13 6), 0x31c625),
((.stayc true 13 7), 0x31d627),
((.hole 28), 0x8e85d03a),
((.stayc true 14 5), 0x325637),
((.incc true 14 5 28), 0x192b1aa3b),
((.stayc true 14 6), 0x326639),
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
((.stayc true 20 6), 0x3626b1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows50OK : C6Projection.checkRows cut rows50 = true := by decide +kernel
private def rows51 : List C6Projection.Row := [((.stayc true 20 7), 0x3636b3),
((.stayc true 21 5), 0x36b6c3),
((.stayc true 21 6), 0x36c6c5),
((.stayc true 21 7), 0x36d6c7),
((.hole 44), 0x9686d05a),
((.stayc true 22 6), 0x3766d9),
((.incc true 22 6 44), 0x1bb36ba5b),
((.stayc true 22 7), 0x3776db),
((.incc true 22 7 44), 0x1bbb6ca5b),
((.stayc true 23 6), 0x3806ed),
((.stayc true 23 7), 0x3816ef),
((.hole 49), 0x99072064),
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z w d h
  obtain ⟨w',d',hs,hc,sub⟩ := C6Projection.sheetZ z w d h
  dsimp only
  intro h42 h96 h76 h97
  have m42 : Higher.Six.model (C6Projection.ofZ z) d' w' 42 = true := (C6Projection.modelSeenZ z d' w' 42 (by decide)).mpr h42
  have m96 : Higher.Six.model (C6Projection.ofZ z) d' w' 96 = false := Bool.eq_false_iff.mpr (fun e => h96 ((C6Projection.modelSeenZ z d' w' 96 (by decide)).mp e))
  have m76 : Higher.Six.model (C6Projection.ofZ z) d' w' 76 = true := (C6Projection.modelSeenZ z d' w' 76 (by decide)).mpr h76
  have m97 : Higher.Six.model (C6Projection.ofZ z) d' w' 97 = true := (C6Projection.modelSeenZ z d' w' 97 (by decide)).mpr h97
  apply Case0.close hs hc sub
  intro k hk
  change (0x9000000000200000000000000002000000000000000000000 : Nat).testBit k = true at hk
  rw [show (0x9000000000200000000000000002000000000000000000000 : Nat) = (2^85) ||| ((2^192) ||| ((2^153) ||| ((2^195)))) by decide +kernel] at hk
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
  rcases hk with rfl|rfl|rfl|rfl <;> simp [m42,m96,m76,m97]
