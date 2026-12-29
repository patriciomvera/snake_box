import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^1004-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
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
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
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
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  stepTok depth mask st (w >>> 17)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 131071)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 17) &&& 131071)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 17) >>> 17) &&& 131071)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 17) >>> 17) >>> 17)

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


-- Existing packedGroup decoder, adjusted from 60-bit words to 68-bit words, no change to Prog.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 295147905179352825855
    .w4 (x &&& mask) ((x >>> 68) &&& mask)
      ((x >>> 136) &&& mask) (x >>> 204)
  | d + 1, x =>
    let n := 272 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Replay.Sat f m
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

def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 128 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 128 v)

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
namespace C6SharedPacket
open Replay ReplayFast
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xc5caf70c603200e28b4f2d641ef07b81eb07a8b482a6468119e066e2458914189862518f463c18fc63e6e742e90ba82fd0bc438321dc1e407881df218085f07641d821701d703b00e01f8c0de03747dd036c21b087822408e837a13a44ed06e84e813944e413701b406c41af0e301a2 else 0x7e81f807d911f43c810c43dc10b0428108041d0e56f41bc46ed5ba2283ca1035aca2b2860ff12748d1a3488ff62754d28349c9d13c38f05274cd193e58d213be4f7a2fc892d255cbed24b0954254cbe524a49522f91bc36e85bc16ec9b9f34a44a0128c4b812ac5092d75bb16e78311) else (if page < 3 then 0x4e7c7671d8475e1cc472f1cb91ef4b8874b1d292e01c7d1dd47707561d553431c9d1e947a07494b712db4765c056fcdbd36e9534544404be132451c14685196fedbf26f19bb76e9044c119445843cdbad4945250493524c6fc5bc56e8c3460d7c35748311f143bd12a07f41fc44c01fb else 0x29f4a7829d4aa04e10aa62a9537e4d5144e276934a4d2544b52a9353275d35051313484d392f426993fc26912e752389aa4bcc9a54bb93f24b912e351d92ed519c8a025ac97d25f096a481c97525d13e747d897a51211ff25cd3e047d53df704dbc86ee9ba7210c84421190fb43e53a5)) else (if page < 6 then (if page < 5 then 0x5068f315154f223c84f2c514dc1c599565f383d4037079c197039c097001bf66f59bca6ef1ba93684db93694db436a138c4e1d3864e2557455d8d40353535c34fd5b2353135b4d695873184c2b30a8c5a488cc5631555563160c575585c187035c086ffdbf56f55bc96eedba84db0a7f else 0x427953758b90894259533427d53858c10a454f16365b4dc277091c216fe5bcd6eb14a03f6cfda3f5cfff400d4ae40010044019c25708dc20706dc10702dbf86f31bab3ee0fb63e30f9c3e6d4797089c016fddbcb6ea8f543d60f5c3d64f6f3dc94633ddd4665614f7451955823dd5584) else (if page < 7 then 0x64559a7647191b65dd97664588e2238c8f023a1943220184c220c8826581849612195d6571847205c8125fe59465fdd86617685db17787811e0191d1ded8eb1df877d63f477a149c5231489842149852563f98fb148183d60f183b60c182f42090a254e908558d509054b90874251532 else (if page < 8 then 0x671100c4039a4a403da4c402da4d4035a8566b1a496a0cf7c661198a3e01a236625a226a099883b6196b659d96a3378cfc3380ceb6429907684990661f0b9a2e6cb9d3200b6f2db4b722db1857682d85668299c52a10a872a18ab12ab991e2ac0aaf65fd918645d998646991965cd972 else 0x6b99b164c993344cbd3634d9990e6435adf644590c6b79add643d8e74ab12bd4ac92fe49992656be988047291ad46b91af46d51b148c524048fd23948f1ac3450d860450585f451585e6b711446175ad96b61ac6602d107602910c6025acc442d8086b21ac766f506c418905e42990a7)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x6d45b19520d99f6c2d49f668d49b6679b0e5275b396c2949a6c35b386d3db0c6cdd98e51ad9946635af36bc19906bc99926bc598f6cd9aee656543e50d543a65b997065b53d94f493d165559586551b2f4de539064b538e4e4d9274e499266bb5b096491ae86b9d9256ba9ae964a1b06 else 0x6a1d67e6a21a8a6a39b456dd5a8c6d0db8e5959b3a6cf1b6d6ceda5d588961a587164356ed5be694d5bc695da526961b216951b1d6dc9b1f6df9a2868b1af86bd5af7670952a5461521547551a551154167215426719543671d9c96c994b752d5b3f52e99b652d99b16c6d4b86d01b17) else (if page < 12 then 0x143450013e57b45ed9ab15ee5ab46d81ab26ad5ab76d8db886ad9ab86d91b896e597a45e8179e5e7579c5e69aa96aadb5d6ab5b5e6e15a9d5d8975f5d79aa06a91b595b996ef5bc56f46d51b816e41a8f5b3d6c95b116c75b196d85b656dd5b716df5b896da5b796e05b6d6e15b8db94 else 0x30c8c2f306cc143040c0d3028c032ffcbeb2dacb672d90a9f2a2c9812600963250c93021f487b21e886f20107f21dd47741dc476f1db076a1d4c7521d087401cfc73b1ca07261c687191c5c7161c5470f1c307081b486d01b086b91ac86931a4863b18d861c18646181478518145c516)) else (if page < 15 then (if page < 14 then 0x3804e5337e8df437a8ca32dd0e4e2b8889238f8e3a0fcd62f56d552f52cd4b152492fb4bd5261497525c496122948a1227489921b4869219486121748551fc47a91e247811ce44fd13c4411102428109d4255092423508641fd07541d10724008ffe3ff4c7231acc683148c4e312cc3f else 0x1a68bbd343c6ca3438bb35670fce370c4863f304832c7047e2c64dc1326047f324cb163264c8a2c740f913cc864273c9cd1fa047c51ecf9d121c47d02ec47802e01f0078c1dd06ec1b706d41a3068419f066c0e603840ae02941160191c4b711ce2e38ace293870e163850e113834e0b) else (if page < 16 then 0x68e1a3768d9805680980266c1904659596464019a86699901658d950666594e62819b566b99a266597f45fc98ec63a97f0616984d612d843610583e60d583460c582e60117fd5fed7f15fa97e75ef57ce378564e4be92f95661558497d651496d2593f149a23e50ddb1bd8dbd1bd4bbe else (if page < 17 then 0x33d032a4b4db8f6cc9b8b6c49b0f6c45b836da9b106df5b7c6dfda176869ae46b8db6e6819ad66dadb6867a1b746dc5b696d99b316bf9b526c01aff6d39a9e6671a966a55a6a6a61923697d922687d9206879a466485a4563d9aa363c9a0763bda0569818f16979a0469058f068f5a03 else 0x4b390685af18b951f42a71f00faa5d5d1ec622150c334848508f0847134133e4ab92b909f8c5c295188711bc5e958ac46967b97923f9179311b045e6754ce9179c49d088c4c646d84cf62144615ddd8a56224d94299c9110c858a76291a2d36bd6ce29c0fd662e951729e4a301965613))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x700b951c8560b13b104d472d189470119153ed05454a15fa50ecb8946f0dab257c5df58a06e818c9c450a0562353a4f9e58448e93eed2bb10d924243490642e891bb5a7d4f265f507b62bd6291418b90178588a45ed758629906b5da151c471c24029250550bfcda360545e04184fc9 else 0x33848c117e48e662611a322d433067a575a46d0e0c418c3d22b3cace2b1cac42b0c43110d042105841520554154054c15f01b807801d007101f807001bc07a26f0adb01081275538e5639550bb42e547351d1c487119c4370f1c3b4e582b017c41bf607111132742671f24b1a111c88d) else (if page < 21 then 0x27fd43f62651a1461057c143049a124561029a85f76078a145c6ca5f2930a6058785ca5f4518d23148c465684c22934dbe586ca6129015a4296542868c5432152d82060691812990a5b41805d267f44ac67a857a15e542e5a68d6a67ac5a916a19e134792f05f3d9ec57d48f965f12eb else 0x367d06722ed2cd4dc8ce246588ac19f825e29d8fca278862814c5480520506914c8d005ac4dfb5e892bf57c85f84d3057d236919746505aa67bcedb582519314dc8c00cd92a852316185f911a54631604416c8c958915e715e0d6910acb47114981b03f4def12d0450115903f62c58aa)) else (if page < 24 then (if page < 23 then 0x50e53552ea8fd0470c680584890322651c1413104a075577817445be24001ab41945b15b357651b18bee60508cb316c8dc090ce540865195467037202800c511a028b2a157970a80a5c5f6c2175e650562eac68257a420d618c184060c3190ca42f60dbc3d906e4b3c204179b2a5d32c else 0x62b4a250c1c3285454cba466042a150c5cc0c78b9146c94334a6066903589eb24844a5463836b29c8a11239021615a40ef03b582c5fac2a23e1829f282490e0ea0b8868d59f127c178e28a183633b47140ea573d27b0cf03e9142b116c7234664ba80a544483b2ccce1bfd1bf0931a32) else (if page < 25 then 0x36e8bb4172cd9757a8ffa2be05f336708ed61ec08a23c42370b183700c2430a0c2d86e0ec550153fc8cf45f17ec08617e50ad85e361440ee608537102796bf29442ef461c28a022161746e40b35d90ba41504d3e46cc8ec62702fb462c13f5ad51925adc1cf5d6420302092cf3610280 else (if page < 26 then 0x5dd517a50112c4506062a62f14fa41655fe41e06ec548041c0b7550d581511d1750f0d24246f0246169b5d256af35d550734306986111512190c6ee3d3550260aca0b45449e82be8b565828a535244a355b145e63364bbc40b0b430a357d328b84d60a9036330ed07e08ec13b0a092d9 else 0x624049636a55ec455cd8019254ad0b504940a98d4408fc90f2784258095c2b51b2cb7a62b8f4428889fe02d89fa64c43ba0ed43bd21607d74a582c812781aa0eb80fe0f682645d5569e5f30a235c5457b416169d414160c2318a1d51fc2843f9505d41a971e2c790421c958bd0a4da43)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0x34545f054404305d0045c47096bd455875f28806f42cad34210b8a0d58181a8032043e19dc2ac1d5d52424212e6277881c46786cf2cb89fc5ce172e1991a4f6a012844d199d457810b82e986630969a614dc09f8098c25108d4272334c786192828718d424559ec4921bac6571d38499 else 0x5cd88cd1580114346d70c5e1829022e04cc66fc54065e9776033ce303524df1170028634b0dbf113d4ee566960357f104e043901d070cfc137098b243b05e528e4a554bbc3ac46297160adc24708156b83f212f10e7ca68040d2f229940f517540f417a090a17b0a2c165c5ea1128d12) else (if page < 30 then 0x880256158817f09245fe07c466041042b257407601a459dd5c0c20c5c14110619110058f16625235179620cb7d3f6028e620498228e95ae46c13330b00fa637e0ad92668e5718903a440ace044c7ca332c9d74112a4a7e07ccdf758c927d5f78e0a6148451385d2a204481115ca19a5 else 0x7291cd872e1d9b718dc84743dd9a75e8c743288b4a5c44df605bc5bc5c2821258a8e23381d5f938200650808dfd1a64d5c05942c320f48a30919186013585b69f9a7d4698daa27205cd6968e24193437c2d2c24f5af8bef0decdf91840bba1be452a438c303027cd91469cb150af0248)) else (if page < 33 then (if page < 32 then 0x85fa0cd808a0cb830a02585520cf85b60d086a61ee82b6180841dfc5856615f87a61b7876617985e21de83720db857603582b20a187d61e287560447f81fc1816200d86d60f17de1f617d59f647d45f127ce5f597e49e9e7961e2077c9dc5793ded979d1edb7909e1b7875d3f7401d97 else 0x8b122a7893e29b894620a89ce2288b262538cda26b8aca2cf8c9a2cb8a8e328887e3598a5e239884e2268cde2e48ab6355898635e899635c89722dd89a2074872603e878610183fe0b6865a19784920d27ede13d86f21af86ee13886ca05e84ea0ce812e001803e00081ba0ba8332059) else (if page < 34 then 0x96365fb92763b290463e692aa45992324af909e46e943a51d8ede496901a45a928e4c6906241b8f0e3db939a3cb91aa47b914240a938e48590de4e893a637e90563ea93ce3758dde3ba941e3c08dda3f38e5a478941a4e7949248490ea3a593ba51f908e39d91223d28d1e3668b6a364 else (if page < 35 then 0x97ea56497ca5ea9692566977259a968e5a0967a573996a59b96a25de969a5659582614950261997d6550963a5d895f25b8971a5989832544965a59c98425d195b25db98e262294c660d974a5d7950a5d0968659d981e659994e5c298625bb986a64d99565d69622594984e5bf97c65f8 else 0x99965aa96665a9))))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 4 then (if page < 2 then (if page < 1 then 0x6507dcd0b469965889d2ff07c2c112aca0e2c0e36a1c106c1c041835fa10c718440c837845cb07b8bac8a87a1962212f8e42621646ac288f25fcc90353b233046a6292e2c4158771268c1840c13eabe467c742a53126385d else 0x4b8d94298c44e049d85a3a65807cba089366a48c321a14809a313db40642c8ea779e6620a899d1e65340d8c614a0a14f07e0d0651550110e8750b59a000a125c318f5ea8b0ef0128d2d8db102d2b6ab0e79ba03843a2aa02) else (if page < 3 then 0x582184de2d39ce264369961d41f03d88f09e7fcc521f1ae12c1b05649cb14548af490874edb3f2066c85e8d90980bcbf0631002b04e01011c4f0a719b3de2888b19e273210e54e05e2d26810f8296758a60f71d2a20a9abf else 0x1b035902a5103a26d5404612404c050000043d862806384974ea8232ec10051ad00060ec198b504830c891212484ec420222605745c09600e9ae558b73c00a4170f514c405450d22009014e266062bd8736eb01e8e0cc85a)) else (if page < 6 then (if page < 5 then 0x9c51346dae82f02845983439c128fb29012e21681a3ea189a5100b601c3ee8d17997cc442e0ca3c2a252942ca1472dcc8270789842fa6008a15c450b946a83147166156a740f15f3381e43a8540c40e03289118e2f132815 else 0x15b1c14d34c41e3b4a78425f85113514729227c240bb55e0c8b183004a1409b06003432527b526687e4408b4174434b71285d819834b5f754c085f82c5980fc0485b1642a9bf93217c1bc7a0181a80dc778d043d21853923) else (if page < 7 then 0x256614b50731845c92815509c004020d34e44b4a52a42bc7b21885264e0304c01609a3a06028010c1a99b00d38602e429872ca7cc72887676256358518962306721b26e904c9855028d759506b07239cb60193a4cc510a64 else (if page < 8 then 0x2a07eccc2c85267707c8763ce0e9318413ae3f1083f37a85a11b9ea0bc2687903d6d52264e50102e334a198b1e21fca284713cc741035323c4683e940220dc8541144ce74cc6b5a0b05097f094140504338903be445c799f else 0x3209e86e1a23741082a28c3e8e819a))))
  (v >>> (11*(i%64))) &&& 2047
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x548377a11b399f661d06518ad051383956e31d6c278d112154036043485e4706e5ace33b0dc815d91d90d3ec43185676114878da84018b3d84c1609830d2b681aa678f55442d35cf014db539cf36d8f4 else 0x7785c754b62d42042a0b031f8424576f20b0ce0b52a082e60b621a25645b7155a41427271072f968465eb00125540c0069cb458ac631081f5ac6516a2cdb769c9f2b93614971770f845c280a9787d0ea) else (if page < 3 then 0x5554b285025c15f450d93512c391604e54f038362a20b5fc9a43d4e2a5d1504cf17c6f3a4924e9c75c9db82c993e9ea2e9a94ccd8659c802cf7411c42d09704592095151d01e661a34c8dd0be0b5849b else 0x82e0b82df24aa027e488210f23414918de977e0b5160b5ea0b82cb720da6618c56641c0a60b82e0b82c2681a0b4f60b280ff2bcfe065476d0cc81d44015917881207d2459a0a40c603c47c389bb021a5)) else (if page < 6 then (if page < 5 then 0x82e0b824963783923e0b63d6982e0b82d4c06cdb82e0b6ca0b6fe0b82d5c1ea0b82cdf5020b3820b82dd71a60b82dd682e0b82c91085d082ce1709d382c4257a0b1aa0b82e0b82e0b82e0b28e0b338cb else 0x589d82e0b82e0b4a13b82ceb82c7582dba82e0b82d5d82d85155bd82dee82d1066e0b5b43a82e0b431af36a0b11e0b82e0b82e0b6e20b20403195ff5e4951888521db15ce0b5d20377576785ca719d4) else (if page < 7 then 0x82e0b82cbd82c4482e0b82e0b82e0b1cca282e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b0f454700901910b25200305fd82cb882c5a6341582e0b1420b7360b780b182c66670716fa0b0b20b82e0b else (if page < 8 then 0x2ca0b82e0b7fa0b58a0b0f93501e0b66a0b82e0b24e0b82dae82dec82e0b7de0b82e0b82e0b48cd370c4d82dfa2960b04e0b7cc863b4567398382e011153782e0b4788d82e0b82e0b82e0b67cef82e0b else 0x82d3082e0b82c7882cc27b60b44e0b82e0b82c0a82e0b82c4e82e0b82e0b82e0b0d60b82e0b6052d2c143298306407082e0b82e0b82e0b82e0b82df15ee0b82d1282e0b82e0b82e0b3f60b1ac4082e0b)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x82e0b82e0b82e0b82e0b1a20b82e0b82db382c7b82e0b82e0b359754ba0b73cc8405807d410469180760b3b87f82e0b82e0b82e0b82e0b82d213f1b9594ab82e0b82e0b82ca782e0b82e0b82e0b638ca else 0x2020b82e0b82e0b82e0b82e0b82e0b82e0b82e0b5be0b82c4682c5982cf982e0b82db082e0b82e0b82c5d438c982d7d82e0b82e0b82e0b7ec7282d3482d1182e0b82ccd4888282e0b82e0b82e0b82da4) else (if page < 12 then 0xe1c90ad7782e0b01a0b82cc613e0b82e0b22e0b82e0b82d5b08a0b82d3c82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b2f20b82ce882e0b82d5382c3482dfc82e0b2aa0b82e0b2fe0b else 0x2920b82e0b65e0b82e0b82da182d6382e0b60a0b82e0b82c7782d8982c3f6ae0b82e0b82e0b82e0b82e0b76a0b82e0b82e0b82e0b82e0b82e0b49a0b82e0b82e0b1e60b82c090ba0b82e0b0c95682e0b)) else (if page < 15 then (if page < 14 then 0x5360b82e0b82e0b82e0b82e0b82e0b82dd282e0b82e0b82e0b82de782e0b82e0b1fa0b1284982e0b5620b62a0b82dcc82e0b82e0b82e0b7616482e0b82e0b82d7c82e0b22a0b82c3c82e0b82e0b82e0b else 0x82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82d5782e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b4760b82e0b82e0b82e0b82e0b7060b82e0b82e0b82e0b82c5182e0b82e0b82e0b) else (if page < 16 then 0x82e0b82e0b82e0b82e0b82e0b82e0b7c20b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82c231b20b82e0b82e0b82def82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b else (if page < 17 then 0x82e0b82e0b82e0b82e0b82e0b82e0b82e0b6b60b82e0b82d2082e0b82c1882e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b else 0x82e0b82e0b82e0b05e0b82e0b82c0482e0b82d7e82e0b0c60b6560b12e0b82e0b82e0b82c6d82e0b82e0b82e0b82e0b82e0b82e0b1060b82e0b82e0b82e0b4fa0b64e0b82e0b82e0b82e0b82e0b82e0b))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x82d2782e0b82e0b82e0b82e0b82e0b82e0b82c2482e0b82e0b3560b82e0b82e0b82e0b82e0b82e0b82e0b82de582e0b82e0b03e0b82e0b82e0b82e0b82e0b82e0b82e0b79a0b82d426748e82e0b82e0b else 0x82e0b82e0b82e0b82e0b82e0b82e0b19e0b82e0b82e0b82e0b82e0b82e0b2ee0b82e0b82d3f82c8c82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b0ee0b82e0b0060b82c0282e0b82e0b) else (if page < 21 then 0x82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82d2982e0b82e0b82e0b82e0b82e0b82e0b82d2f82d1f82e0b82e0b82e0b4c4897920b else 0x82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b)) else (if page < 24 then (if page < 23 then 0x82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b else 0x82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b) else (if page < 25 then 0x82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b else (if page < 26 then 0x82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b else 0x82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0x82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b3120b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b else 0x82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b) else (if page < 30 then 0x82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b else 0x82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b)) else (if page < 33 then (if page < 32 then 0x82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b else 0x82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b) else (if page < 34 then 0x82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b else (if page < 35 then 0x82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b82e0b else 0x82e0b82e0b))))))
  (v >>> (10*(i%64))) &&& 1023
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x12805400e006002901300900112805401a007003001480980492805401a006002901300900112805401a00700300148090011a4072029004e901c80a404f520a7014809e9c06e027003ee02f013801f7014809c00f780a404e007dc05e029013d08184082021a1030808402342041010804708104042011a103080840338408202100ce1010806402304042019008e101080740230404201d008e1010807c0230404201f008c642231804c016004001900b00500111804c016007001900b00500111804c016007002000c80580111804c016007002000c80500113202100c80265c0ae03700bcb815c02e0079701b805c00f5c06e017003cb80dc032017ae03700c805eb806402e007dc032017003ee01f00c805fe01900b801e540aa015002d500e805400b2a05500c805654032015002d500c805400b5403a01900af4032015002c400a0030010004401c00c004440120030010004401c00c004440120050018004401c00c004440120050018008002200c00448808402200991028804401f2208f008803e3c05e00f003c7813c02200f8f017804401f3c05e011007de01f008803e3c02200f003cf008803c00f7804401e007d20490148026480a4012007,0xdf90d950d310ccd0c690c3b0c0d0bde0baf0b820b550b280afb0acc0a9d0a6e0a400a1109e309b509870959092b08fd08cf08b9085507f1078d072906fa06cb069c066d063f061005e205b40587055a052e04ff04d104a204730445041703eb0387032302bf025b022c01fd01ce019f01700141011300e600b70089005c002e0000) else (0xc7024811c00f5c092047003cf024811c00f5c09e049023e48314092045c5026811400b8a0550268116a813408a005c5024811400b54092045002cd024811400b5409a049022d0425f41094d0423341088d0010004101f00f007003001050018004101f00f007003001050018008002080f807803801850018008002080f807803001050018008002080f00700300104081fc08203ffe03f017807ff80fc06e02ffe03f01d80befc0fe04101fff02080fc03f7e04101f80bff810407e02f8203f017807efc08203f01bff02080fc06f0407e03700fc101f80dc05ffc08203f01dc101f80ec05f0407e03b01bfc82e40f2039b903c80e4053e407202900cf902080e4033e4082039014c101c80a40337203901b8067c80e406e019f203901b80a7901b80a40330407203700cc101c80dc05337094cdc2232f094cbc2332f088ff03780fc05f2e05700f806002f015009801d2e05701b806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801d5e03f017803f780fc05e027948466521119401a00700300148098048008,0xca00c710c430c150be70bb80b890b5a0b2c0afd0acf0aa10a730a5d0a470a310a1b09b7095308ef088b082707f807ca079c076e073f071106e206b406860657062905fb05cd059f05710543051404e504b70489045b042d03fe03d003a2037503470319030302ed02d702c102ab027d021901b5015100ed00be0090007a00640000)) else (if page < 3 then (0xd302b81540a7a20710288047440c2051008f10308144023a2051024804788144092011c20510248047881840a2049d1038814409bc40a204d008e10288134023c40c2051026d10268124023c40a204d024e10288134093c40a204f008e1028813c023c40c2051027d10278124023c40a204f024e1028813c0934409e04d008f1028813c09b840a204f026d102781340934f0a6d3c2834f097d3c223c40de051027d3819c06e02f014009e04a02353819c05e028013c09404600753819c06e02f014009e0460076f02f813c01fbc09e04b007df027812c01f4d0a4d342834d094d342334d088d3019806c028013409404400653019806c02e014009a04a00653019806c02e014009a0440065d026812c08b4b08ae581ac09a04bcb02d8134097ac09e04d025db0278134097490a0d2425349088d200d0058028012408c04400452019006802c014009204600452019006802c01400920440046481a40b2049c90348144093920590248117240d2049023e3815c08e007c7027811c00f8e057027811eb813c08e007,0xc3c0c0d0bde0baf0b810b520b240af60ac80a990a6b0a3d0a0f09e109b309850957092908fb08cd089f08710843081507e707b907a3078d07770761073306cf066b060705d905ab057d05670551053b0525050f04ab044703e303b5039f03700341031302e502cf02b902a3023f01db01770148011900ea00bb008c005d002e0000) else (0x5801c008003081780b80500105801c008003081780b00500105801c008003081700b00500107081840a2021e104081840a3c206102e8086040c205d010f081840be051df03f817c09fbe07f02f815ff817c0ae01fdf02f815c09ffc0be057027ff02f816c0afbe07f030817f7c0c205f027e102f813c03ffc0c205f027ff030817c0af840be057027e102f816c09fba07d02e8137e817409a01ddd03e81740ab740aa04d00efd02e815409bba07d0308177e81840ba01ddd030817409b840ba04d00efd030817409bf40c205d02ae102e815409b740b6055026fd03081740b7840ba05b026fc83640f2059ac03600f005902b0150090018f20590248067640c205900cf90308164033840b204900cf90308164093e40b205500ce102c8154033e40c205902ae102c8154093e40b205700cf903081640af840b2057024d902b8154033e40b205702ad902b8154093840b205702ad5c2ab57094d5c23357088d581ac05e02c015c0a404600b5581ac07602c015c0a404600b5581ac07602f01600ae04600b7502a814c08b640aa053022e981cc0ae053,0xcab0c470be30b7f0b500b210af20ac30a940a650a360a0809d909ab097d094e091f08f108c3089508670839080a07dc07ad077f0751072206f406c506970669063b060d05df05b10583055404f004c2049304650437040903db03ad037f0351032302f502c70299026b023d020f01f901e301cd01b7015300ef008b005d002f0000))) else (if page < 6 then (if page < 5 then (0x17607b01f80f007703901980adee07f03b80dfdc0fe07702bff03b815c06fe40ee05701bff03c81dc06ffc0f207702bdd42b3f20f503c81d6040fa07903add01e807803a81c80c805401a7d03a81cc0ab710b0dc42af710a7dc429b710a4dc428371097dc42537108cdc42237004001c40dc06c03401400617007802000e206e03601a00617007801c40dc06c03401400617007802000e206e03601400617007802000e206c0340140061e20810388147c40e2069028c081c40d2051f103881b40a30207103681a6040e206f034ff037813c05fde07103780bfbc0e206f027f1037813c05fde07f03881bff81c40de02ffe071037813f881bc0d604ff907481e40d3d207903480a7c81a4092029e206902480a7c81c40d2029f20710348127c81a40ca029e206903280a7c81c40d2065f206903380a7881a40ce029f2071034819ec2157b0853ec214db08526c2141b084bec2129b08466c2111b0038010006102f01700b0050b0038010006102f01700b0020,0xb950b310b020ad30aa50a770a490a1b0a0509d609a70943091508ff08e908d308bd08a70891087b0865084f083907d50771070d06a90645061605e705b80589055a052b04fd04ce049f04710442041403e603b80389035a032c02fe02d002a202740246021801ea01bc018e01780162014c01360120010a00f400de00c800640000) else (0x4081f40f20418103e81e40c30207d03c81c6040fe061020c081fc0e20418103f81c40c30207f03c8106040fe079030c081fc0f20718103f81f40830207f03e8186040fe07d038c081fc0fa079bf85f6fe171bf8586fe141bf84a6fe111bf03f810007f03d01d80dc05ebf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03b01b80bc03efe06f02f80fff81dc0de03ffe077037817ff81ec0be03ffe07b03780fff81ec0ee03fbe85e6fa171be8586fa157be853efa14dbe8506fa129be8446f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f2f40fa03f01ec0e406a02d00ebec0fa07b01dff03e81ec077fc0fa07b02dde42e3790a4de428379094de42237804001e40ec07403401600717807c01e40ec07403401600717807c02000f207603401600717807c02000f20740340160071f207902c80e7e40f206901cfc81e40d2059f904081e4073f208103c8167e4102079034fc81e40ea039f903c81d40b3f207903a81a7e40f207701cfc81e40ee069,0xc0b0bdc0bad0b7e0b4f0b200af10ac20a930a640a350a0609d709a80992097c09660950093a092408c0085c07f8079407660738070a06dc06ae0680066a0654063e0628061205fc05e605d005ba055604f2048e045f0431040303ed03d703c103ab0395033102cd0269020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 7 then (0x508274132091e1060828413fc20a104f82470414209f048f0828413e099c1050827c1334209f04c82476014009904b0250110018d805c026412c0940440063601700a004c8258110018d805c02801320940440062e413209704aeb825c10e017d705b825c10fae09904b805edc13209700beb82dc132097d704c825c10f6e09904b821f5c13e09904bdb827c1320979f04c825c10faa09904a80566412a08500aea826412a085d504e826412b3a09904a8217401600a00488238118088b0050024411c08c0440043401600910470230110010d0058028012208c044004344142091008d88284122011d1058828412342091046804744142091046d8824411e011a1048823c023a20a1048823e4411e08d008e782bc11e00fcf047821c01f5e08f043803f3c15e08f043e7824411e00faf048823c01f9e0af048823ebc13e091047c8823c10e00fcf048823c10f5e091047821e7c12208f043e48244112087a9048822410f0207103081060208103c81060208103c8186040f2061020c04102079038c081e40e20418103c81c40c30207d0308106040fa071020c081f40e2061,0xcfb0ccc0c9d0c6e0c3f0c100be10bb20b5c0b060ab00a5a0a2b09fc09cd099e096f0940091108e208b308840855082607f707c80799076a071406be0668061205e305b405850556052704f804c9049a046b043c040d03de03af03800351032202f302c4029502660237020801d901aa017a014a011b00eb00bc008d005e002f0000) else (if page < 8 then (0x1820bf05e8287fc17e0af01fff82fc16e03fff05f82dc15ffe0bf05d80fffc17e0bb057e082fc15e03fff06082fc15f820bf05b80fffc1820bf05be082fc16e09fc105f82dc15f820bf05d82dfe417209901cfc82e4152099f906082e4133820b905480e7e41820b9054fc82e416e099f905c82dc153f20c105c82df041720b704cfb02f81700b7059025806dee0bf05b825efc16e0a704bfb82dc166097be05802bc1540a604700bbb817c0b005782a814c02eee05802bc1540a604700bbb817c0b005782a811c02eef05f82bc11fde0af053823fbc17e0af053df82bc14e08fe805c02c01520a60520222e01600a90530290110028e805802a414c0a404400a3a01700b00548290110028b9054829c053ce0a7043809ebc14e087013db82bc14e027a9053821c04f6e0a9053821f9c15e0a9053d782a414e087b705782a414f010708304143c00a104f027013009001070030014209e04e0260041c00c00508278138090010708304142021e10508244043c20c1050824784142099010e08284132021e10608284133c20a104c824704142099048f0830414209de10508274123820a104e82478414209d04ce0828413a099,0xd950d660d370d080cd90caa0c7b0c4c0c1d0bee0bbf0b900b610b320b030ad40aa50a760a470a1809e909ba098b0935090608d708a8085207fc07a60750072106f206c30694063e05e80592053c050d04de04af04800451042203f303c403950365030f02b902630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x34419e0cd064f883bc1a20cfde068033c1940c6047013bb81bc0d0067832811c04eee06f034019e0c6047013b7c19e08f027f7837c19e04fef067831c11fbe0cf063823fbc1be0cf063f7833c19608fcf065831c11fde0cf065831f7c19e0cb063e8833c19608fec06e034019a0ca0620233b01a00cd065031011804cec06e034019a0ca0460133b01b80d0066831011804cdd066831409bd60cf065812f6c19e0cb025ed833c19a0cbe806c03401920c60620223a01b00d00648318188048d8068032418c0c40440123a01a00c90630310110048e806c032418c0c40440123a01b00d00648318110048e806c03401920c4044012344192089024f48344192049d90688324093a20c90628127441920c7024e8832418e0c5d7063821c08fae0cf063821f2418e087023f3832418e087d7064831c08fae0c9063821f9c1ae0c9063e7832418e047cf064831c10fce0cf064831f5c19e0c9063e883341920c5d5066831410b920c50428117941920c5042ea832418a045d5064831410bca0d50648317341920c5022e6832418a085e5066832418baa0cd0648316000c105f02f01700b00504001820be05e02e016004080030417c0bc05802800810006082f01700b00500103041620a1020e082fc142041,0xe820e530e240dce0d780d220cf30cc40c950c660c370c080bd90baa0b7b0b4c0af60aa00a4a09f409c509960967093808e2088c083607e0078a073406de06af06800651062205f305c4059505660537050804d904aa047b044c041d03ee03bf039003610332030302d402a502760247021801e901ba0163010c00b5005e002f0000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x7f83841be0dbe106f836c19ff80dd06d035019809c02e7e837419a09dfd06e835419bfa0e106e8177f41c20dd04ef0837419a05de106e833413bfa0e106e8337841ba0d502efe83841ba0d5e106e835419bba0db0668177f41ba0db066fe83741b60d5fd07083741b7c20dd06d8337841ba0db06afc8364192099e106c82640b3f20e106c8267841b20c904cfc83841b20c9f906c8354193c20d906a8267e41b20d7064f083641ae099e106c835c193b20d706a8267e41b20d706aec835c1aa0c9f606f03601ae0d2063025bd81bc0d806b834812c056f606c035c1a40c604b015bd81bc0d806b831812c056f706b831c12fee0df06b825f7c1ae0c704bfa03701b00d506903100a9e80dc06c03541a409402a7a03701b00d506202500a9ea0d50628257d41ba0d504aee835418a095f306d835c1a7e00e006883381980c8028788344122051f10708344123a20c90488147c41a20c9028f88344192091e106883240a3c20d10648247c41c20d1064f883841a20cdd10668324123e20d10668327841a20cd064e8833c192091f1068833c193c20d106783274419e0cd048f8834419e0cd,0xd1f0cf00cc10c6b0c3c0c0d0bde0baf0b800b510b220af30ac40a950a660a370a0809d909aa097b094c091d08ee08bf089008610832080307d407a507760747071806c2066c061605c005910562053304dd04870431040203d303a40375031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x7b83cc1ae0b7f907b82dc0eff20f706b82dfe41ee0e705bff83e41ee0b7ff07c83dc1affe0f907b839fe41ee0f305bfc83dc1e60d7ff07c83dc1e7f80f507903901a80b403a7c83d41ca0d5fd07c83d41abfa0f907a8397e41ea0f306ac001e20ee07603a01a00b08003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ec0740340160070f107783440e3de0cf05781bffc1de0af037ff83bc19e0afef07582bc0dffe0ef07582bfc41de0cf057ff83c41de0afff07883bc19fe20ef07382bfc41de0e7067ff83c41de0e7f107783ac19ffe0f107783afe41d20c9054fc83c41d20a9f907883a4193f20e90728327e41d20e7064c001c20de06e03601a00a08003841bc0dc06c03400c1c20de06e03601a00a00304001c20de06e03601400608003841bc0d806802800c10007083701b00d00500182020e10508187841a20a1030c041c20d1050f08374142061e106e8344143c20df0508187841be0d1050f0837c1ba0a1e106f83741a3fe0df067817f7c1ae0cf02fff837c1b60d7ff070837c0bffe0e106f827f841be0cf02ff0837c19e09fff070837c19fc20df06b817ffc1c20df06bf0837c1ae0cf,0xd770d480d190cea0cbb0c8c0c5d0c2e0bff0bd00ba10b4b0b1c0aed0abe0a8f0a3809e1098b0934090508d608a708780849081a07eb07bc078d075e072f070006d106a206730644061505e605b70560050904b3045c040503ae037e034f031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 12 then (0x7c830411e079020803fe415208f03c80a401f820a9047810405200f8083e41820818083e41c20818083e41c20c18083e41e20818083e41e20c18083e41e20e18083f41c20c18083f41e20c18083f41f20c18083f41f20e18083f41f20f18083fc1e20c18083fc1f20c18083fc1f20e18083fc1f20f18083fc1fa0f98003fc1f40f607703780fd0007f83e81ec0ee05f01fa000ff07d03d81bc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0fa07b03b81bc0be03f7f83dc1be0bfff07b83bc17ffe0fb077837ffc1f60f705fff83ec1ee0dfff07d83dc1df0007e83e81e80ec06e02f2000fd07d03d01d80bc03e4001fa0fa076037017807c8003f41e80ec06e02f00f9fa0f506e82f7f41f60f505efe83ec1ea0ddfc07d83c81d40da05d01ebfc1f60bb03dff83ec1b607bff07d83cc0f7fe0fd07d836ffc1fa0fb075ff83f41f60f38003e41ec0f407403601710007c83d81e80e806c01e2000f907b03d01b00b803c7c83d81e80e806c02e00f10007c83d81d00d805c01e2000f907a03a01b00b803c7c8364172079f907482e40f3f20e906c81e6020f905c81e6020f906c81e6020f907481e7e41ea0b903cfc83d41b2079f907a83a40f3f20f705c81e7e41ee0e903cfc83dc1ea0798083fc1f20f7,0xec70e7e0e350dec0dbc0d8c0d5c0d2c0cfc0ccc0c9c0c6c0c3c0c0c0bdc0bac0b7c0b4c0b1c0aec0a950a3e09e70990093908e308b408850856082707f807c90772071b06c4066d063e060f05e0058a055b052c04fd04ce049f0470041903c2036b031502be02670238020901da01aa017a014a011b00ec00bd008e005f00300000) else (0xf906482a40f2049014f8832415207102480a7e418e0a903c811c053f20c505481e408a029ff06082a40fe041014fc830415207902080a7c41820a90388104053aa0c10548154082029c906082a4092041014fc82dc15207901b80a7e41e20a703c81c404ff20c905381e4092027f9060829c0f2041013fc83241420790248087e41520a103c80a4043f20f104c81e40e2019f907082640f206100cfc83041320790208067e415209903c80a4033820a904c8104052019f9070825c0f206100bfc832412e079024805f84192097030812402ff20a904b81e4052017f906482540f204900afc82a412a0790148057e41e209103c81c4023f20ef04881e40de011f907082440f2061008f883841220710308047e41be09103c817c023f20dd04881e40ba011f906682440f204d008f883341220710268047e419209103c8124023ea0c904881d4092011f106482440e2049008f0832412206102480473c19209102781240239a0c90488134092011f906382440f2047008f8831c1220710238047e418a09103c8114023e20c504881c408a011e106282440c2045008fc83041220790208047841820910308104023920c10488124082011f905782440f202f008f082bc1220610178047e415209103c80a4023920a90488124052011c10548244082029008fc829c12207901380472414e091024809c023f209904881e4032011c104c8244082019008e4825c12204900b8047c412a091038805402392095048812402a011f9070823c0f2061007fc832411e079024803fc419208f038812401fc20c9047818409200f,0x124011f711ae1165111c10d3108a10410ff80faf0f660f1d0ed40e8b0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000))) else (if page < 15 then (if page < 14 then (0x6402d0090034c305a00d2d0086034c005a01000696c0b401b00d2d015c0340175a02a0068028b405180d2d0068023b404c00d00316809301a5a022c06968034005fe83e41e207d03c81c7f41f20ef03e81e40dff20f107081e40e2061fd07c837c0fa07902ffc83c41be079038817fe41e20dd03c81c40bbf20f106681e40e204df907083340f2061026fc83c4196079038812fe41c20cb03c8184097f20df06581e40be04bfd069832c0fa053025fe83c419207d0388127e41e20c903c81c4093ee0f106481dc0e2049f907783240f206f024fc83841920790308127dc1c20c903b8184093e20e106481c40c2049f906f83240f205f024f8837c19207102f8127e41ba0c903c8174093e20d506481c40aa049f106783240e204f024fc83341920790268127c419a0c90388134093e20cb06481c4096049f9078831c0f2071023fc838418e079030811fe41e20c503c81c408bf20e106281e40c2045ff07c83040fe079020fd83e418207b03c8107f41e20c103e81c4083f20f106081e40e2041f907783040f206f020fc83841820790308107e41be0c103c817c083f20c906081e4092041f106483040e2049020fc83141820790228107e41c20bf03c818407ff20c905f81e409203ff106482fc0e204901fff83e415207f03c80a7fc1e20a903f81c4053f20f105481e40e2029f907082a40f2061014fc837c15207902f80a7e41ba0a903c8174053f20cd05481e409a029,0x10931064104210200ff10fc20f930f640f420f200ef10ecf0ead0e8b0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0xc405201182031014f101880bf10178046080c405f880bc053da06dbd01ed880c768037680f7d006ed012ca00df404bb4063b405758037d015d6025ab015f602f015d2809690128017f00f803ff00f805ef808403ff808403f7403a015e805401bb605bbb01dc680366807401b3401a0059a011006c401a0058e027003c700b801e700b801e3803c00f3803c00f7007801e3802400f3802400f7004801fc0120078a015002ca015002c50048017401200585002f002f02377ec4358ff02d00fc034fc05a01f0069f00b403c00d3c016807001a7002d00c0034d605a0158069a80b402a00d33816804e01a6602d0098034,0x7800760073f071e06fe06dd06bd06a80693067e066a06560643062f061c060905f505e105ce05bb05a805930573055e053e051e04fe04dd04bd049c047d04680453043e041d03fc03db03bc039b037a035a0339031902fa02d902b9029a027c025b023b021a01fc01e701d701bf01a701780149011a00eb00bc008d005e002f0000)) else (if page < 16 then (0x2c4157d60af055dd82bc157ca0a5042f282a414b520a5042ef82fc13fbe09f047ef827c12f7e09f04bcf825c11fbe0a104fdf828413f4209f047d0827c12fba09d04aee828413b4209d04aed02e813c09c049022b6c13f7609fdb04ecf82773411a0859d04682173412208d9d04882364411a085c7053821f1c12e087a704b821f1c11e087a7047821e5c11e087c7044821e9c11208797044821e3c112087c505282171412a085a504a82165411a085c5044821654112085c20510248114086042438217d81cc067ec0ea073fa06d026f10368137e81c40dbc40da065de06b025f981cfd816c097740b604bfa04101ec101e8076080f4077ec076033e2031008f102080c6080c4023c4062029,0x862084d082b080907e707c507a30781075f073d071b06f906d706b506930671064f062d060b05c205ad05980583056e054c052a050804e604c404a20480045e043c041a03f803d603b403920370034e032c030a02e802c602a4025b02460225020401e301c201a10180015f014a0129010800e700c600a500840063004200210000) else (if page < 17 then (0xee06d02f81600af05302781380920174a015006801c00a404c008dc06803341940c40267d83dc1e7ea0f3069fb83d41e7fa0ed066f6839419be20ed066fe83c41dbe20ed072f683ac19bfa0ed075f883b41d7f60ef075f3831c14fee0e7053fb839c18fde0e7063f783a41cfea0e5052fa839418bea0ed072fa83a41cbe40ea07303901840a2f3073f5839fac1cbce0e5fb06d834f6c1a60cbfb06f836f7c1b60cbdd06d832f7c1ba0dbfd06082f70417a09dfd05e82ef0417a0bbfb05d82cfec17e0bbf10588247c41820b1c10588247c41620a9b10548247041620a9f105882bec415e091c105882bfb411bda0bdbd046f682969411b7a0a5ed058d88236f4163620a5ed055d58236f4157560a5,0x87407f707a007570735071306f106cf06ad068b066906470625060305e105bf059d057b05590537051504f304d104af048d0444042f041a040503f003ce03ac038a036803460324030202e002be029c027a02580236021401f201d001ae018c016a01480126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x37c1b80cf066831016204c8003fc1820bc05c02bc0810007f83e41ce0d806482e00f1c20dd06a82e813c0920455f01f808003e81e80e805c8802400da0500180080022008aa03841ba0d406681600aa0520220052f80fc04001f40f406c02a80f2000fd07a038419a0bc03e5801c008003e81840bc0550280127081520a204c82481140898003841bc0d806682800c1dc0c705f02bc10e02ebe03f010007d03a01b00b800d9482400a00300100044018008b083580ec05e02c015c08c016a703bc18e06e030815c0a004f0075801c008003081700ae055028013fb01b80cf066831011804cec06e03341940c90460132e20a804801a00a00290130080022008d8068032418c08803881a40536007002000fa06102a8140092020c9061028812409104502265c0ae03700c005e0260070037b414009104702200210007883b81d00d00385301920c504281b00b80550280134019fa0f907a83a81cc0c20514001fe0f9073837819e0be03f4001820bc05c02bc08003f8003fc1f40f606782f80fd4c072832418a06c02e014009a00ca603a01b00c906302200d805c02b81540a004f026811c019e40f107783901840af0517702f815e0a604700bb4014009104702200212e05701b806002f013009401d9c09003701780a004f02300c002200e0060022220ce03701780a004f023003be41e20d8068032418c0880245381de0c703701780ae050027803b081440990490244114089a603a01b00c906302200d805c02a814009a0480064001fe0eb06f02f815e09e04e024811407eff07d83ac13c09c049022b241840a204c8248114089b802000e206e03601a009e04d0185801c007f03081700b00500278082c00e004001840aa05002680800337105401a00700300148090011fe0fd07d82781380920457f83f41f60da04f027012408afa05f02f01760b20555c01e008003f81c40d60500184001fe0f907a03a01b00d703c5801c008003081780aa0500105c41fc08003f81d80dc05e01f7e83841ba0ba04f024811500070836c1b00d00500182e20e004001840bc0580280082800c003f81f408203e018008220090027813405e020008c001e20e80708334160070,0x18ea1894183d17d91783172c16c8164a15e6158f151e14c81471142813c4136012fc128b121a11c4116e10f0108d101c0fc60f620f190ecf0e510dfb0d970d400ce90c780bb90b630b1a0ad10a6d09d60972090f089e084807a3071806c2066c05fb058a051904b5045f03fc03b3034f02eb0287022301cd0176011200ae00570000)))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then (0x11804c01600ae0380100064022007e805c02a411a08801453019806c02e015409a049008fc83c419a0c906082c00e1a00b00500244118088008803fe41e20c105e0280132040e806c035c19e0cd0648310091d00d706a83241880880438123e41d00cf06683241840a204c8248114048e806c03401920c40438123e41c20dc06803241820a00307c83841820bc0548280081fe0f907083701b00d00678183e41e20e106682a40e1fe0f906f03601ae0c604b015ba015e0a9052022010e028f9078835419a0c90440122e00f004001f40e206802800c2c00e004001840b80500248104033e20c905002441180880087f83e41e20e8068033c0e17007802000e206c0340124060011a0030010004101e00e0032011d60689940440150090034014007003001480800220088003c41d00d005e81c3e41e20e106e03601400910305f01f808003f81f40de06c02a80fc0790007c83c419a0c905801c3e41b00c1050026412808800c5f01f20f506a82000fa06c02e00f3c41b80d5066832411804ca681b00780300150090019d80ea06e036819a0c4061023011404c02553019805c0280134094044f907883041780b80500103a01700a90530220051e20e806c035419a0c90440122000f907b03a01920c104c81e2000ff07083701ae0a004c8183fc1f20c105f02f01600a004cdf01f807d03c81b00b8055020ff83841be0ba04e0248115f20f107703a01c20cf0387f833c17c0af05300b801fd00c205c02bc1520a20490228110028d006782bc12208c0440043241840a90510248114089e806c033c19a0c904402140910007e83e81c20cd05e01f3fc1f60f304f027012408ae106082f81780b80580102000fd07d03d01b807cfd07083781b00d00500183601a00c906303101520488803841a20c9018008002200c00450018008002080f8070020f9078830417c0a9050010230098030812408203800c80580112907801c40dc06c03401400618c0a604b0238110087f1070828012208c0440043f41f20c105c02c0140040a603300d805c028013408803d,0x1795172416db1677162115be1568150514a2141813c2135f130912a6125d11fa11a4114e10ea107910230fcd0f5c0ef80ee00e480dfe0d9b0d1d0cc60c630bf20b9c0b450abb0a640a0e09c5096208fe089a083707d3077d072706d1065405fe05a8054504ee0498044203f803a2034c02db0284022e01bd0159011000ba00640000) else (0xff05802bc1540a604700bb5c1920a004c825011008700c76834014009104400436016e0a004c8250110018fd07d83981c80c2051027813809204574035c1a00cf0648264110048d8062828013209604402140312805401b40d003801800a4011f60f207783981c80c20514001fa0fa076035417807ce806a83401920c60440123841be0b402b01380690007f83e41820bc05b82800815407203501980c804201d00b80560220055ec0e406a0330190084022bb81c80d406603201080454503901a80cc064021008a2e07203501980c80420114540e406a03301900840228881b007803001500900194103600f006002a01200328209c02e00f004001d00a0032fa086023009802c00e004001e22086023009802c00e004001e5e086023009802c00e004001e52086023009802c00e004001e32086023009802c00e004001ee2086023009802c00e004001e22084022009002800c0040016aa084022009002800c004001682084022009002800c00400165e084022009002800c0040016fe084022009002800c004001652084022009002800c004001632084022009002800c0040016c2084022009002800c0040016e9169c14409e011007ae8169c144022aa808a0420028009550114086005001b8183a81cc0e403501980c98e0c1e0b401a63630682d0069a28cc20c202168832f8308085bb8d8a0da02d6db06d016b6d1acf591a2f2f18df07174f061747781b40d806b835018c0c204b02480ac052c004802000da05002080e004001100467832415e0a004882200211804c01600700370100064022007d706782dc14c08e044021e9c0ce03701740b6050027811b0417e0b401b00d005d80098040016008203c01c00640280110045501a807d03a01600aa04d0248052980cc03601700a004d0220097f019807d03c81b00aa050026811008200c9d04a8150068018,0x15581502149f145614001383132012bd1259120311ac1156110d10a9101f0fc80f710f1a0ec30e6c0e150dbe0d5a0cf60c920c2e0bca0b660b020a9e0a3a09d60972090e08aa084607e207960764072506e6068d065b062905f705c50593056e0556053e0526050e04f6046c03ef0399032802d2026e0225019b012a00c6003c0000)) else (if page < 21 then (0x7f03bc18008003f81d80bc04101c00bc041ec0de06b83181720a104c815bfc1d80eb067833415409e04e0248115d00d506803341920990440123a01ae0d0064826411008702474036019a0c906102c014409204882281100480086702d015c08f01a003ff81800ae04001fc0ec05e027810405e0200076002b810006e02080f8070030017809804000efd07c83c419a0c905801c2c00e004001840b805802780834017a0a00488220021ae0cf0530258122088043f0030010006102f01700a004101e00e0060020ff07e83e41e80ec05e027813809204501f2c00e004001fc0c205702a8134041c00cc06001e40c2055028013408804101c0082c00e004001fc0f206102b8134041fa0f907883a01a00b00386802c014e091046022010e010d5064829013208c0440217a01ae0d506803241100870246b832417009904a022010e018d805c02dc132094044021c031ec0f306f03601ae0d5063025a9c0ce037017809e04d023003a98140066030010005c028013408804101c0082980cc02e014009a044018ff83c41d80e806802c00e16007002000c205e02c0134041fc0c004001fc0f206e02f01040700370107f03ec1de0e606702b80dd6007001840ae0550278134041ec0de06b832413208702b7d03b81d80eb06502ab6c1b00d706a833c18c09602b68033c168091046022006802e0086302dc15e096048822010f8c0b7054826411c088043f4036019e0c9048822010e048b00380100079030815c0a004f0105801c008003c81840aa0500268083f41e20c105c02c0140040cf06483081600a2050024812208a0440043f41e80e807283101494105701b807c030017809801dfe0fd07d83981c80c20517403601aa0d006483081440a004902441140880240043a01b00d006482801220880438120021ec0d806b835418c0c504b02540ad0007f83e41d00d805b82640f140060018408203e01e00e0061fe0f907b83a81c80c20514001e20e806482801220880380042000f107403401600a004882200e0010f907903a81d20c9061028afc0fe04001fc0ec05e02780dc05ffa0f406c0354188094030817409b880a404a0230110085ff07903c41de0e4061028a000ff07883b01ce0b005481c35c1920b805b828013208800c4001fe0c105e02dc1600a004cfa83501980c506102100aa04d,0x1a7f19f51992191518b2184f17ab176216cb163415de157a153114db144413ba134912b2124111eb1188113210cf106c10090fa60f420eaa0e530dfd0d990d0f0cb90c550bff0bb60b530ae30a8d0a3709d4096308f2089c081207c90765070f065e05e10571050d04a9045303e20364030e029d022d01e4018e012a00c700630000) else (0x17007801f40e20680308140061fe0fd06082f01700af0206c03141700a004c8214031b80cf066831015604cb803c010007103701a00a1760b705802bc14c08e0176a83341920c604c8244110048f807003501900b8050026412808802c0062000c105e02e016009903080840231004801400400110070022c00e003e81840bc0580280082980d106281840aa05002680f6d810007602080f807803801b80c80600260104001c20de06c0340042019008ce01c00900180087e03801ba0d4067833419609c02e7e03801ba0d406582700b9fe0f106082f01700b70580103001380700240060021dc0ed05f02c015e0a60177f83e41e20e806c02e016e078c906282d009a04501a4001fe0fa07b03ac1bc0cf03f7603ac1b80d0067833411804c8003fc1f20f707903c41d00e406102c0144070f1066828012208800877835819c0c706102180ae04fe806c03341920c205102801240910450120021f20d806a830816e0a2050026412408a0440063a01aa0cd064826412208802474035419e0c905102641240910450220091f20f1074038414009104401c0021e40f107683981840a2f906b82f81700b7053026406dfe0f907883a01a00af0386a834019a0c90610290144099049023c11808a0440123601a00c205c02c01440a004c824812208a00c00436018e0a004c825011008700c4a015006801e80e0052008ec068033c19a0c7062023c11804cf106a833419208c03e81840bbfa0f107403841a00b00387683541920990440217c41d00d706783241320880247883a01b00cf064822010e048f107603a019e0c905781c3fc1fa0c10578280081aa0c105b82801320880438063fc1e20e8068033c182070fd07883a01c20c904881c3a01b00d006483081440a004902441140880420120021fc0c004001fc0ec06e02f010407c03c01c00c38019808003e81840bc04f026811004000cb605a00d005e029013d3019807d030813c09a0440066b832416e0a6047022010f2805401a008a03801800a400bfc0b4057010407e0349702b808203701800bc05402900753019806c02e013c09a04400650419806c02e014009a0440064001fe0da06082f016009c04c8248114040ff06d030417e09c049022b681820bf057827012408a,0x19ad194918f3189d185417fd17a7174416ba164915f2158e152a1493142f13f31383132d12ca1281122b11c8117f111b10b810200fd70f740edd0e460de30d590ce90ca00c3d0be70b360a920a2f09d80968090508af0866080307a0074a0701069e064805f2054104aa042003d70373031d02b9027001ff019b013700ac00560000))) else (if page < 24 then (if page < 23 then (0xf606f035c1aa0c604b015ae00f004001fc0e2068030813fc41920c205c02a41480a204902280517e07f02000fe076038818409e03ee806c035c1aa0d006483081440990490228091fa0f106082e01320610108046000f107703b01920b00386b83541700b70500264128018f606b83541840be05c02dc1440a004c824811403600c74035c1a00cd064830814409904902280910007f830416e0a004c8103f41f20c105802801320408c02600b00380100064028007ff07e83b81c20cf05b827813809204501fb401840af05102801240910450220021a00b005002441100850086b83241840b805b82881400990490228031100480140092030017804401800780030417c0b80500102000fd07a037014009104702200f8010ff07e83e41ec0e806c03540f1fa0f907a03b01b80c103e4b815c07102780f806002f01500476014009904b0220082039014e802bc140091046022010ff20c905b82801320880438063601a00c906202200e2069014fc836018209904b02441100188801840a004f02080c005e0110060022bf82d00695502900c804501a00b0050027813409200a0047403841920c404c8244110048f907883401920c404c822009155011404901480280134808c0320130058028012408c03801000640100058802400a00490180080022005a603300fa06c02d814009e04d00678030012008003881a00a004101c00c00400110047003001420980480082000ff07d03e41c20d705f01fb8012007d03c81840b005002680c00400110045801c007d03c81840b00500268083101620940440216aa04a015008a03400e005e0290050022000ff07b03b81b60be03f4001f20c105b82c015e0a00207c83241840bd05c02a414409204500a2000c105f02e01600610108046000f907883b0192091038554088024011405002780c00400110050023841920b0050024411c08c04458415009802c00e00600290120080032008003ca02300a804c01600700300148090040019004001eb815007f03700e006e03001780a80520240044bc1800a8040010407c03801800a404c0088c028413007903080e003201400455404500a403200a004d54054829c11402f013802b40160091046022005e00f003f782d814e0a2047821804daa0c9052023011008500aff83f41ec0ee06f02f80fd0007c83041560990200087b81bc0cf066831811c04e,0x1b1c1ac61a6219e5197418dd187a182317c0170f1685162e15d8157414ea146d1417138d131c12d2125411f1119b112a10c71071100e0fab0f480eca0ea50e0b0da80d450cf90c540bf00b7f0adb0a920a2e0997092608ea086a081307af073206ce067705ea058704ef044a03b3032802b7026b021201af0159010300ad00560000) else (0xe106f833c17409c049022a800c003e818408203801800828012806002a008203e01c00c00520260100022500a801e80e00600290130023f41f20e106a8340140060f0075039819c0b005782a814c08e03700bb601aa0cd064831812208802478033018008003e81840a004d02201040700300100033a015e0a905002441100870140042bc140099048823010e0109402a00d003701800a4048008f907403081820af054828812408a04400a3601aa0cf066832418c0880247f83e41b00d7067831812c056eb067833419208c0428132c00e004001e40c205702780800234806401a00b004d024804400b4006001fc0c204101b80a40413605b01e40ae03e01c00dc04c0199702b80fe04f01b80c005e0260077403841ae0d0064822010e048aa808a00c8044014009b0038010006102d81600a0020e006002000c205c02b814008203c01c00c0041b00c104c825812808800c55408882a011406801c00bc05200a0044e01e40e006102c80e00211804c0154092038010006400b1804c016007002000c805800bd00b805782a4148088043e203081520a204c825012408c045021620090030813406002000880237718d41b40c205d016808403a88024009e04d0180080022008a001fc0fa04101c00dc060020a003000fa07902080c0040019aa80cc04802280d805c02a81340920300100044015700af05482901100870147f83e81d80eb06d833c155fa0f207683981840a2a0030008203e01c00c00560208003fc1f40f606f02bc0fd4006001f40f204101c00c00419e0c906102dc14c0a204c824811c08a043ff83b81760b0057823805d4c07803300fa0610268110023550220090045013c09203001000440150007e83e81f20e606e03081780a203e50018008003f810406e0290107703b417c0af04700baf80fc04001f40f406c0308134079ec0de06b83541920c50610288132092045015a980f006601f40c205002681100194c06601b00c20550268124023d00d806a83341920910440123a01840a9053029014409204882280511004801340920300100044011f80cc03e81e40d805502801340920410067b02f81700b7054826410e036ee05f02c015e0a9048821c05d4006002000c204101f00f0023ae0d006783241880c2051026412408a02444012006102481040600110060023e81dc0ec075833c19a0aa,0x1acc1a761a12197a191618c0183617d3172216b2165c15f8156e150b14a8145213e1137d131912a8123711d411881124108d10370fb70f610efd0e990e430dc60d620cfc0c980c340bd00b290ad30a7d0a3409d009790915088b083507d1075106d3066f062605b5051e04ad044903e603690305027b021801b5015100c700560000)) else (if page < 25 then (0x17007803bc10007f03881b00d0030a004a01800a804001a008203801b80bc053a00af04882301100870085c01e008003881a00c204d0184001fa0f90788324122070bf05b810407f4105401a007003001480980499a0c905802801220880085c01e007f03881b00c204f0187c838418209904a0220031f20f105b82c01520a60520222a010806802a81340700300148064018008002f083241820b804c82581100188803401600a004602200a003001000440180088802400c204d02080c0022008aa808a0248064014009f006002a0100071034014008203801800a4040008c005402000da06802080e00600290100022e20c005402000d004101c00c00520200046803341820a004882381115502500a804501a0082030014809003200afd07c838419a0c90500183f41f20e106c03341920a00307083241840c105b8288132092045021c031d00e106c03341920880428123341920c205482881280920450216aa04a015008a03400e006e0300148028011d00c105b82a414c088042c401200710268080022008e1064830412208c0440043681820bf057827010f1804c01840ae03801b8080032005e706482bc12c091044021ec20f004001c40dc0680284a410804d0248090028008002fe83e41e20e806c0354170078b003800fa06102a814009204101046013005701c00800320140046c033c19a0c9062022010e048f006002400f2071034014008203801800800220088883141080550120064018008002c001e20ec074033c160070f907883841920c60440122980cc03e818409e04d024803000bfa0f907603701aa0c103e7683a01700b00548220051d00d806803241600a9048822010e0480140042e00f004001c40d805002780bfa01b00cd0648318110048f906b82dc13209404400635c1aa0d306082fc16e09e04e02481154806401a00a004902200e40320150047403841b00cf064822010e04890043014008c030013005802200e006002000f0007c83d01d00d805b81e3c41d00d806a83341920870247e83e41d00d806a830417007888024009a04901800bc0220078003f41f20ec06e035417807caa8110048022809e030010004401800a0045402100d004401c00c0052014006002000bc20d5066832416204cb803c00f20710268124082030c0054024010006802801040700300148080022008,0x1ac51a5419c91973190f18b81889182517cf176b171516b2161b15b8152014bc147013cc134212b7126111d4117e111b1091102e0fbe0f310edb0e840e2e0de50d740d1e0cc70c630c000b8f0b2b0ac80a2409b3095c09060895083f07e9075206ee0698064205c5054704e4044d03f60393033002cc026801db0151010800a40000) else (if page < 26 then (0x4001fe0f607303901c20d706102f815e0a204f027012408a03f6c035c1a00c906203081440920450220108048ff07e83c417809e04e024811407c03c81d40abd80e106a83341920910264001c20de06c035c1aa0d0063031412c06002b4641800a804001a00820380148064023c20dd06d03541820bf0578248115fa0e106c03341920c10500183fc1c20c105e02bc140040ff07883a01c20d005802bc0e17c07e01f40f20550268106e008003881b80d004d0180047fc1fa0e106f03601aa0a0030530198071036017009a0440088032900c803401600aa04d0248044011fa0f1070836019a0a00307f83c41d00e106482bc0e1d00d806b8324188088024011f8419e0c2058028814009204882281100108003fc1ec0ee06f02bc08203f01bd0018008002080dc05e02000cdc01e008003881b809a030008ca015007102480e00600290120067fc1f20e807082dc1320788003f41f20e106a82c40f9fe0f907403601820b805b81e2800c003e81c408203e01c00c3fc1f20e106c033c19a0a00305c01e007f03c81c40d806801800bfc01800a804001c40d0061028012408203801800a4023fe0d705f028013e099048821ffc1e20e106c033c140060f004802000e20490148094040011b803c01000710340134060011bc02000fe07903a01a00b005701c4001fe0e106c033c1920a003067832416e0af04c822010f40060020008203c01b80c0041f20f707a83601a80cc0648318184088042015409a048f007002000f207103601840b805802800c0052020b882a014e0a204381a00700300148092a014e0a204380a404ffe0fd07883a015e070b003800fa079030816009a0490107e83740c205df007002000e206803081600aa04d0180083fc1f20f40740360170078e1064828012208e0440042000ee06082f81700b0057828011c02eb803c00f207103601840a0030014f883a01c20c906082e01600a003801031c16c0ae053828804d9809003601700a004d02200c00400110046a8324152099046022010b4006001f40c204101f00c00419c0bf053823c1140860075c02200f004802000e206802800c0040011004520190068030815409a0490045c01e0079038818409a029be03f010007d03a01b00b80418c82400a00300100044018008ec06e034019a0c9042813000d800a804801e40d0061028010406002901000440116007002000c205702a814009e04d,0x1b671a9b1a04196d1917187f18011791172e16d81675161e15ba155714e61475141f13c9136612dc126b120711a3113210dc108510220fbe0f5b0eea0e390dd60d800d100cac0c3b0bd70b810b1d0a6c09c8094a090108b808470818078e073806e2066405f30576052d04a3044d03e9039302fb0297024001dc0178011500710000) else (0xe106d02e8142099049022b0015c08003701b408203e01800bc04000eb803c00fa07903881a00a0030f107703b01d00d004881c3c01d00e006c03301920c404802200a0048fc07802000fa07403881a00b805001e00c3c015c09004001c40d005002780bc04c020008ff837c0c205fe004802000c205502681240820110045841800ae040010407c030017809804000eb083c012008003881a00a003001000440117007803bc100071034014005f10067823c10e0300100044018008be83000fa07902080c0040019f006002b810007f038814008202f01300830015c090040010407c03801780980400110070022820ae04800f806002f013008002200e00478024010007103401340400110047f033810007f03b01b80bc050027811808202f008ec03401920b8054824811408804201a4090028e106f835c17409c049022af00f806b035010007d03c81d00d004901c78030010007d03c81c40d005002080e0060020f006002000fe07103401400820380178082980cc03e81c40aa050026803000be00c004001fc0fa071034010406002f01057e2aa824b901a80cc06402d010807402200f00700155406a02d00e805c02b011007803800afe07d03d81980c8042011007803800a8b02580ac03600f006002f1404a015006801c00c0057b01b80d0066822410a04ca083c019809004001c40d805002781340880300088022fa0ae05401a007c03801800bc0520260075c415009003401400700300148044018007aa812805402280d003801b80c00520110054a015006802480e0060029002d5409402a011406802480e006e030014802a5c12805702a00d003e01800bc0520260070022000fd07c835419a0bc03e4001f20f4074032418209903c6102dc15e0a70510248114084b083c018008003881a00a004101c00c00410007e83d01d80bf05e027813809204501f3c41d00d806803241840a2050024812208a0440120021fe0f906082e015e0a00207f83e41d00d70648304132078fd078830417c0b004c8103fc1e20cf0668304160070d706a82e0132094044021c031c00c004001f40c205802801340820380180082000fd07a03b01c00dd06a03301780a103e0172f20a804801a00a00380148080022008ff07883041780b8058010007ffe0c105e02e01600a00207f83f41820bc05c02dc160040ff07e83d01d80c104f027012408a03e4a01500a503400e00600290134001c20dd06d03541820bc05802bc1400920450102980cc03e815409a049008ef83681820bf05e82481159809003e815409a04901800800220088003c41d80e8068033c1600af,0x1db41d5e1cd41c701c1a1b901b061a6f1a4019c3193818ad184917d8177416ea164615bb154b14a7141013ba132f1298120e119d111310ee10650fe80f6c0f150ebe0e680db60d2b0ca00c130baf0b220a8a0a3309cf096c08e1085607a5074f06ec0696064005dd054604ae043003cd0377031402970233018e013700e100640000))))) else (if page < 31 then (if page < 29 then (if page < 28 then (0x78030010007d038814009e04101c00dc05fc20cd05482801220880084001e20e106c035c19e0a003070033010006c030816c0a004f0268080019fe0fd07a03c41cc0e406102f014407ca603841ba0d506601b00a004d0220033c41d00d706683241840a204c8248114048fd07c83d01e20d806482e00f1f20f0074038019a0c9053826412409004502201080500247c83c01520990308144023c00c003e81e40c205502801040700300105c01e008003e81c40d00610180047f81e00ae04001fc0ec071030815c0a003e01800bc04de00e004001fc0e206803081700b0050027f0033010006c03081700b0050026811004000cb083c018008003881a00a004101b80c0041fe0fd078832415e070c004801f40f205002080e0040011006001f00120080028012408203c01b8080022005a603300b8050026811004a00c8003841b80d80680264082021008e00240100071026810407803701000440119c09e048023c10c04f008ff83e41c20dc06c033c19a06088830010004101b80bc0400198003f41f40ec05e01f00ba055026d0018008002080dc0600250106002d810007f03c810406e026010005ba01c20cd06483181320880245c01e008003881b009e02f008ff03c015c08003f81e40ec071034017807c030017809a800c004001040700370178083fc1fa0e6072038419a0c205e02880f9fe0fd07a03981c80e106102c414407ce006602000fa06102a8134092020008c001e20ec074038419e0af8003e41e80f307403601700b78003e41e20df06e034019e0cd06481c0099fc0f406f83701b00d606a833814209402b815009f0007903c41d80e807203401840af0517c83c41c20c904c824411c08803863906101fc0fa07b0217c839c1700b70548220051c00cc04001c40c205502681240400118801b40a0030010004401c008fa07582f81780bb0595241e008003881b80d0050c004001fc0fa071034014008203001780822009003681400600110070022200e105082640a00300088030011100788384132088042814006002000880300118009003e81e409a04902080c004001900880236816e0b005782a814c09c049023811402eb082700c204d0208074029e00ae04802000e205002780bc04c020008f80240100071034014009e02f0100044011e00c004802000f20710248104032011f004802000e2068028013c06002f0088030011ee0b703c81df0015c08003f81c408203801800bc04c0200075c01e007903881b80d805002680c0023e009003c81c40a004f02680bc040011a6032418a08503881700aa04d008f8030015c08003f81c40d004101800bc04000e,0x1dfb1d711d1b1cb71c2d1bb01b321aa81a451987193118a71836178516fb166415d915901506147c141813a7131d12c712641200118f112b10ae104b0fe70f360ed20e550dd80d5b0d040ca00c150b710af30a830a3709e10964090008b7086007d607720701066905d2054804f1046703dd036002c9029a02030185010800970000) else (0x3fc1fa0ec07303901b80c206082f014407cd706482e0140099044021c031a00b4058028011008501a00435016809c04a8248108055002c001fe0c105e02e016003f01b80bff41e80ec06082fc16e0a104f027012408a03e4001fe0fd07b03981c80cf06102f814407ee004802000c205502801340920300100044011d20c905c029014009d04c822010a018a703380fe071030814009e0460077f83f41820be05c02c0141d00b805a02a41440a004902281100340140043fc1f20c105e02dc1600a004cc001fe0f907303901bc0c205f02bc14409e04e024811407ea4032016806802c01540a00340088016d010c08401a5c01e007f03c81c40d8068017e082f01700b405802800fc04001a7883841400910440214021c009004001fc0c2058028013c05e0200088022000c105e02e016007f01f80bef80fc04001f40e805c018f0033010007d03081780b004f02681100190007083541a00cd05002640c10007883a01a00b003e81b7fc1e20ec074030415e070f1074033c19a0b005781c3fc1e20c105e02bc132040e806c032418c08802a811400b0007f833c19a0c906082f016009c04c823810e04e02070024010007903081540a004d0180080022007be03841ba0d504001f40e806c01e5702400e2031ff07e83841ba0c105f827012408acc045021c0aa049022e682c01400910470220021e00e004001f40e206803081600aa0500180082e20e004001f40c20550280124041fe0fd07a030417809e04e024811406102e8136aa038019809004502000d806102e01600a004d018008002200ae806c033c19a0c9044021c091fe0fd07603701820bc04f027012408a03e78038012008003881a00c205c02c0140040011004780240100071036014009e02f008803001155029a08a04201100480140060028011fe0f907403601ae0c105c01e2980cc02e013c09a04401ec001fa0f407602f00c205d026d54048823c11404f007802bc01c008003f81c40d006102c014009e020a603300d805c02801340880058003f41f40f405e01840ba04db88380100079030815c0a004f01070033010007903601840aa050026808000be20cf06102881400920488228110010e006601f40f20610268124040005f1070828012208e0440042e20c0040010406e02f0100067c419a0b00488238110010e006002000fa06102a814009204101f00c0041980b0051028012208803881840a2010cd06482c012208e0440042980cc03781b00a004f026811c08800ca0030010004101e00e006e02f,0x1cba1c301bcd1b6a1b071a9619ff197418dd186017ef17991702169f15e01562153314cf145f14091372130e12b7122d11c91172111c10c61070100d0f5b0ec40e530e240db40d6b0d150c7e0c0d0b760aa80a4509bb0917088d080d07aa075306ef0696060c05a8054404d3044903cc035c030602a2024c01b5013800e200640000)) else (if page < 30 then (0xae04801b80a003e017809802200e00600222009001800940400110070023c41c20b4050022010c03400852019006802c013c092011004001efa090028013c05e0110060022bf03c41c20c2051026412408c0450043801aa0c805c02d01480a004c823011008504001a00c205c02c014009e04101a001f8019808003e81840b005002681100400118003fc1b40c105802841320920450103f01c009004001f40e806102e01600a003c01000440110007f83f41f20f107403901840bc05802a414407c0384001e20ec07402c00c2051008cb815c07f02780dc05e026008c001fe0f907883bc1d00e406c03541840bf05c028bf41e20e607203541820a104c821c0f9550220090045014005e0200088028011fa0f107303901aa0c104f027010e07ca403200d0058028012408c005f106482c01400910470230111d00d806a832418c08802c8117f41e20c105e02e01600a003e81c75016807d03c81d75019807d0308177a01c80d806a032418c0a204f02701100870420123c41d00d806a83341920c60446c03541920c206082e01520a2050024811408103c81c40c0028bf03f81ac0b604001fc0f206e02f00fb3012007d03601840a004d02200c00400110047403601aa0cf066832418c088fd07c83041700b005002640f2019f0070033816808003f81c40d006102c0140068020b005782a814c08e03f81c40dfd00d806783241880880247703841ae0cf064823809de00ae04801c40d8068028013c07c02f0088022f80fc07c83601aa0c404a02000fa07a03601840a803cbf03f81ac0ce05b02d010007f038810406974014409e04e008ad302700398d0168034aa811004802280a00300178080032011aa035016808203a01700ac04402100f0044015fc0c105c02c010e0810388184081680b005002441100870270130069dc0de067833418c0af043813abf04401200870280124060020b804b81e00ae04001fc0e205001b80c005e026ff07e83d01d80e607203081820a203e4b815c07102780f806002f013003ac00e004001fc0f606f03081700a00208003fc1fa0e606103041700b0054829c14409e04e0248114086020001ef810007e03841b00c905a02800f206c02a81040690007303841840c105c02a414e0a2050024811408604081e40e3c20dc06c034019e0cd063831014006002662029013a0990440217b01b80d006202d011804c01a7f02fc1520a704e821ee20cc036017009e04d0220033e01900b403881a4069d80e1067833417409e04e024811808a0265301ba0cc03881540a004d002d301ba0cc03601540a004d002fe83e41e80ec066830417e09e04902280f9fc0bf05d02d815c09e,0x1e4c1dc21d5e1cfb1c8a1c261ba61a9a1a10199218e1182f17cb176716c2164515c5154814e41481141e13ae137213361292122f116410e6104f0fec0f7c0ed80e750e1f0dc90d320c800bf50bb60b910b6c0aec0a5509e50975091208ac08140797072606a805c2051d045103c7037e031b02d2026e0225019b013700d300490000) else (0xaa8110067033012008a03880c004001100444019c0cc05a02b812409002800d0052011a401a00ae055028013c09a0490047402e016e0af0548290111710420110052014006002000b8008003401040780370148090040008003d0018008002080f006e02f014e7833415e0a00488222000ff07e83e41cc0e106e03601840a2050024811407c0307c83c41c20cd05481e4053dc0be05a02c015408e01a00bba01680b0054826411008601a00a404f0007e83d01cc0e406e030814409e04e024811407cbe03f016807902a813408203488821809e0490130058022008003f883841320910440214021fe0fd078835413c09c049023411407caa8148064022810c06802c013c0920110050023fc1e20e8070833c0e1fc0f606f036018c0b404b01e40ee034f907883841680a90380130069fa0f10708324152070d505a02a413208804301300695502200ce05a0240114034018008002200a0040016aa044019c0b40480228068030010004401800a0047403841b00c905a022010e04e02400d2200e1050826409a04901800a4023e20ef06f830010007f03c813c08203c01c00dc06111043011806e02900c8038010007c004802000c204d02080f00700300088022ac0d603c81780b005702300dc02dea0e806c03541920b805002641100870240063bc19c09002f014009e04d02300bc02200c0047883841b00d706482a41100870245a021c0680048003fc1f20f107783a01c80d806a82e010ffc0f707903bc1ac0b6fe07b83c81cc0d605b7883841b00c906202a4110048b803e41c20cd05482000fa0710340140061fe0e105f02bc14009f04b021c03df20e80548280132097048821c0210007883b81d00e106682c2000e106a82d013c09c04902280fc07c03c00d3c01980b4048021c10007103400d0052020008da02480680290088026d816809204300d00520278802bc11e08702800c002200c0047e83e41d00e106c0354170078b605a0104072029b404902280680290088026fc0fe06b033816c0b404001c4082034f00670330168092048022810808003881b00a004401a00a4048014008d001800b605a02b810007d01a00c0053b00d506482d01100870388144090034008f083601840b805a02c01440a004c824811404801a0060021f20d806a832418c0a9044012008b48064015c0a00490230110032008b8821009a0490120050010005b803c01000710340134092030f107083601920c60548220091680870148096b812006e028013c09a03e01780980220088802400a004f0178044018008,0x1d0c1c7f1bf41b831b2d1ac91a3f19db199218d3187d181a179d16f81694162315cd155014b6146d13f0138d134412e1123a1193111610a510010f900f060e950dfe0d670cf70cc80c3d0bf40bab0b480abd0a4d09dd098608ee0857080e07b8074706e406a8065205d404ef047103e7032902b9024801e40180011d00ee00640000))) else (if page < 33 then (if page < 32 then (0x2000ff078836c19e0cd05f02300fc04cf007001fc0e206c030817009e03001078024010007103601240520200088033c01c007d03881840aa0490148082800c003c818408203e0180066980cc03601840b604f0268032e00f003c81c40d80500248106c00e004001840aa04d0248082c00e004001840bc0550268126c00e003e81c40c205e0268083841ae0d506783341400608003c41dc0ec0708324153fe0f907b827812e08600b76033c19a0ca06482140997c0af055025c1220870174a01500680148098022005a503280d405a027012c0854406201900a804c0240117e41e20e506a8310149fa0f10740340182070d7064829813208e043f5036819c0cb061012ba81b40cc0658308095b80bc050027412808ce605b02b814e0860137302d81500a7043009b901a80cc06282100899c0ae04f023c10c00ed605b027812e08600b6a02d013809804a8053f01e00ed0750390199e00c005882b8150090d506482ac132085e106483041680920440214068010cc04801b00b804f0268110060011004001f6019e0c505c026412808f044021c0aa0300120080022008002d7e070832418209204602200212807403081700b0054829014409904902280d003801800a40480088003dc1ea0f107403401840b005101c2e007f03e81c40a004f02480a7e41c20d006082a413208a0440180081fe0ee06d02c015e09e04e024811c08a0176a03041680a904e0254108041014fe03c010007d03a01c40d00550268124078030e0614107e03c010007d03881b00b805502800f0060029aa814806402140d0055028013c0920290057c03741a808003e81e40e806802c015408803800a5201ac0ce064027813808a04382100d005802a814009a04902200a7f016807903a8156000e106c034014005d02a8136520c0040010407803701780a7841800a904c810405201197033015c06e01f00c002200e006c4410c057027809802c011004001fc018008003e81e40e206e0340104070030010738324152096047022010ffa0e106783341680a003f0180069fc0df06d035819c09ed806a031c1700b404f027013208a044021c108018f907083001520990400104052021008fc83c41c20dc0648264082021008f3035819c0c706102d010c034d806a02e016809e04e026412c08a0440210031ee0ce063830812e084,0x1a961a18199b191e18ae184a17e61782171e16ba1656160015a9155314fd14a7145013f913a21359131012c7127e123511ec11a3115a111110c8107f10360fed0fa40f680ef80e6e0da30d3d0c640be60b820b050a7b0a0b097408c00833078f06b6067a061605b2055c04eb047a03e3038d031d02d4023001b3014300e000490000) else (0x1d00c205802a4144092047823411408804200a3a01b00d006483081700a2050026412408a0240062aa03a01c20d80668324114088024004401a00ad806a02e01440a004c822010e08400c0056aa04a01c209904501a007003701800a402200af006882a010007103601a0070030014804400b4006001f40f204100c80469c0ce03f81c40c2050027809c00fe20c906102e016e0b0054828812408a01455409402a011407102480e006e030014802ac014009104602200e2061028f403841920a004c82441100870240042800e0066030010006c03081700b0050026811008203e0180083a4192069014c001fa0eb06e03341920bc04601f00997007c82a40f207103601840a0029e006c03541920c005c02a41420990428080031fa0f907a83a01b00d006783341920c406102881180880428132bf04401d00d806683241880880280120060020006001ffc1fa0f907a03981c80dc06102880f9680a9050026410c07102800a4029e009004001c40d005001c00a404c0240100044011e009004302000e2068028013c0920300130058022008003e7032016809004281a00aa05001c00d0060029013004400f920a9051028012208803881840a37c07e02d00f206c02e0154082034e006002000c205c02a814008203c01c00c0033fa0f907b03a01b00b803c6702000fe07103601a00c2050027811806000eff07e83e41dc0de05f02dc0fdfa0ec06702c014e0a404e823c1180860074001fe0fd07b03b817c09c04782140fd800ae04001fc0e204101e00e006002f013003bc01820bd05a02000f207103401840aa05001a00c3241680b0050022010a04c01a0042200c1054818409a04902080a40230007e83d01cc0e4066830814409e04902280f9b00d005c02d01600a004c82480680180087e83b01760b00578290119c20a904c80a7841680a904c80a7dc1d00d806b83241700a004c822010a04800c7903681a80d30297903681ac0d30297902e81680b30195082440c2021aa800a0030012e415007901cff03dc0f2077f007481e40d3f20f503e81d7fc17e03f01bf883bc0df5f8120010d605b025c11e037e0066030010007103081700b004d0220104070020e806e033c19a0c906202441180880260120021e00c004802000e204902080e00520200088023c015007103601a00a004f01c00dc05e0290047802a0120071034013c07002f0148080022008f0054024010007103601400920290130080023ae0d506102e01440a004c824811408800c78038010007f03881b00c205802780c0041a00cf06102c01440a00490244110010,0x1d6d1cd61c321b981b0e1a7419dd19861915188b17fe179b171e1652162315a51534149d13d2131e12a11231118d10cf10110fa10f300e990e430dac0d490cbf0c410baa0b060a960a25098d090308ad087e084207ab076f073306f706c8069606670638060905da05ab058905640528048403ed035602bf022801910107007d0000)) else (if page < 34 then (0xe106482d015209904280d00217c07e03841ba0cd05a01e40d805502080d2d0148099046022010a04d02481140694009703001680ae040010407003701a00c0022007e106802d01600990440214068010b883c018008003e81c40d806a02d014009e04101c00dc04802200f007001800af505a01e40ea034c005a02b8120080038813c08203801b80d004140060020008203b01c00dc061fe0e106e02d014a09e04e01f0069e00ce06482d81680b0055029813208e04382000e204d02080d005c011e807083601800b805a022010e08003c81c409a04802080d00510007e83e41cc0e407083541840a204f027012408a03e70833c15e099048822010bec0e106c02dc168099024811c068007cc060d05d02d00740348883c01680ae04001c40a004f01a00c004c00eb003801a00cd06202d0118080030815c0aa05001a00835816806102f813c0697807c01f40f206803081540715f81e20cf057822010a010b0038010006102a814009a019008f8033c12008003881b00a004f02580c002200c0044a015e0a704380e00600290120023e41d00e106483181220880247802b815007103701b00d005001800bc0520260070023e41b00d006483101840b005702a414e0a204902281100280137c83a01840b705802a412408a04400a3a01b00cd06483181700b4058026412c091047022811008400c5802980e006601840b8058028013c09a044010003e980cc030816c0a004f0268112000ff07e83e41cc0d506483081600af053028811c07c0177e03e41e20ef07003341920c4061024411004c0248047bc1b40cb061023c095de0da067032c18404ab082100aa0440120064018008002f883a019e0c9057824411007000855407883a01b00cf066832412208a04401c002000ae106d834019e0cd0620132aa04a015006801c00a402e00a0040012aa009c02e00a002554094822810805502200a40320110050022000f1076033c1920a903857e2aa058415009003401400920380148080014008aa802700780280095502500f904c82280f206801780a403200ae806c033c192088026811400bfe0fd07a03c41d00dc06c03541920a9044021c0f80480144001e20ec0740334122070e106b833c1920c405481238419e0af05002441180888003fc1fa0f907703b01cc0c906102f81600af051023810a07c01778833819a0c9063830812208c0248046ac12806b02a00ec06802f01600ae04601800a4048008003fe83541a00cd0620230099d00d806803341920c604402173815c07f037015c0a004f02300dc05e026008f8021810007103601a00a0046018009802c00e004001eac0d603c81cc0b005702a811802d1804c016006e02000c80500110007c83c41d00d806803081700b005101e00e1fe0f9073832415e087ff07682bc14c08e01770832415e0a00488230110087,0x20401fdd1f521ed51e301dc01cc01c841bed1b891b191a34196918b7186117e417981700164e160515a1154814d7143313c2135f12ae11e31166109b0ff60f920ed30e220dd90d900d1f0caf0c080bb20b320af30a660a0f09680929089c0839077b072406ce0678059f05220463040d03aa0313026201f1018d00f500ac00630000) else (if page < 35 then (0xff07883841b00c105a02640800349402a007003001580a404c0089483fc1f00f107083601820b404c810406e0348003c41d80e104881bc09e02fff07883841b00c105b82d013204101a0046500ff07882f816e0b405802a815006801c00d00520088003c41c20bd05a01e40d2034014ff83c41c20d806783041680a8050024008203801b80d0052011ff07883841b00c105a026412204101a0047fc1e20e106082d013209102000d0023fe0e106c82d01600a004c824406e034008ec035019c0b4057028814009e04e026411e08800c003bfc1c20df06082f412408a8804001fe0f106703301820b805a02801200340148046200ff07c03c41c20ce06082d013209001a0046000f107083341920b003c81a40530007c83c41680b0028813c0680119403fc1e20b4054023810c06801c00d0052008c005402400f2071034013408203801480800220088003fc1e20d905c02d013208803000d2aa03e01c20d6064026411407902c015c0aa04901c00dc052011005001e000ff07083341780b404f02700f8034ff07082d013207901c80d2aa04a015008a03c81a008202f0148028011e20e105a028013e08801a004264068028ce06601840b6050027813408c0440075a02780b403a01a0078039c00c004001fc0c2058028013c08203801b8082c00e006b033816808003c8184068020008ff02d00c205f02780d3f41e20e8064830016c0b405782000f2070030813408203801a0098022007e0064831416808504001e40e204d01a00800231005a02bc11e08402480d00600118003f41f40ec05e02d00f805401a68033c1840b005102481220880308104043550220090045018409202f0100044015d00bd05802a414c0880147f83f41e20d806b835418c09e04e025812408a03e015b0014209904882000c205e02c014008203e01c57e088024009e0490178044010005b4058024411008703881840a2034f106682441100610208087e41700b605a02c015c08804300d00515f82200900388184060020006001ebf033c1840a905102481140880428184082021f0070837c19e0b405702000f204e0268104068011f006002d015c080036013c08203801b80d0023fa0e106482d010a04c01a7f83f41c20dd05f82bc12408aff07e83ec1d00e606e83241840a40510217c01800b4054829c10e080030813c08203701a0083f41f20e606e03081780b405101f80f8034f006002b8100071030813c08203e0178098041fe0f907303701840bc05a02880f8034ff07e83e41cc0dc06102f014407ccf06482bc152096044021ee00f007402d012208804382000d806102780d0060028f007403241800b40500244110087040014008203801b80d005002000857e067833415208e04400431c16808703c81840b20348883c01800b40548294100079028010406e0340180082fc0fe05a02000dc05e02b810406e034bf03f81de0e106f833c16808003c81b807c034,0x213c20cc20681fd01f6c1ee21e301dbf1cf41c6a1bed1b631ab21a5c19aa191218a11830179816f41676158e151014ba142d13ca13a8132b12d5123e11b3116a10780fe10f700eff0e750df50d9f0cee0c570be40b740b1e0aa10a2e099408f00859080307a00716067205e8055104d40464040e035c0277021e01c8011600980000) else (0x55409403fc1e20e106703041780b4054026412008a027810407003701a00c00520110047f83c41c20de06c030416809901a0046500b405702a0120050027810407003701a00a4023fe0f107083601820bd05a0264068011,0x2bb019f0122007d0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2244 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (9830+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 9830 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 9830 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 9830 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 9830 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 9830 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 9830 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 9830 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 9830 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 9830 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 9830 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 9830 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 9830 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 9830 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 9830 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 9830 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 9830 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 9830 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 9830 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 9830 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 9830 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 9830 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 9830 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 9830 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 9830 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 9830 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 9830 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 9830 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 9830 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 9830 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 9830 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 9830 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 9830 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 9830 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 9830 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 9830 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 4, refAt (2240+i.val) < 9830 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2244) : refAt (i) < 9830 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_18 : i < 1152
  · by_cases hp0_9 : i < 576
    · by_cases hp0_4 : i < 256
      · by_cases hp0_2 : i < 128
        · by_cases hp0_1 : i < 64
          · have h := seedPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases hp2_3 : i < 192
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases hp4_6 : i < 384
        · by_cases hp4_5 : i < 320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases hp6_7 : i < 448
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases hp7_8 : i < 512
            · have h := seedPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := seedPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
    · by_cases hp9_13 : i < 832
      · by_cases hp9_11 : i < 704
        · by_cases hp9_10 : i < 640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases hp11_12 : i < 768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
      · by_cases hp13_15 : i < 960
        · by_cases hp13_14 : i < 896
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
        · by_cases hp15_16 : i < 1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · by_cases hp16_17 : i < 1088
            · have h := seedPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := seedPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
  · by_cases hp18_27 : i < 1728
    · by_cases hp18_22 : i < 1408
      · by_cases hp18_20 : i < 1280
        · by_cases hp18_19 : i < 1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
        · by_cases hp20_21 : i < 1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
      · by_cases hp22_24 : i < 1536
        · by_cases hp22_23 : i < 1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases hp24_25 : i < 1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · by_cases hp25_26 : i < 1664
            · have h := seedPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := seedPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
    · by_cases hp27_31 : i < 1984
      · by_cases hp27_29 : i < 1856
        · by_cases hp27_28 : i < 1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases hp29_30 : i < 1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
      · by_cases hp31_33 : i < 2112
        · by_cases hp31_32 : i < 2048
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
        · by_cases hp33_34 : i < 2176
          · have h := seedPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases hp34_35 : i < 2240
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := seedPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9830, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2244) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9830, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2244
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf00b0805e41e0a09c500518102c180e0921029e838ba014707050051802c40dee070d01b2815ec0bea04bf025c814c402fe019b04794003e0e160787065e81bf40dd206eb037881e9c0a2a017d00ba805e40e1203a1005581b9c168a0d4b04d981c140dda002705ea81bfc098e0161038081cdc0de6082304898248408260e2f029e81c340352053b020580f7c014e06f701b280ea4221e03b904c781bd41022075300078397c0466091904e081d7c07de008c8205c1bb40e0a070d00d481b9c0dd60b4506a581ba41366002705ea81c24098e070b03c3832f40e0206fd037881e9c081603990678814bc0e1e0f9f07d14102e0f0e07370205414ee0f0e0737002c802bc081700470027826ec1ace0767063f83af2015706e7037582d141a9606e904d981c140dda002705ea81bfc098e0701039b81bf40de207a7037c80164015606f304898248408260e2f029e81c34035200af01f5c011c1312018383b1826ea015706ed037c801640dce06eb05a28352c0dd209b303828009c17aa06ff038081cdc0dfa06f103d383c14015601830209830bc138610ad06038359c173e0081003982484152206f680c1c02ac00b20027026381cdc213a10b30619833d4180e07b70023830d40306099681d0c1c2c0f0e051500bc81c2402ea06ff02638058402fa0cbd038081bac168a0d4b037481b9c1fd604e7020682f9c0a6203eb084e81ed4074206ed037983af40df20f05011a8315c01560251007281dac12a503eb8385845340dfa06eb037481bc40efe051500be805d4170a06fe81eac0f541072082b02f583b7c1dc603eb0205414560e160af7065e808d404660231038083a9c0de904d7837381bac168a0d4b0374826cc0dfa06f103d3810dc085a0435037f81c0c02b60edc8262c2d140dd606e901f380fac131607db0897828e40e0504bb837581bc40dfa06e901ea8401416e207a903d381eec069a035f02628407c04ea0f59025d82dbc0fe60c1a8264c07040e0a04c500e181c040dfa06eb037481bc40dfe08a3055781034091a07d1067e40b5604e601db016a412860f3e0b9a8240c0464010606eb05a28352c0dce0487024081c0417be02a586068408a053f038b037581bf40dd206f1045582d141a9606e708a682cf402ae029b0307818841df20aa104d840a6e0dd60b4506a581ba40dce0acd04ac82d0c0e010299815281c140006070900d581bdc07da03d508a681bac168a0d4b037e81ba40de206e702f1820ac11d6029901c58280c16d60e6b04088205c061a065903378185c0e1e0aa105348384c1cc209b107a9812840e0601c3077940a660006070900d581bdc07da03d508a682d140dd606e902f1820ac202a077f0590805cc0536070302a480a7c05320b6b056e8347c1dde0817038782cbc0e020d1d034583ffa0533054901f6820ac07aa05e3000181c24164201ab08a680c340cea0673033b80a641a3a0d8b03808174420720515023ec08141489029f85a28405402e603ed01ea82c84229a06eb06a581ba40dce029f026482bb41dc20b6b02fd8327c0de9026d8415809b2053706f701f6820ac07aa05e3000181c24168a10150590845340efe02a50382806ac0dd60d4b037481b9c1746029f008b811f409ae0b8b06c5809b605360299013680c3409a904d7837484534168a101503bf81b9c0dd60d4b05d18045c0e120173037e81bc411d601ab0415826c41ea60ef90597819bc09ab0d1f0387411f60aee067f05c583d72054b06f701f680f540006070908a681bac168a0d4b037e81ba40de206e702f1820ac052e0577015280e2c202a077f00b980eb411d6067f033a81a240d1a053b05c582b741dde094d0730826c41ed20b27023e84142075b0003038482d14054a038b080a805cc0702037501c880a5c0aee03ed08a681bac1a9606e903738178c105610a901d68134c0e1e0d1f044c81a9c118104d3817e8234a075b0b45080a81dfc0dd60d4b037481b9c0e060ba3004182ca410fa0079037a80eb41e0a054b0266c374c117102a5814b815dc0006070900d580fb407aa114d02f1820ac14060b6b07358200c061a0699033a81a9c0d42070f07cf845d403820209008c80adc191a08f7038081a941a3a05d5038181a6c02ae0202814bc000c0e1201ab01f680f54229a06eb05a28352c0dfa06e9037881b9c0bc6082b014b80a84054a02c502648280c16d60e6b0401820dc1eca11750380823ac0ce20673032c819bc1a3a0af1038183eac02ae0fa48264c0a7c07da114d037582d141a9606e9037380e440716101503bf805cc15da0ee105d1834540dea07030248c0e8c124d029781f680f5400060709037581ba4105610d90387820e41a3e0e6b018680dd407020cfb014b4000e229a06eb05a28352c0dd206e702f1820ac071e103100018133409a604d5026481c140dfe070d059e8454c04520491037b8280c16d603ed0401820e422ea070f07cf80a8405fe0d548248c188c229a082b01c78000c09a604d70264813340e0a04d503868454c0dfe0229024881dfc0dd206eb05a28352c0dce0b3d03838455c20ee10230041804641cc611630671805d41a3a07008311c20ac071e000302698135c099204cd0382813540e1a1153037f8453404520491037e81bac0dd206f102f1822ac22da062308b584564093f03d5037b412460dd206eb05a28352c0dce114d037f82cf4206206fd0378840541dea08ab024f840041ec207cb03e683bec229e0b63038181c041c7606f500a783e84063f011905944000e229a103101c782d140dfa06eb037481bc40bc6082b08bf81df409221015077a822ac093e0e0f08008206c102e0efb05b180c7c0f7a0703050183c140dea0b51037b801a4017a117900458026400fa007f000181bfc20ca10688248c453422fe077d081880e3c0dd60b4506a581ba40dce05e3041583c6c22de1177037b83c7422e2070308c08461409fe11870041845ec07c2115f049784594163a0a8302488375e09de0dd688c3c1c0c0dd6114d037483c6c0efa103105a28352c230d) (ReplayFast.packedGroup 2 0x270051c10340e09000f837381ba40dd60b4506a581bb417aa070b03c3832f40e0209b3039b81bf40de207a7021a81bfc081a041303828009c001e070900bc8016c034e051501258144c0ece09b900fe4003e0dce06eb05a28352c0dd209b3037681c14004e070b03c3832f40e0206ff023f82f540e6e06fd037881e9c086a05010263802ac0a2a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6e9037582d141a9606ed05ea81c2c0f0e0cbd0380826cc0e6e06fd037881e9c086a000f04aa805d401de0767028a814040a260709002d806b403fa020f04dc8044402ff) (ReplayFast.packedGroup 0 0x88c1c2400b601ad00fe835ac0f9a0483084981c1401df00ed085c4003e0dce))))
def a0 : List (Nat × Nat) := [(1,0x3fc1e20e106082d0132034), (7,0x170078035c19e0c505a026010808003f81a0068011), (81,0x19a0c906282d00a8034), (85,0x3841bc0d706a034019e0c606002d013008404001fc0d004c02400d0060011), (119,0x161042015409202400c8030010005), (136,0x3f41e00e006783341880b404202000e206802f014009804901a00c00480190088030010005), (191,0x66832418a0b401a006402a005), (193,0x8c821008803d00a0030010005), (310,0x2f00f8078830417c0b404c81e40ec0680308160070034), (331,0x1fe0f8078830416e0b404c81e40d005502480e0068008), (332,0xff07883041680a904c81e40d004901c00d8068008), (333,0x5201e20b4050024411808803401600a004f02480d0020008), (335,0xa403c41aa0c105b82d013209104601a00c20580278124082034), (338,0xaa811004801340920300178044014004), (362,0x17e07f02000fe07a03c81840ae03e), (399,0xaa814905402280d003801780a4014008), (464,0x2e00f006f035c1aa0cf06302d010e08003f81a0068011), (470,0x1fe0f106082dc1680a804c81e40d005502480e0068008), (490,0x3f41e20e607203541820b704e026410e07c), (501,0x300130084040016008804101c00800320140088030010005), (574,0x88838010006102f016009a020), (576,0x129078834419e0b404801a00b004901a00c005e011), (584,0x7f833c17c0b705782a405c00f), (591,0x1820b905a026406c034), (592,0xbe03f010007d03d018409a03c), (605,0x1fc0d706a830416e0b405002640fe07903b8158068018), (610,0x4401b00d706a83181820bf05b82d0138096048015809203601a0044010005), (612,0xf106b82d013207d0308174090034), (614,0x3b819c0be057829813c090043013c05c011), (617,0x16007001f40f206102a8140092020), (618,0xf106082f81680b004c81f0080034), (619,0x14806b831c1680840340160068011), (650,0x2e00f006f033c18c0b404382000fe06802800d0060011), (1771,0x2000e106c034019a09d04c8104042011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd4b0373814e4105a049903658296c0e1e043b050a82d8c087e05f1037a804cc0bd71151037c410ee0d96082d029c8126414b6070f002f819fc045201ab03628144c0bc6063b037581bc40dd206fd046882d141a9606e70332810f40bd60b29043e82acc0dea0abb085b81c440e06015700ee807f4040e02130160817b40e0201c303cf838440562102304d983b540e5a0731021d81f2406ce101703be8232c0bf305f1037c417b60a2606c500d5818ec0d960539037581bc40dd206fd04688017c0cfe06e702f1808a4168a0d4b021e820b409320a5b0387819940bd60b29037a842dc0e060157055d81c4403ba01fd0109821f410de0e0b02ae8181406361017021d826c20bd706cb03628082401ca044103808251c0be206f9029dc1df41755044180d5832a2087f0499041681bac0de206e9037e82344168a0d4b037384004159a095905b081c0c0e02073f0614826ca087b00ad005881be4071606ec821dc1c2c093206eb037881ba40dfa08d1003581cd40dea0abb085b81c440e06036580ee804fa00bf063b037581bc40dd206fd046881bcc0a7a0825086480d940b26005f038582c7c09320815040d80d1411960b9103df819a41611005f88a681bb40de6036501ee81be400ba06eb037481bf4104a053d037882344219206f70053806ac0d8a051302f1818ec168a0d4b03738088c02e20143002f8095c04ba025f013383fdc12b6090b0877802f4017e004705e981d1c006a0039037a845241362070705f781f6401410365837581ba40dfa06f30412814f40de208d10864818ec126e092504be844a40f7e032d07028012c0e010143837981bf40dd606e9037881e140ef606f905f481bd200bf0171011181b2c229a06ed037581ba40dfa06f30412814f40de208d1086481bdc014e01ab02898178c0c760b4506a581b9c18f2024b038081dcc0ece076d0247831c40f9a005f00a180124006a003904d88408c0e0e042d05e48132c0146045080a1c1c04035606c502f181bac168a0d4b037481b9c040e01fb035d8116c081a0413020881c14136601278013826ea009701ab02f181bac0de206e9037e82344168a0d4b037381104087a0499038580d94204609b303e48049c229a06f3037682094219207f5037b8282c076a00a7001a8193c07ba004b037c8095c0283078506014049e0dce06eb05a28352c0dd2036504d981f24091207030811803ec0932070b03ce8088c0876043f00b1806ac0d8a051302f1818ec0de206fd046881e04193a0257012c8097c04c60267008a803a40e0a053b05228080c0cca01c3035d8049c0e1e014100a18159c1c3e023105ac8176c0e21053b833f806ac0bc606bf00ee807640e22070704b18195406ce00a5005881bdc06be06ec81b3c01e40ea60a5705838012c0dd90365824c81c2c0f3a0223024481c0c08760441021f8058c0bc606eb037881ba40dfa08d105a28352c0dce071704d8814ec0d7e01dd00ec81c440e0e057504b1828f406ca06ed037b8029c06ce0781033f83c140aff089b064e414ee0912070300b18144c0932070b00d58088c0d6a00eb02f181cec0afe06c5029d83fbc0e09036788a681bb40de6070b02f181afc03ba01d9038881c1c12c607c301b3824dc07ba06f903c28300c04ae090a82f1c1bac168a0d4b037481b9c18c20b3d02d0c45340dd9053b80d581ad40d8a00eb028981cec1ca6070f02b3812640e160223021e811040c7606eb037881ba40dfa08d10267815fc148a02030332828340c9e05a1029d845340de60e69037680f7400ba06f882d0c1cec0e32070b03b78209418f20f770379415fe0f3a026701078084415ee05558701804520a77070b03ce8088c035606c503c0819fc193a02590133834d4148a00ad005981994120606f88289c0bf4061e03070288c1c3c18ee070a8280c1c2c090e09568263c16a415a504c381b281c340af604c7038580f5c0e1206fd0378838dc12ba0705012f8099c098604370575816740b42085102b18078c0e2203ed06b8817540ba2085904f74078e03b601e305bf4131e0e16070902fc817a40bc2070f0388838dc12ba0e1d03828097c04ce0703021b807f40a2601db05bf413060e16070905a280fa407da06f50388808cc1c3a0af7038180954063a0ea48251c016c00be1015045b80d1c1c720817049c8128a074b0b4500ac8056c029e070b080a80c561c160700808dc038c02360b3a8054c0c6c074a098f038180d94120e0a91040f807f403ba071104ff80fe410020b8905da815540a9603d9038583a2c1b4604368050c1bcc074a031508a681bb406360f3b021b8241c06ce0bc70050802a40df20bb501c28200418860fe2821bc3cec086e042d025fc3b740dfd01ad837582d141a9606e9037380d9415220907037f810dc18c2011380d68044a09730f050378801ec17d60cad04c781bda036301af00d6806c40e1a08af037f4120e0dd606e9011c808dc046206f5038880c6c0a220fac8230c096404be0f77021ac306400f1041f817b80c4c0e22050303844102e0de60781037582d141a9606e90373820a4105a081f037c81bd418ae0237048440cb6062a082501a240ca6063a032d0194840541c7e001c81efc31841e1903b9820f81f4408c103a182bf8293a046b086905684069e1e7607a50375804461cf207048055c08d404660477019481bd2001f070b03c3832f40e0206fd037481bac0de207a7021a8003c022206ff023f8069c0a0204c701d081454186600ab00b0805e40f6a0ebd011a809440f36070f027680c5e0bda053080d3c04440dfe000f037381ba40dd60b4506a581bb417aa070b03c3832f40e0206fd037881e9c086a09b30384805e415fe005b028a82bdc0e1e0513011981bd40772070500d38223c040e0d6b018b8009c009b06ed00268422406ce0a35037b40ee6065204c1027b830cc15f208ff00cdc1ee41d810111800781b9c0dd206eb05a28352c0dda0bd5038581e1c197a070104d981cdc0dfa06f103d3810d412aa017503b381e6c0a2a070f02808144c0221) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc9d077081c040ece076d002d834bc16ba06ed0382826c4204604d901f0803b40f4a107904de4012e0bc606eb05a28352c0dfa06e9037881b9c11a2063b02898017c08760229033f81c2c02e207810025820a4103e06f9037a802b416520c5f012c8039400ba0c9d057b831e415fe06ed03b581b1c046607010387813641ee60a1903888123c0dee069102ed815dc160a08b705a6827e4164e05d703f883984069608968025c017c0876070b03c0805c40cfe02290289818ec0dd606f1037481bf411a205e305a28352c0dce0c7103808012c1e120b6105b180d0c04b2026104d981bd40e7e0b290075802b401660b97037c8240c0e1d043b802f819fc045205e3031d81bac0de206e9037e82344168a) (ReplayFast.packedGroup 0 0x5ed8183805cc0bc606eb06a581ba40de206e7012c8020c197a))))
def a1 : List (Nat × Nat) := [(7,0xb803c01ae0cf05a026010808003f81a0068011), (37,0xf906482d014009103c8184092034), (38,0x2300d706302d015e098048822010e05801a0080028008), (47,0xf906482d01220790308124068028), (80,0x14808c03681ae0b4057828412208703401600a003701a00b8050020), (84,0x2c00e006b82dc1680af054824411008704001840b005001a00b8050020), (85,0x3781a00cf06302d010e07f03881bc09c034), (136,0x6a02d01380950490210068005), (137,0x14806401a00c20500248118032008), (141,0xa08320130058028012408c0380100064010005), (147,0x119042015408802400c8030010005), (160,0x5c01e00790388134092041), (161,0x7c83a016808803880d0062028), (205,0xb005782a811c08904381fc0e206f), (211,0x1a80b404e025410e034), (214,0x14806b82dc1680a6047022010e0680308140068019), (216,0xf106803181680880308164068019), (241,0x7b035c1aa0c604b01fc0c205f), (282,0x3ac1b80d0067833411804c), (394,0xf105a02c012208e0440130068010), (395,0x7e83841bc0dc06c0340182060), (404,0x57e088033c11e0870388140018008), (406,0x340152091047023010e010), (434,0x14e06701fc0dc061028013c08c00e), (435,0x12808c03541920b40540230110085034016007003401800a402c008), (464,0x7983781b00d706a831816e096), (466,0x5a02c011c088028813c092034), (476,0x3b01b80d50680334194085), (495,0x15502900c8045015c0a0049023011003200a), (517,0x5a02c415009103881b00d005002780d0048019), (527,0x37c1ae0b404081c4082034), (538,0x29012806402a00d00500248110060029012006402a008), (539,0x14806b831c16808703401600a0034), (541,0xf9078832416809103c8184092034), (542,0x2d014209103c80e4068029), (543,0x5301e20c905a028012207d0308124068010), (544,0xb003800fa0790308134092020), (560,0x5c41900a804201a00a004902200c005202400c8030010005), (577,0x6f835c1680b004f027012208703881bc09e034), (593,0x15f81f20e006703201820b805802381100610280100042019), (604,0x12806b833c1680a8047022010e06801a00c0052008), (607,0x14806402d00d00580280118068005), (608,0x7803801820bf05b82d011e08704001a00b005002480d0060020), (609,0x7803801ae0c105b82d010e08003e81e00d005802800d0060020), (611,0x8003fc1fa0f6075837819e07e), (640,0x7f83e41d00cf06482d00e0034), (648,0x8003e41920b404881f00e0034), (649,0x7c832416809104081e40c2034), (669,0xa003000fa07902080e0052020), (682,0x29814806601bc0d806802c014009e04d0248110018008), (703,0xf005401e40e206c03401840a003801800a4048008), (720,0x5a00d0050018), (753,0x5a0124068009), (757,0x55409403001680a804501e40d003401780a4014008), (758,0x2bf04a42000fd07c83c01920c105e02d014009004401f00f2071034018409203401800bc052011), (764,0x2020f907882d0080034)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f70388801e403670069002fc026417b10033802581c24092a063b037581bc40dd206fd046881be40142005f029c820b40d9605ef056082a741196055b01cb81c3c102a081b01a2800cc1756077d03bb81bcc0dea014f81e080eda006706eb037881ba40dfa08d1031d8017c105a004b0384812540a7205ef03658156c10360345030282b04071a06ed00d981be4153a070f03c7822040e02081503b98232c202e039701bd8028409a205e305a28352c0dce00e30072804d4029602b900248011c1eca0705058381e9c1366031b03df80c740e760023039081c7c0dea0703054481ddc029e0b3702758275c0a620755035f84524027e0033008481bdc18d60343859481bca00bf06f900508012c0e120495031d81bac0de206e9037e8234409a2070b011181e140612005f00b2805640e02070303e68248c0dea034301c380dec071a0397021d8038c05720859038781e6c1a9a071106e88139c09e2092d0382421660dda0701037582d141a9606e903738447c10e609b3067c8214617920704821dc1be40142090f05d58035c151a070f03b88176c22a90343802581c24092a06eb037881ba40dfa08d1031d81f34124606f503858088c09a205e305a28352c0dce00ad062a837f41992070f059481c440f3600af812c8331a00bf06f9038580c240f0a022300508012c0e120495031d81bac0de206e9037e823440bc60b4506a581b9c00be066505b181bd4015a067f05948096415ee0f0904ae808dc04660701038783e3c0e0500ad837581bc40dd206fd0468822dc0de6053d041282d8420fe03428050c02b4015e05a0802fc1be40e16030903c28088c0c7606eb037881ba40dfa08d1002581c240bc60b4506a581b9c00be114d037981bb40a7a08250864806cc0dee043b012b8097404be0049066b8035c21de00350019800e40dea078d04d881c1c17de06f501bd845240e8600a0821dc1bb40e160223037c81e1406120d53038781bac168a0d4b037481b9c1e120ff303808447c0ee6076b04d9833e4196a01ab8382802ce01c60bc8802fc0c240f0a0223033f8317a009705e300598144c00be043b0025808a40cfe070b0332810f402e2078100d581fce18be06f880d5c02cc00be043b038581e0402e2004b021e819940cfe02290289806ac0bc606eb05a28352c0dce0699041480e2c0dda06c7064e82bdc18f20aff03b381c040e1e0cd3041c80214009205e9069781a94006a07b9838282f24204506a582f4820e40dee03d7035241b1e04ae02590362c0124073f0d350858402ce035606c502f182d14202a01730059814e40d96039f03328018400b606f90376817c41056114d04ba80f8416d209470590808a40cfe081903b881c3c0e020c2d017e81e7c03860739038181b1c0f6e00a501448262c1dee02b083dbc1dfc0dd60b4506a581ba40dce0d370386c2ca4131506c7838182d14202a020900418080c22ca114281cfc02cc0d96053905a28405402e601ab036281bac1a9606fd037481bc40dce06230386845340de606ed0490843240dee00a701cf81be4061a0783036381c3c1756078f00718376c0f530991081141b1e168a1015037c81e0c0a7205e305368296c10da05e503808121c1e8a070303b881b1a073f06eb037481bf40e1a00b30311814e40de206f3049084324229a06cb05a28405402e601ab03628178c0d3205f101ee8251c126e092505bd82c8c12720409038081bd4225207f703f381de4073e0b2f074783bac0e1d070d80598188c0d96053905a28405402e601ab03628178c0dd60d4b037481b9c0452067f03bf819640be20947038082cbc1782070f0041820e414b6086d024381c0c0d8e02f1014781c44165206ff865581bd20d8f05e305a2840541782020500b9839c414d606bb838281a9e0ace0e20832cc2d14202a077f064181be20c470b45080a805cc0bc6076f0413820ac0de606f901148320a016706c50311802cc0cca065908a681bcc10460b32832cc2d14202a01730362806ac0e16022301838178c0c4600b30332838ac0d76080b040781e1c0dd60d4b037481b9c0cfe05ed032c81a34103a06ed06f482bdc0dea038101ba81c3c0466064f871681c420c470b45080a81c2c0f0e02230183805cc035606c502f181bac1a9606e70311819fc0bda0699032c81bb407c2064f005281bdc0d1606650346837a415ee070f02f4820e40d4b0d0f020481c440466098a8346c095411ae0aed059c8429a0d1706ed01f0813640dfa06e9037881bac1146070b01838240c16be0ac7038781c1c0e0a095d081e8070404ce0d110101819de03b607108327c2d14202a0623033f817b40bc6070b032c81bb407c2069903c38088c060e017303758352c0dce064f03328240c0e1e095d0339c096400f20d3503b2819c61a7210228327c1e1c0446030700b9832fc0c9e0078832cc1e1c060e0173002d802c4197e0cd30327c0964010608f5064e4188e168a1015038581e1c0446030700b9806ac0d8a05e303758352c0dfa06e9037881b9c229a06f30376814f4124210c9002d81bdc1aba0d6b005381c0403fa06bf030b80f74126e09250334832640dea112906b9844dc0f7e0703012a835a41601061785a2840540e160787059a81be20167070b018382d14009610150059845340de606ed04118363c0df100b383858088c168a004b080a8178c0dd60d4b037e81ba40de206e7033f817b4103a06f500598228c0dda005b005882f34226d05ed838581e1c0446030700b981be4015a0cc48059c19fc10160b450025840540e160787011180c1c02e605e303758352c0dd206e7037a83f040bda095d012a809641dc20b29002d80294016606ed037b81364140a0b4d01b681c1c13620655007e8183e000a05fb8035827220bdb0699037a819fc168a004b080a81c2c0f0e02230183805cc0bc606eb06a581bf40dd206f1037381c3c0bd205ed059480294016600b1014181bdc16b606ed05a682dac16be03ef04d881c440e0e006b06f3417b60e1e05e905a28012c202a070b03c38088c0bd9) (ReplayFast.packedGroup 3 0x669837e81ba40de206e7033f8208c07ba03c105918101407320ee0804dc1bd400960709037c817d4168a0033080a813440dfa06eb037481bc4009e0083004d802540c0a053d033f8208c07ba0faf0864824dc16460405020481bb40dee11290334832640f860399034883cec17b610cb05e481c1c0e0a0cf7031dc27a40a060ee70388418160bc606eb05a28352c0dd206e70379808a4165103c180b3805d40e0209470385400ce0096070902688178c0dfa06eb037481bc411a2063b024a800cc188a0699041480e540bea0fbd040b81f2c116e0b6300568336c0a56088903d3825a4080e0405030281bd404520f05038181fc40fb603e70541840840eea))
def a2 : List (Nat × Nat) := [(25,0x3e41920b404881e4092034), (37,0x3e41920b403c8184092034), (47,0x12905701fc09e03701800bc04c00e), (77,0x8883e41a00c905a02b81100790248100070034), (80,0xb403c8104072034), (86,0xf906803241680a004880d0050010), (87,0x12907801fc0f207103601a006002f), (89,0xa082600aa04901c0080032005), (167,0xef07402c015e0a9052023c110028), (213,0x2820d405a026009203801a0080032005), (217,0x12905701fc09e03701800bc05200e), (417,0x15502500b405402280d003801a00bc014008), (463,0x15502500a80340124070030014805c014008), (480,0x10007c83241680b00288124068011), (541,0x2800f907083341800b4057027813808003c80d0060020), (758,0x1e00c005a02a00f206102480d0052011), (765,0x171043011805e02900b0038010007), (770,0x9402d015007902480e006802f), (775,0x171043011805e02900b0044010007), (779,0x3c01800b404802000d005001c00d0040008), (785,0xf105a02c41200790308124068020), (797,0x9703841be0d705a02b80ac03701a00bc04c011), (807,0xfd07603701820bc05a027813809204501f80f8034), (812,0x6002d015009003c81a00c205001a00a4040008), (820,0xaa811008003e41c20c906082d015209204801e409204001a00bc022008), (824,0x5540b882a012006802800e00600290088030014004), (825,0x5540b882a012006802801240700300148044014008), (827,0x1fc0b4030817c0ae034), (837,0x1f20f007003241820b705a02c014007903401840b005002000d0060018), (838,0x5540b882a012006802801240600290100044014008), (850,0x1fa0f906082d0160071037810006c034), (851,0x10007e83e41d80d505e01840ba04d), (861,0x4001fa0f907602f016806102e815009a034), (866,0x155025011805402600d005802480e00600290100064014008), (867,0xaa817105402600d005802480e00600290100064014008), (895,0x7f83f41e20e805a01c006802e), (902,0xaa812806082fc1680a804501a007003601a00a4014008), (980,0x155023009802c00e006e02000c8044014004), (987,0x4a01820bf05a02a00d003801a00a4022008), (988,0x2aa04601a80b404c01240700340100064014006), (1017,0x1e00c005a02a0100071034014007003401800a4040008), (1064,0x2300d405a026009203801a0080032005), (1068,0x8c03f41c20c905a026012204c02480e0068020)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4e5802581c24014206f9029c817c4105604e507748199602d60655843781c0209cb00a1037c820ac009607090032802740dda038101ba80a240dea114d03bf802940dee02950147800cc0dd60b4506a581ba40dce0ee10102807f403f60443038082cbc037e070f03828347c10da0567073a4110e0a7206fd037581ba40de2048d04b782db407cf10db038140a2600960709004e81bb4229a077f005281bdc014206f9005a80a24052a028f040e80fa407ce053902f88347c0812070f040c81dc4102e0ee9077682cbc038201cb0380825040e0903e7804e81bb4229a00a5037b802840df203e9040e8012c0e12077f005a80a540526028f037582d141a9606e9037381c2c02f20d5d071581c0407ce0409040c8205c10660839081e81f6c0e1e07050272837a4081a08db012a80fbe163a070281f3c1c2c0e12009d0376802840df20295014980a3c006606fd037581ba40de205e102c781c4412de0ec28058c012c0e12009d0376845340efe00a5037b802840df202950149802c4103a0b2502f8808a60e1601790345402c6013a00b5037681364229a00a5037b81bf40dd206f103758228c169a0e61057d82d7c0e0e0ac7038281b9c168a0d4b04d880db406c2004b038481dfc014206f9014180a4c051e0033037a801ac000a00b10385805e4207a022303888059c012606bf0866809541b3d022382f08279a02cf070b037a8379c0e2100b188a681b9c0dd206eb05a28352c136206f50035813640dfa06f10451814e4167e0ebf00bd812340e060f9507be4026e0e22009b037a4012e013a06ed08a681dfc014a06f7026c81bf40dd206f103758228c014206f90141802d40526028f001982d141a9606e702fa80e3c22a60c6706368314416b60b5f038881fb41cc209b104c580fbc07ce03e9038382bec0696006b000281f6c00960889059f8076c01370dc303854012e0efe06eb02428122c09260497038183df421be070a8019c1bac168a0d4b037e81ba40de206e702f18012c0e1204d100198405401360293005a802840df205f5004e81bb4229a08a301c78319c014a0b5b032a81bdc0d22098b05a680fa407a209b10035800140cfe077f08718273c139a0d308053c1d6400f5009d805081be40dfa06eb037481bc4016200a7037981bdc0a7a092104118432201370b450019840540bc6009b034c81e0c013a114d03768016402ce070b0111805d41861016785a2800cc202a009b004e845340dda0059037981e0c0d32004b03848178c0d960f5504b281c3c1b320700804ec012c0e12016702498027202cf067f011482d1400661015004d81e0c0bc606eb06a581b9c0e16016700ba819ca013b009d033f808a4168a0033080a8026c0f060699002581c2409a205e3037e81bac0dd206f1029c81b2c0bde0821055d8232c07820aad02ad822040e22054d038781dcc0e0202f3038181e3c0e720c0105c68199400b20705029581bb41e9208a3011ec2b1c0ded009d833f808a40096070902f181bac168a0d4b037481b9c0dea0b29012c8059c0926009c80b3c2d1400661015004d81e0c0d32004b0384813440bc6070b00ba80c2418060d7b059a81c040e1e0665062940276045206e702f1819fc0dd206eb05a28352c0dea0b29016e80adc01ca008300198405401360783002581c2409a205390365817bc11961017004e81c0402ce0b8f07be819941eb6052b038882a3402ef02f30880402760096070902f781b2c0a7206f505a2800cc202a009b03c1813440bc606eb06a581ba40dce06b50440830140e0a009d03818056c17460f01033281db418aa0e98804ec405c0096070902f781b2c0a72009b034c813441eb60711054680bcc2202090f0332823a201370b450019840540096070902688178c0dd60d4b037e81ba40de206e7037c817d401360921022181bcc0452077f044b81bd4165202590041808f41056070b00ba835ec0d7e0ee1038781c440cca0cb9062a83df20137004b038481be40bea0b450019840540bc606fd037581ba40de2009b0242805dc09160493038181c040e16079d0111802740de6089b041180f740dea0ebb059181a440811009d85a2800cc202a004b03848124c0e16078701118122c02ee048502f181bac1a9606e90373819fc013a08ab837a82f341ef9009b837c82d1400661015004d8226c0efe0896844dc1bf40dd606e9037881bcc0a7a0be8844bc1be4103a004b0384817d4168a0033080a8178c0dd60d4b037481b9c0452067f004e814e40d96094d044b8312c0f6e06f701eb81022112f004b038481be40bea081d029c81b2c1102070107ec81c3c129a0b4500198405409a205e3037581ba40106013305c78341c0cca070504b5822241a11009d833f808a4168a0033080a8012c0e1206f902fa82074078204d102f181c2c112e02590041802741af60711038780bbc197a0955038081db419e20399000d4225e0e160229037c82d14202a05e303758352c0dd206e70836834d400f2102303b381d941a72024f06bd819a60d4a070e804ec1c2c0df20b45080a8178c04b2008306bd81c3c10720aa301cc80df407120b8f08aa81c020137004b038481be40bea0b4500198405409a205e303758352c0dd206e7037a8026c0cd206f30302808a404b2023d041581c2c02ea0ee10332825ac0a560889004e82d6c0d7e0711028382a0c09de0f7c835fc08cc0c7702ef057b402760bc60033037381bac168a0d4b080a81ba40e1601750770819940c0a009d0379808a40096070902fa8134407c203d7037681bdc00d204070381827a419720bdb006881c42080f0f0103b68402a047b06f503348181405ba009d004c81bcc00960709037c817d4168a0033080a813440bc606eb06a581ba40dce03c10770819940a560889035f81c7c07c203d7037681bdc00d2023d020381a4417b6063b0383408f60dee06eb0374820cc1072083708b382ffc1aae070f038881c0c05ce023d03aac03441d95071f82028341416b50669802581c240df205f505a2800cc202a05e303758352c0cd1) (ReplayFast.packedGroup 3 0x9706f9005a800cc168a0d4b03738012c1052038b05a482d3406ae0e6104d881f2415f606730384817d4092a0b1b0592811340a560009033fc11bc1f9106738019802740dda06fd037481bc40dd608a3005a802840df2038b026c84534014a06f705a68398415f6022904148191c01610229824c82cfa0163009d0376845340efe00a5037b802840df202950149808a20097009d0376845340efe00a1037c80a4c051e0033037582d141a9606fd037481bc40dce004b0384802c400ca038101ba80a240dea04e50385805e41aba0d91077081c040e06025504b782bfc0d7e024b029a814dc0b12070f038881dcc1d41))
def a3 : List (Nat × Nat) := [(25,0x1f20c905a01e4092034), (37,0xf906c032416e0b4054026412408a04401e408003901a0060022008), (77,0xfe07802d015c08003c81d80d005e01f00d0060026), (78,0x3e41920b403c80e4068019), (83,0x9402a00d003001580a404c008), (88,0x7c83c01c00c905a02c014007903080e4068011), (179,0xfe07802d015c08003b01840ae05001f00d0060026), (187,0x17e07f03bc1c20df06782d00fe079037010407c034), (273,0x3fc1f20c105e02dc140040), (276,0x7c83c41920c404c8244110048), (286,0x1f20d806a83081680a2050026412408a04400d8068018), (324,0xf906482d015e09e04e02400f203901a0080022008), (499,0x1ac0ce05a01840be034), (503,0x554088033816809004501400680300100044014008), (515,0x2200f005402400e2068028013c07003701780a4022008), (545,0x1f20f10668324168099030817c090034), (626,0x3e41e20c905a028412007901c80d0022008), (797,0xb803c00fe07903881b80d0050), (810,0xf107682d0098034), (818,0x3c41da0b40308144068011), (820,0x1f20c105a02c00f8071037810006c034), (831,0x37c18e0ae04f023c10c00e), (863,0xb803c00fe07903881a00a002f), (911,0x2000df06d03041700b00500248114040), (938,0x5f81fc0d605b02000fe079037017806e02f), (1101,0x7c83241820b40578220068028), (1109,0x55406703301680ae054024812008a03401400700340148044014008)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x225014581c140e1601fb0267824d40e020b2f00e381c3c0843086d06134029600ca004b001981bac168a0d4b037e81ba40de206e7029e82484014a06ed05ea80c3c0d6a0701046d81c2c0f0e017904858208c07ba090d049c8108408fe0703058e80814009e0be1058881c1c099604490497826cc0fea0c4d032680ed2127300a504858243407ba0823046d81c2c02f20787029e80c3c0d6a0701037381ba40dd60b4506a581bb417aa06fd03788248400ca004b00198244c125e09b303fa831340f6203b5032681f74088a04cf07e2424be0dd60b4506a581ba40dce0717039b826c40036042702168081422890913837381ba40dd60b4506a581bb417aa00650225827ac0822070504d98009c0e6e0c8705884243607ba0823037381ba40dd60b4506a581bb417aa06fd0378824840a7a00650025800cc0682061b08648226c126e03b5037b844a40ea607f5079d81f1c0e6e044b0223827ac0c5604cb038281c1c004e09bb06204242e11b6070b00bc814f4061e06b5038081b9c0dd206eb05a28352c014a06ed05ea81bf40de2092100328012c00660b33019f80d0411fe059905c981114088e0705020881e9c1366042702168009c0e0607070484c2c44040e0a2e847fc1bac0dd206fd029e81bc41242061b086481bdc0df206ed0025800cc168a0d4b0373824dc076a0925030a81fd40dea0c9904d98335c088e00e30265823ce18820706846dc14f4061e06b50380802940dfa06eb037881ba41242006500198209c091a08db05998186c0c9610c904a3816440b260447049b824940c2a0c98846dc1bf40dd606f10374824840066095f0382821bc104e06e705a28352c0dda0bd5029e80194009603dd02f88251c1dd20689032581e1c2192089b037a844a41d5e0f3b00278009c1621030f837e81bac0dd206f1018680bf4061e0307017881be40e1e070b03888208c07ba083904368281c1dd611110204815940fcf07df03d4c1f9c1a4d06b580b5802940dda01af037e81bac0de206e90490814f400ca004b05a28352c0dce06b5038581e7411b60b33019f80d040c36063f086481bdc11d60705086a83854040e07a88475c1c2c0f0e016b002581be41a32070f031f81e74006606fd037581ba40de204cf02b3827ac088a062b020b81054202207a70320828c408620703082c8400c0e2108db835a81c2c0f3a016b005281bb40dfa06eb037881ba41242053d0032800cc104603dd046d80d040c36063f08648226c126e1129079d81f1c11d30e150470c27ac0e0908db81ee8208c0e16078700b581b9c0dd206eb05a28352c17aa01af037e81bc41242053d005a8311c165e0b2301da808140e1e0815044e807ec0bd206ba846bc159c0e0906b580b581b9c0dd206eb05a28352c014a06ed05ea806bc00ca06b5032581e1c0f3a06d9059982cbc1c62070f00df8071c11a7086d044bc309c0e0906b58413805ac0dce06e9037582d141a9600a5037682f54035e06fd0378824840a7a0065002581ad407ba05f1044b81de40efe0b2f05e081c3c040a0839043682274115f06bb00fd41de60dfa06eb037881ba4124203dd02f88225c104e016b037382d141a960bd500d7814f41646106f049b80ed4113606f7040a81fdc0dea10ab03bc83abc161a07030597802541dce070f077581c42112f0827029e8186c184a0b1e835ac05ac00ca06f9059981e0c1a3203410336c296c0e1d00a5837e81bac0de206e90490814f400ca004b05a28352c0dce114d032d8136407c60f1b03bf8186c014a06f90186819b40e02016b039c83d1418c600b504ca81dc40f1e0205009781a240e1e0a2d0436817940e0a10ab082f8159c0e0607a70710838c415121107076c419b60df2030d08a68186c0efe06eb037483c6c0a7a004b001982d141a9606fd037881b9c12de070300af82c74132a025501028418417c2070b06f981c1a014b114d030d81dfc0dd606e9078d813640dfa06f10490814f400ca004b001982d141a9606e701c080dd4014a06b5033681c0412de0c1f03818057c163a025501028020c17c2070705b6810b4091a0f23038583274044a06cb83b3802020d6b0823037e81bac0dd206f1017e80c3c060e02f1038781c2c0e220839043683bac0aca0d0c8336c45340efe061b037581ba41e360bc1010281ce402d600a5033a80f8c09b2065b037e81bc41242053d0019828b40e0a00b50344817c40cc6070305f081c1c0cda07a5079d825c41e0a0d1b020c81934138d066d8411845340dfa06eb037881ba412420e61079181fd4082e0aab064a80eec0892055f040b821841f9e03bf81df810220cc70ebf055381396082e0e60805ac1bac0dd20f1b0385808941ab900a588a6819d41046061b03bf81bac0dd20f1b01f1813640dfa06f10490814f4006600a50344817c4128e070100b582f04040a02930516802d40e0a07030553842ac052b0aab073040a4e05fa02f10147c1c3c051307110141c20e41a1d00b588a681dfc0c3606eb037483c6c1782020500b580f8c09b2065b037e81bc41242053d0019828b417c207050383815ec183a05a501a7812ac0163097103d340296229a066d030d81dfc0dd606e9078d80f8c0a7a0033037e81bc40e160ded0183808941aba0d6b0380825bc0e060be106c881c1c0dea098b004ec0e8c1579004b801981bf40dd606e9037880a3c05260295005a80a0c0142009d037c81bb4229a00a5037b819cc1e36004b029e8186c205e070900588198c07020375027280a240e160ded037a835741b220699838081a4612de07028058c02740dda114d001980a3c052a00b50141802840df200a5037b819cc0dd606e9078d8012c205e07090411814f409b206fd03788228c06da0b4d005883984121a03cf81e7831220ce706ed026c81bf40dd206f103758228c168a0d4b0373840541052038b05a4831c414520b4d056382d7c1e22103501b081c040e0609b1038281c1c0e12049d00df80764020208e1046e4012e013a06ed08a6802940dee04d9037e81ba40de206eb0451802840095) (ReplayFast.packedGroup 2 0xf1b048581d9c0eca001b012a8081403f608d30486c32740e15090b80bd81bb4035e06f303bf81bac0dd20f1b002582c6403f608d303858089400f2105500428236e0e6200488469c05ec091a070105978390c038e08d3038741ad60dda01af003282ccc014a06f303bf81bac0dd20f1b0025800cc0e6e0751000d80814009e00830588801e4004e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6eb0374802940de60f1b002582d141a9606e700bd81ad42046090b017e80c1c05e2028b038781c2c0e220ddf02468121c1155090b80bd81bb4035e06f303bf81bac0dd2) (ReplayFast.packedGroup 0 0x49ac20ac0e1e0947059781c02121702fd018381c3c1fb2070a80bdc01941666))))
def a4 : List (Nat × Nat) := [(37,0x1f20c905a01e4072034), (78,0xf906b82f81700b705782a4132036), (82,0x1f20e006482d01520a103c8184068011), (88,0x74035c1aa0c906203081440920450220108048), (90,0x1e00b404802000f204d01a00a4040011), (189,0x1f20e807003441920b4050826012008803c8184068011), (321,0x3fc1fa0c105c02dc160040), (324,0xfd06082e016e0b405801f8080034), (327,0xc105c02dc1680b003f01f0080034), (329,0x1820b805b82d016008103c8184080034), (330,0x7683541920b404c822010c034), (391,0xf907402d01520a104081e40c2034), (479,0x10007783041780b805802bc14e040), (487,0x74030417e0b7054825c110085), (528,0x3f41f20f106e035418207c), (626,0x1aa0c906282d010c034), (817,0x1e20e806c035419e0c905a0220090034), (822,0xf907883a01a00b405801f00e0034), (825,0xf906483041700b705a02000ec05802400d0030010), (840,0xf907403341920c205a02881320920450138090034), (844,0xf907403241840b4051026412408a0270130090034), (858,0x3e41d00e006482d014209804802200f206102800d0022005), (869,0x9401b40d003801800a404c008), (956,0x7c83c41c00c906082d0152079038018409a0340140080032011), (980,0x4001fa0f407602fc1780a104e024811407c), (1011,0x4001fa0f4076037417e0bc050824811407c), (1099,0xfd07c83b01b80c105a01f00a8034), (1111,0xb004001fa0f907603801780b404001840b00540280134068020), (1129,0x3e41e20e006883241820b404802000f206102e81600680300100044010007), (1131,0x1fa0f907a82d00a8034), (1133,0x11804c01600700270100064010007), (1136,0xe8068032418c0b40440150090034), (1140,0x1d00e006803301920c605a022010007903601840a004d02400d0040005), (1141,0x3e41e00e807003541a00c906002d012208804001e40c205802680d0040011), (1145,0x4601ac0b404c018407003701a0080032005), (1151,0x7c83401920c005c02d01600a904c024410007903080d0040011), (1156,0x1c00a104c02000f206102b814009e0380100064028008), (1157,0x7403401820b404081e40c2034), (1158,0x2e00f005a01e40d806102800d0060029), (1161,0x1d00d0066832418c0b4050826012008803c81840a004801c00d0060011), (1175,0x3801920c705a024010007903081400680300100044010005), (1178,0x4001f80f907883801920c105a02400f207003081600a00340180080022008)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c305e081aa4009e0083015a8234c12da00490142826c40e620bf901584253e118a068703bf814e40dc208cb04a681a4c09a206470025800cc0dd60b4506a581bf40dd206f1037381be40cb2029104a78228c0dda09f1022781eac0f4e09b3078281cdc003600e1061782ff40e0a070f0501c333c155909f1837681be40efe0693037582d141a9606e9037381eec10b609b10431841cc1bba00e3007281d94162d0863837e81bc40e1e0ba104368218c118e05ba84a7c1be4061a06e1029c81a4c09a206470025800cc0dfa06f102238279c10b600e105fe8243c0e1e0aad088882084151908c58370814e40d2604d10323800cc0dfa06eb037481bc40de6092107838209c1eaa09650222827140ab6070f038081aa40df2077300b581e0c1d910693837582d141a9606e9037382f541e4a05a080bdc05ec0e16017903c380c1c002e05270292814840a3a04d103238019400960033037e81bac0dd206f104a7845340de606ed0490806bc088e09c5037c8265413ce025500708093417fa095307fb81c3c0ee2069304f781bd4151a0237006384444118a070284f7c1bcc0dfa06eb037481bc4124a09d701ec81bda13cf06eb05a28352c0dd206e705e08006c20f6070084ebc1be4229a06ed037981c2c0f0e06eb05a28352c0dd206e70027844141322096184b0826c2139f0dcf0757427160dfa06eb037881ba40de60921041180f74113610c9049b81f1c2251094f8385805e40f0e0647003281bac168a0d4b037381a1c044a0659019d80e3c193a06ed03b6806bc045708d3000d405ee0e16017903c380c1c002e0527032380194009606fd037581ba40de2101d029e814d40a6e0589037983c6c016a0659019d81c0406fa095d0052c40dc0e1d001780328012c0dd606e9005281bcc1e36077f000b805ec045605390385805e411c7033b064e81d9c0eda03418471801e20677077f012a80964129d0017805281bcc0efe00650025800cc0dfa06eb037481bc411a20513019f80d040676053903258296c0e1e09c500af805ac002e0957038181c040df20bfd02808392c10de095f015c81bd4151a055d03828405c03820d7d0826427160682033f019d814e40c960a5b03878144c014a06f303bf81bac0dd20f1b00328012c168a0d4b037381fcc071605f103768251c035e0701039c82cb41de202050103800841622004904e0c1c841313072b081141fce0a7206eb037881ba40dfa08d10025800cc0df20bfd06f5804d40e0a04cf04af8198c088a07010381818ac0e720a92819dc144c014a06f303bf81bac0dd20f1b00328012c0e160179011281fcc014a06f303858089402f2033b01a080cfc0efe06eb037483c6c00ca004b05a28352c0dce038b0376806bc11a6098904cbc01e410fa076503a88263e214e002084c4c1bb4035e062503858089402f2051303bf81bac0dd20f1b002582d141a9606e7012c80824010a0cbd04ae8327415ee01fb038081c3c0ee606a50320817a410720d2f04c88116c190a07050315842b202f700a5037981dfc0dd606e9078d8019400960b4506a581bf40de206e700bd8228c0dda0b3300d78255c05e2070b0112815fe11a6001b03b681d940afd02f184ab81bb4035e06f303bf81bac0dd20f1b002582d141a9606e702f8820ac05e208d305e083abc163a0701037a81c0c091a086f06804234e009e008302c1c01240ab3007901bac21f40ea210ae8178c20ac0be2077f037581ba41e36022501458251c0e020bc10597808140e1e01fb0516821b4194e089680bdc02940de6077f037581ba41e3600650025800cc168a0d4b0373805ec0ab2070b01ba83984136206b50380805ac0e720bc10178808140df2065906ee80c340522070f072183d1403f6086d02f28329c0abf070503b88302a0ab306eb0374802940de60f1b0032805e4044a02f1032c40dd602f604d9005281bcc0efe06eb037483c6c00ca004b001982d141a9606e7055381c0c02be0b1d01788081401c206f9032c82ff4061a0291038782f8401ae0a6b00fe821b40bca0ca7038381dc403c20a3d02c1816ea05e3017b026c802940de6077f037581ba41e3600650025800cc168a0d4b037380e0406ea02f1038b81cdc0ea209b1000d8081401060079011280a2c0522070b0497807f4154e0c1f038181c0417c201dd051682cbc0e0e0711038281c3c06ba11328178c13640de6077f001981bac168a0d4b037481b9c204609b302ac81c2c0d6a070101788121c0cc6090b072181c1205e306f303bf81bac0dd20f1b001981b9c168a0d4b04d9815640e1606b5038082f0401060f3b08118012c0e060dd302af80bc40516115d03884157e0e060007037981dfc0dd606e9078d800cc0e1606b5038082f04028e00830102820ac0be204d9002581bf40de20e4305f081c140e0e0417055582ddc0892055f00828405c027e01dd038884574052208d300fd415660de6077f037581ba41e36004b001982d141a9606fd037881b9c060e022502ac802d40e02096f038182c7412b702550041827c419390559837980894060e0f3b037381bac168a0d4b0374826cc204604d903bf83c6c00960033041581ad40e020bc10721844fc01060705022283afc0f6e0b2907df815640e060dd307b541ad6091a0411059f405ee00ca0b3304ab81ad402f5095780af805ac02f20703038081c2c1273086f0489c17c410560c2c80bdc1b9c0dd60b4506a581ba4136600650599805ec121606ed00d7802940de6077f078d800cc126a02250489802d41ad6070103e881044088a04cb026781c1c21ba07048489c02940de60065037581ba41e36077f059981bb4035e017b049a808940dce0b4506a5826cc2046090b0025817c410560939043681584202e0913038081ce41a720ce88489c3cec0dce06eb05a28352c0dd209b30025800cc0dfa06d903e88104412260445022f8216c0996046707c2424e6014a06f303bf81bac0dd20f1b0032800cc0e1e0b2f038081f4410de095f02088116c08be07df036d82b7a126b070b07ec817c41269) (ReplayFast.packedGroup 2 0x69300bd814e40dc2094d0465823140d0e09f100af807c402d601f704ab81c0c0e0206f907ad825bc0a8a054d038881bb410c606f50839829fc01ca02810594427c6002e006502928149c0d26017b046281a1c0efe06e1029c8148409a206470025800cc0dd60b4506a581ba40dce094f07ec80e3c1216082b038781bb411020e4f00d781c041d92))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x101701a28181c0f82047107e4839840e060abb020b81c440e0a01dd07b2805ee057a0a4c800bc012c006606eb05a28352c0dfa06e9037881b9c00ca00170290814940a4e) (ReplayFast.packedGroup 0 0x3e3037b086781b8414ea0445037c81ab4163e08cb055681c041036))))
def a5 : List (Nat × Nat) := [(11,0x7c83241680a103c8184068011), (82,0x10007a03981c80cd06102d014409e04902280f8034), (189,0xbe83380dc05e027813408c00e), (248,0x4001f20f107403841b00d006483081800b4058028814209204882281100790308120068010), (277,0x2aa02a013009003401600a003801800a40400190088030014008), (376,0x3e41e20e807003241820b4054026012007903080d0040011), (413,0x2e20a804801a00a00380148080022008), (416,0x5402400d005001c00c00520240100044018008), (442,0xaa812805401a0070029012805c014008), (684,0xaa812805401a0070030014805c014008), (687,0x2000fd07c83b01b80b403e015007a034), (703,0x15501e00a804c02400f207103401840b005001c00c005202000c8044014008), (705,0xaa812808c02a013006802c00e00600290100064014008), (841,0x5a00d0022009), (858,0x7c83c419a0c904c822010a048), (1017,0x7c83c41c00d0064830016809103e81e40c205001a00c0040011), (1073,0x2000f907883bc1cc0dc05e02d00f8034), (1129,0x55408882a013006802c00e00600290100064014008), (1137,0x1e00a804801e40e206803081400700300148080022008), (1161,0x3e41e20ec074033c182070), (1178,0x1f20e807003401920c105a02400f207003081600a00340180080022008), (1180,0x3e41e20e80678334182070), (1191,0x4001f20f107083701a00c906002d00f206102800d0040011), (1195,0x7c83a01820b40308144068011), (1197,0x8883c015007903881a00c205001c00c0052008), (1200,0xaa80e805782a414808a04400a0014006), (1220,0x55400b803c014004), (1223,0x1550220050018009c0400110060028010004), (1227,0x554094044015006802800e00600290100044014008), (1248,0xaa804500b805401e00a), (1250,0x7c83a01920c706082d0068028), (1255,0x5540600240114080028010406e0300178080032011), (1259,0x11107803a01800b4057822010007902c014007003701a00a0040011), (1267,0x8803a01c20d806482d012008803081400900340180080022008), (1271,0x11107c83c01d00c005a02bc11008003c81600a003801a00a0040011), (1281,0x2000fd07c83c41d00e106a83400f8070)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a900b481e7412fa0f3b051881f040862073b038180d1417e20c21040b81c3c2222025d050ac2a34121d097d838081bb40df206f505a284054204a06eb037881ba40dfa08d106a581b9c1cc209b103e48105c16160345038283f24037e04230383827c403ef00e300988292a00df00df05a28005c202a1025028981bac0de206e9037e823440096003306a581b9c140a01f7037a81c94088e044502c580e340dda0b0f037984324184606f70730826c400de07b3064c82e420e4b06eb037881ba40dfa0b45080a823441a9606e702cc813640dda0b0f04be81bca0ba307bf08944162e0df2070b037581bc40dd206fd05a28405411a20a750223811140e02016903ce811ac1cc20417020e8297c0e09046b838581bac0de206e9037e823441462042d038181c1c1c2e0c2080fbc037c0e160017050281be40f0a0b45080a840940a2606eb037881ba40dfa08d10025800cc08d601f703828133c13d60a75022281c040832041700b481e740f4e0a31088381f0408620703080883464068a100300e381c3c102e11168235c005c140a06f905a284054204a0513037581bc40dd206fd0468800cc1a9606e7026880e340a3a0527022281bb4161e06f308648308c124a06f70730826c40b0e07c903d981c9c0e4a034505c882c241b9203bd015ec17440e2101f7800b82814168a1015081281bac0de206e9037e8234400660d4b0373805441c0a0a7503f280c6c09b2039d073081bb40fba0c4d00f8c2c3c0de5015180d28037c0e1606f903c282d14002e101508128144c0dd606f1037481bf411a2004b001981c04037e016903ce84044196200f30379824940b320444806fc2d14002e101508128144c0dd606f1037481bf411a2004b0019814e4105a049900f88037c08d60705050281be40b160a5b00fb81c3c0b2205dd03c7829d4088e0445038881c04057a00f3052f8243c02a20a8d085b81c0a140b06eb037881ba40dfa0b45080a823441a9606e701c581bb4161e06f3044d80f7412fb09370864825f414b211288235c07c4168a0017080a81264105a053908128144c0dd606f1037481bf411a2003306a581b9c099e095f04f58198c088a0701038181064082e015103d3826cc220e07c1021681cec068a0707040d8205c03b20e5303878179414b6056703ce838841bc500df80f882d14002e1015024c814e4204a0513037581bc40dd206fd04688012c006600df02c581be408d6070100b4828140e0a04cf04f58198c088a09c503818105c044a068903c081e9c085a0f050383801e4140f020905174281601be046b038081e7402d20b45000b840540b1606f901c581bb4035e01f1024c814e4204a0513037581bc40dd206fd04688012c00660d4b037383854113a1023010380824009209f1039881c1c0996044704e2808940d12087c8235c2d14002e1015006f8162c0df2038b0376806bc0be201f1024c820b40a721025028981bac0de206e9037e823440096003306a581b9c1c0a06d904378257c14ea056103828132c0e0e046b036d827c4040e020105358076c0e06054982a481c4213e301af058880124121300270474c00dc2045046b83e681bb4204a06eb037881ba40dfa08d105a28352c0dce045b022e8104408d607a704d981c0c225a0027048442316040e0b1082c5c07c4168a0017080a81264105a0539081281bac0de206e9037e82344006606a102c5838140db2086f03e6829d40fca0591026c80e740ac207d503ef811740dab06d5085e41b9608d60fd482c5c1e140d4201f105a28005c202a04990416814e4204a0513002581c040dca070f0436817940ac2101704628035c0ee208e902c58133c0b760e21068b423a60d42004b03c282d14002e101508128144c0e0201f1037281c3c0bca053904168126410da0561080b8231401ae077100b481bac0de206e9037e823440066044702228216c0d560863052f8071c0e0a1011020b8441c0f4d08c583ce805a403e20b45000b840540932082d029c840940a2606eb037881ba40dfa08d1001980974041a02530516808940e0a06f3026781114184604e48372c1e7402d20785035081b940e67078f05fe8070c1a3202b90192c0a1c056100df80f882d14002e1015024c820b40a721025028981bac0de206e9037e8234400960033052d81c3c01be059102ee817c40b260a75022381c440df2070103c780af417fa090f03be82a34124a06f2815ec1c3c0f3e01c305a28005c202a102502898083405720a5d015881c1c050e0423015e4037e168a0017080a81264105a0539052d81c3c03e21025028981bac0de206e9037e823440096003306a581b9c163e08cb04a38393c1036070101a281f9403ee038b01c281bb4179600df019280f0c153e0471018e81c44088e09b1026581c1c006e0a5d0292c081c009103c3853981492064b004b000b82d14202a01f701c282f2c0932082d029c8296c0e1e094703808070c0dd606f1037481bf411a20b1f040d80d141196101704a6807c4204a051300198352c0dce054d055d80f0c064a031b038181c44081209b10535807740b3202130526817fe020a0446806fc012c002e0b45080a807dc070a0bcb01c581bb40dd606f1037481bf411a20499041682c7c1036034503f2814e414b6070f04a381c04038608cb080b8393c03e210250289800cc1a9606e702ff8037c0a9a0abb018d81c0c0e2209b1053580774040e021305268181e0e660048806fc1c3c0f1e0701037a81ddc0a4a0a9f023882a3413d600df038280ae41ec90525838081c0c1f920151079d81f0411d101f785a28005c202a04990416814e414b6070f04a381c0403860e4f0465807c4204a0513037581bc40dd206fd04688012c006606f903c7807dc0dea077705fe8083405720ceb015881c14050e04cf033180af614d6070280fbc296c0e1e06f903c78070c202e06fd037581ba40a9a0abb038181c4402a201dd05328290c0efa06f7086481bca03e30b45000b840540932082d029c81bac0de206e9037e82344006604d101ca8149c03e1) (ReplayFast.packedGroup 2 0x10700358272a0ef70521006f81c2c0dea077b05a28005c202a1025028981bac0de206e9037e8234400960033053a8111c088a058b03808271402d2079d064e811ac04ce0e6105168105c0e090521806f81c2c0dea077b003782d14002e101508128144c0dd606f1037481bf411a2004b001981344072a038d029080dec219e0a75022281be40e02))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6fd05a28405411a20d4b037383984136207c90585800dc068a07e507e4810440896100f04be80e760fbe039c850cc05a41459097d837381ba40dd60b4506a5826c4138a) (ReplayFast.packedGroup 0 0x225c1bc40dd2))))
def a6 : List (Nat × Nat) := [(55,0x3e41d00d006482d01600a103c8184068009), (111,0x7c83c41920b405081e40c2034), (168,0x1f20e807003401980c906002d015e0a103c81840aa034), (248,0x2aa02d015008a01a0064014009), (251,0x4641980c004001700a004d0220104070020), (350,0x8003d81dc0de05f02d00fc034), (402,0x2f80fc07c82000fa07903601700b203c), (462,0x3801ba0c00508278130020), (481,0x1d00e006803381980c905a02b813c08f04402000f206c0308120068020), (549,0x4641f20e8070034019a0c905a02c015c0a104c024810c057026012006802f0100064020008), (565,0x1e00e807003601920c705a024410e08003c81b00c205002400d005e020), (656,0x7c83a01c20d006482d01600ae05081e40c2034), (658,0xb082600b0038010006402c008), (676,0x1e20ef06782d00fc034), (709,0x1e00e807003601a00c906002d016008003c818409003801a00bc040010), (744,0x3e41700b605a02c015c0a70478220068028), (767,0xe806c0340192088027812008e007), (771,0x11804c016008e0380100064010007), (874,0xf907883bc1b40cb061023c0f2071), (882,0x3bc1d40da065830811e04a), (914,0x7c83a01b20d006482d01600ae03c80d0020009), (921,0x3f01f20e006002000fa07903601840a004d02080e0060020), (957,0x7c83a01b00d006482d01600ae05081e40c2034), (1122,0x16105082600f206101c0064028008), (1140,0xaa805700c805c014004), (1156,0x15500ae05500c805c02a00a), (1272,0x55408c0284130079030815c0aa0380100064014008), (1282,0x3e41d00d006483041680b005080d0020009), (1283,0x12907002000f206102b814009e020), (1290,0x2800fe06002d015c08002080e0068020), (1292,0x16007002000f2071030815409a020)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x379015181e6c059a0701024781f34015e071102cb80fdc0756081901ff820cc0baa07db041f820ec11b103f7838881c2c080208c102ea8175c0e06069b011c8057407db0c3d00fe40eae105206e9037582d141a9606f3037381bb4161e01af038581e04081208fd01f681bd40dee0b29012c80214193a0049089680cf6006a09b08057c1c2c0de6078105a2840540dd60d4b037481b9c20060703049181bd4015e0b288166c1e6c0f02016900e1832c20547070b03c081bf40dd606e9037881c3c1072103704fb816fc0e020e1903b9805a419610201837481bac168a0d4b037981b9c161e070b03c081bc40dfa1015046881be418b60c5f06458127402ba0701038181f34124606f5059480394121e0bb905468031c01920e730387401be01be070b0012814f40de6078102c2816540b120537029a840740b1e0b45000b84054204a05130025800cc0dfa06eb037481bc40716037301bf80e3400de070500d2832940e0200a50382806940df2070b037e81bac0dd206f103cd83e4c1daa01c105fe80834054602b9010080a74125a02cd037181b7c13ee05d90388401be0df2070b037981e040dd606f1037481bf4168a101504688352c0dce006f0381812240666070700cf80ce40e0207cd05798103412460427084981bd41cc209b103878295c00d60bfd03a9831ca067306f9038581e040dfa06eb037481bc402d2079d06a9832c40e1e01c707b340cce0912070b037981e040dd606f1037481bf411a2042305c282fcc082e070103d38322c1e0a035d06578299a00df06f9038581e040dfa06eb037481bc402ba0d2906a981c3c206e09f703808245c0f3a0c8b00e38138404ba01ff07fe81f6c121e01e1038880fdc0ba90025806f81c2c168a0017080a840940a26004b00128123c092a049d024481c040e06079d003781c14099e033d011281e041916025d0133828bc0e0e03ab037c8354c121e00d7038781da40f1a078b02b3837e4066606ed01b984524019600bf038881bdc0aea05db01ed81692066700df038582d14002e101500128123c0e02033d06458097400960513024a8127409120703003781c1407560781081281be401ae07630133828bc0e0e0259012b8089406720333037581bc40dd206fd04688352c0dce01af05878315c0102065b003980124094a06510293c10b4120d03ab83858322c04ce078103ce840940dd606e901c580e1406f206ed00d78400c19620b2d038881c3c10720567071940cf600de070502678037c0e160b45000b84054004a048f038081e7409120703019e81274092a1025028981bac0de206e9037e823440066114d03798050c0dda10c900d781bdc2006071102938226c138a03dd02f081bd41e1e0b230894824dc046e0c21073b83cec0756025b01308099c0e76008b00fe804e60272012c8293c1bac0dd206fd05a28005c202a0025019e81bc411a206f3086481bdc229a06ed006f81c2c091e070103ce812240e06049d08128144c0df205270706830820a4f00df05a28005c202a1025038580094091e070103ce812240e060513024a81bac0de206e9037e823440286114d0376806bc20060711024e8012c0df20d1903878176c067a06f3086481bdc00de0705019c80ccc0dea092502c381474094a025701038038c049a01fd0487808e403c20cd8828ec1bd40e1e05db037c81bf40de21085088c84302094b06ed037582d141a9606e9037383984136207f50225c2c1c16cd006f806f81c2c168a0017080a80094091e070103ce812240e060339024e81254204a0513037581bc40dd206fd04688012c1a9606e700d2806fc14320e1501338081c0422102304d98322c1842114d03798050c0dea06ed03fa8226c16ce06f90825800ac15d20a0a8012c037c0e160b45000b84054204a0513037581bc40dd206fd04688012c00660d4b0373800940ede080b041482094103e06f3037a8089400de070100a881c14034a04190265813640e0e06ed058782ca4010a09f0820cc1be40e1606eb037881ba40dfa08d10223811140822040f03d3828c4085a0431038181c1c02ba01d906948354c1aa201fd0387836fc0e210151826782e4a00df070b041281bcc044a081f037a820a40df2080b040781dbc204a06eb05a28352c0dd206e700b4834a418be0d5306a882c3c0e1e071103768176c06e6037f01c6822641432113a8012c037c0e160b45000b84054204a0513037581bc40dd206fd0468800cc1a9606e70225800940e0a04cf04f5829d4088a0701020c81054082e016903d3826cc14621107021681f14187e031b039d81c0c0e0e034500ec81f2c00de0261013382a4c03fa070f029380dec21cd006f838581e74191601430886400960896006f006f81c2c168a0017080a840940dd606f1037481bf411a2004b00198352c0dce0a39001281dec04ce0151064581c0414ea04cb026c81c1c13e206ec80a8c0094089606eb037881ba40dfa0b45000b8405411a2003303798226c124a015102cc829d200630781064e40096147201a50225801bc01be070b05a28005c202a1025028981bac0de206e9037e823440096003306a581b9c09a2039501c681474070e037b0867829d4088a06f9037682c4413e206ad038081aa40f0a00490013800940e0e016903ce8195c204609b302158108c006a072b00188106c0e0606f708a5815ec229204bd03a081e2c0fb600d704228210c094a025d015c8213c049a0f65043381ff40aa20a3a851cc112c01be070b05a28005c202a1025028981bac0de206e9037e823440096003301038038c0262077b026880e5414ea0445037c81c040d520169051ac06fc1495077b806f81c2c168a0017080a840940a2606eb037881ba40dfa08d10019828640e020e05053a80c8c0996070303838148602ba0a2e8225c01bc01be070b05a28005c202a1025028981bac0de206e9037e823440096003306a581b9c0a42077b026581364099e0707037681c1413e20207050c81c0408960e05089680c7412fb0a2f03814112e0e0206ed037a81bac0895) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdf0385800940b1e101d029e814d40a6e058902c281bcc00de06ed00d782c3c0402038501bc80e540546079b016681c04091e07cd005781c440756091b01fbc2294142103ab80258005c0dd606f1037481bf4168a101504688144c204a00df0012840740a7a006f0376806bc1a9606f3037382c3c0b1e0535029b8161404020395038581624070a) (ReplayFast.packedGroup 1 0xdf017906384009604ae025902c14005e009606eb05a28352c0dfa06e9037881b9c002e101504688144c204a))))
def a7 : List (Nat × Nat) := [(11,0x3e41920b405081e40c2034), (18,0x5540b882a013006802c00e00600290100064014008), (24,0xb803c00f207103601840a0029), (55,0xcd06482c014009104401c40c2051), (156,0x2980cc036017c0a004f026811001e00c), (168,0x7c83a01aa0cd0648244110048), (256,0x2000f607803981c80c906002d015008003c81a00c203801a0080032010), (358,0x3c01c008003e81e40e206102c0134052020), (409,0x7803601ae0d506783241680a804c82440f20680308120070034), (412,0x8003d01e00e607203801800b404f027010007903401840b004d01c00d0052020), (414,0x155011408601b806402e00a), (502,0x3c01c008003881b80d006102f01600a0020), (507,0x7f83ec1f20f207483241840a204f027012408a), (524,0xf007403601a00cd06483001780b404882000f2068030816009003801a00c005e020), (549,0x11806a8324148098046022010a05801c0080032007), (594,0x11806a83241680a904c023011008602c00e0068020), (654,0x3fc1f20f006a83241800b405802a411c08704001f00c204f01b80d005c020), (656,0x16007002000f2071030815c09e020), (659,0x35c1920a604b0238110087), (1214,0x5801c00ce05a02000f206102b8140068020), (1306,0x14c0a0033018008003081540a004d0220104070020)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x267011281a1c14520703029e80c1c0cea03dd048181c3c0386020306f2807640e22070702f0834440aea04cb02d281dc421e602b0800cc1bac0de206e9037e823440e160017002582d141a9606e70379808940f0201b70047820a4003206ed002d80174161e0c7105148381c0e02070306458096404c60c4b0594821f400f206f7037a81d4407ae0d2300cfc408c00fb1071038840066011e0829038581bcc0f020225037581bc40dd206fd046880c1c002e004b00198136407c2007d012c8099c054e001903828069418e20a29070381c040e06019f00d783b140cbe02a3038781c44047b01c306f24067e0e0201a501f0820a40de606eb05a28352c0dfa06e9037881b9c1692036b0563840141e22034f037b81c1c202609b300cf809dc03b208cd054781cec053a02030729809bc038e0b550387406960de606eb05a28352c0dfa06e9037881b9c1a6e0611011e401f6011e0829037981bac0de206e9037e823440e1600170645801bc0e02079b063881c3c008b062505b440066011e082900db81c2c0de60781011281bac0de206e9037e82344002e004b003e83cec1e0a0a8f003c80064008a071b0638828a40402070303ce8322c037e0e8c803ec023c07c2082900db81c2c0de60781011281bac0de206e9037e82344060e0017002582d141a9606e7073081f2420d6007d002d83b14161e103b038783e7c156601bf06ba401f6011e070b018381bcc0f020225000b820a40dd606f1037481bf411a20e6103e4841ac207a06e705a28352c136201a501f08136400960b49012d81bdc1e460c4b069b801f40e460729051480d1c0ece070303f583f24208e0595072e4096e011e03e1041481c2c0de60781011280c1c002e0033037e81bac0dd206f105af8399c0e0e07110139819cc0c8e062503454023e036e070b037981e04044a06eb037881ba40dfa08d101838005c00960b4506a581b9c0df20061002e81bb409b2020100b48322c04b2025b012e8099c05860583018d831f40dee03db05a6827e4158e036d0730826c40696070501ab801ac0e460f6502ca801f40eb20763004780244207e02370546803240e06057702ed80ebe113208c0818dc1c2c0de6001700db8018400ba0201064580b8c04b206ed026c81e04044a06eb037881ba40dfa08d101838012c0dea081f04c981c0c0b2a0705056381bdc0bb20f0505f680c6c00fa0805032b80ebc079609ff013b8030c0d370b7903884195e0dda04d9001981bf40dd606e9037881c1c200a059702c3810b412e2035d050e827f20bb306f3037581bc40dd206fd0468839841e4607c906858295a0b2b001700db801840dd606f1037481bf411a20993038182d8c092a081f038580c1c0de6022503c0801740402016906458096404ce05830161809840f3a06ed002582d141a9606e700d2806fc1eca08dd06f28080c0e0e071106b8815d40bb60a3d05d683984136207c9039380d1c00fa032103a981d94113208c907494160e002e02010376813640de606eb037881ba40dfa08d10025800cc168a0d4b03738312c165206f7037a80f6c158e0b5f040f8264c0e0a0707078880de6190207028100c1bb409b206eb037881ba40dfa08d1001982d141a9606e703808123c0f9a0c710564822dc16c609fb04048165c157206f501b681ef40fd60e6104d8810441cde0013022f8113408d2116880dbc1c2c0de60781011280c1c002e004b037582d141a9606e9037380de40df201b70199808040dda0b0f062e812760e1606f3011281e04015e0c8b038081ba40dd60b4506a581b9c0dda0b0f037881bf411a20c9d00378127402ba080d04048207c116e0703037a80c7416520e6104d88021408220b67050582c1c005607048100c0de40df2070b037981e04044a06eb037881ba40dfa08d101838005c00960b4506a581b9c0402070100b48322c1aa60c5f012c8097404c2070f05878035c0ee20763003e81c9c1362102305a682a3c0dee0a4b063e82e7c038e06f50388811be210a11108100c13640096070b018381bcc044a0379019981be40f0206eb037881ba40dfa08d1000b800cc168a0d4b03738123c0f9a0ac90638822dc16c609fb02c78165c0a6a053702c281ffc10120ab9037a8080406da036b03de81fac1cc209b1020880d2c00d6001302268362422d2046f023881c4414f605d9048d82842066706f9038581bcc0f02069300bc8317a01e706f9038581e04044a06eb037881ba40dfa08d1018381c0402d20c8b0652806fc04ba026105a0803cc149501b781bc81be40e1606f303c0808940dd606f1037481bf411a20307000b8012c0066019f00db80694035e0707038281bb4158e1005019981bdc0b2e070300a881c040f3a0c8b012c8097404c2090f006b82e7c21de00c3005f81d8c0ed2078d0388801f41fea1149066183c8a06f3070b0379808940dd606f1037481bf411a200170025820a40a26037900cf80694035e0707038281bb40aa303e108024144e0de60781037581bc40dd206fd046881d9c0eda079d0380831c4091e07cd0349805e418ca04e18041801e206f30829038581bcc0f020225000b8012c0dd60b4506a581ba40dce006f012c802bc07c2037903888138416d2070f0289805e40c8e0d37030881a2c0ded0513826c81bac0de206e9037e823440e160307000b800cc18e2070101668197c1e2104e1841481bac0de206e9037e823440e160307000b81a740c4a100301ffc28a40e050379802581c2c0de6022503c0802bc07c20267012c820a40dd606f1037481bf411a20307000b80a8c06f2069d0312831c414520701070381c0c194a0a2f01d5c1c14070b1005038340de60bc2004b038581bcc044a0781005780f8404b20829037581bc40dd206fd046880c1c002e0b4506a581b9c16d20b6b068881c3c0dee0817069b83edc18e202cd038040a8e07c206eb05a28352c0dd206e7032e8429401bf0d23037a402be0de606eb05a28352c0dd206e7037682c3c0049006f838581e040dd606f1037481bf411a20c8b064e801bc0e01) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6fd0468831c40e02079d051481c0c0dda01af0827814f4060e004b001982d141a9606e70343808940f02106105878095c04ce008f037c801741aa6089d00238400c14d60a2f00fe801240e1e0705032681c440e0e068503288159c099e0a210506810e412c5008f8385800640dd606f1037481bf411a2001708278209418e2070103ce841840586) (ReplayFast.packedGroup 1 0x36f0071064882c24160a05d7082081fc40b4e104307e480e9c1761008f838580064104a0017037581bc40dd2))))
def a8 : List (Nat × Nat) := [(12,0xf907803241680a804881e40c2034), (34,0xfd07c83041600a004c82440f2011), (55,0xb803c01920b405802801220790360184068029), (62,0x5381fc0ce05a01c40c205002780d004e007), (71,0x3e41e00c905a026012207903080d0052010), (87,0x2e20b405402600d005801c00d0060020), (111,0xff07c83041700b4050010006802e), (121,0xf007403301920c005a026412207903081600aa04801c00d0052020), (207,0x5540a703f819c0b403881840a004f01a009c014004), (210,0x9403e41b00d505a02a014009904882200f206801c00d0060011), (219,0x10007f83f41ec0ce06102d81600a9053829014408f046022810c08503f00dc01c007), (256,0x1f20c905a028012207902600d0030010), (286,0x78038010007f03e81c40d006102c014009e04d), (409,0x3c01800b405402000d006101c00d0040011), (444,0x5801c00ce05a02000c205702a814009a034), (450,0xd506102e01680a2050026412408a0440158068018), (469,0xc205c02d01440a004c824811408802b0150068018), (471,0x4001fe0fd07b033c17c09e04e024811407e), (511,0xc906102d01600a2050024812208a0440138068010), (567,0x3fc1fa0f906e03241840bc057828810e07c), (590,0x3c01920b4054028013009103c81b00c205801c00d0040010), (624,0x8882a00d003801800a4048008), (649,0xc905a02c01500a004881c40da06803080e0068020), (680,0x7c835c1aa0c206082881400990490228110018), (748,0x12806a832416c0b4054026412208603400e0068030), (811,0x3e41aa0c905a028011008703c8158068018), (845,0x2fc0fe05a02000ec071030813c07c034)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x539000b81bac168a0d4b0373820ac05e20773043681c3c03860b2d009481a740e420c9b081180f5c0b2b0991037b40bc60032082b02f8808ac0e02016b03768016c035e003b03bf81a4c0a720017058f8156c09260b2f017881c3c0cea03dd05154160e0456070100b581ce40dda005b001d81dfc0d260019029c8005c0dfa06eb037481bc4178208d10416812640c8e0a5b063281c3c103607f302f882c7a045706ed002d806bc0076077f0349800640a7200170025800cc0dd60b4506a581bf40dd206f10373821bc04560717039b826c4074e070500138011c009e00e301d48255c02be06f9038183fdc0a020aa5054640ea6091a001b001082344105a07cd04bb40e9e0a7204cf0608408ae0032048d03768016c035e003b03bf81a4c0a72004b037582d141a9606e903738408c1366041101d380ea40456063f034082f040dae0935032c8013c01c206f901458012412a60439839882fe2074f00190437812340076077f0349814e40096095700af81be40e06030d028082a94151a06f50002801ac14de0d610324835e2045706fd0019800640076048d037381bac168a0d4b0374826cc0822086f03e88117c08b6083d021c8072c204606ed002d806bc0d260539002581bc40456028b00fd80814040e03a6821cc14e409a205ef03698113c11960467085d4072e03960ca70387408ae0a72048d037381bac168a0d4b081181ba41366041101d481bb40efe06930025800cc0dfa06f1021c81d4c0eca057f0468824840455057f83e8810440dda095f050581c14099707e10015c00ac1f890439879d81b9c0dd60b4506a581ba4136606fd0378801e401020921041381fd400e60c6b079140ea60dda06930025800cc0dfa06eb037481bc4010a008301d3c25fc0092070703958132c15da08d10222400ee0efe0693000c8012c006606eb05a28352c0dfa06e9037881b9c0dc2030700bc808940d12003b039f81d940e6e0739003c826cc0e0202090246821bc0822045b036d80c6c0dda01af01bcc016c03f5031b845181ad2007706e7037582d141a96004b0349800640c960179011281a240072030703bf814e4002e0033037e81ba40de2003b00418006c00b60061037681be409b203e102f882dd420fa070f02468121c0f36070308b28094c04df02310388400ee003206890112805e40c96077f03498012c0dd60b4506a581ba40dce0d37043e801e40dee07510811826cc0e5a001d0102800ec0dda01af002d8234a00770307000c81b840a720017001981bf40dd606e903788228c09b2066101ed81ad420fa0ac705af81c04090e070501bc81c1a0073077f013740066009606eb05a28352c0dce070b000c840540d26078700bc800e40de60225001d809be04b2007903b281d440ce1003b8025800640072026f026c8005c007606fd037481bc40dd608a305a2840540e160693037980a8c00b6036d003080c1c044a005d00bc81e1c00660c8b064e825740e02077303b681c3c0bd20b6905ad820740fda06f50741836340b1206908153c089412b502a38112805e40f0e08e28137c1c2c0de6022505a28405402f20787034981bac1a9606e70376806bc00b6057e801dc1c2c060e0b45080a81bcc044a005d001d80f840dd9005d837c801840665003b838581bcc044a0b45080a805e40f0e0693018381bac1a9606e700d78016c0c2e033b01f08327411a608f4801cc1c2c168a0019080a805e40f0e069301838012c006606eb06a581bf40dd206f10373814f41242003902cc80f7407c603d9037c81bb40dee0061059a806bc139e0225037a8275c17820b1d000d81c040e060737048f826ca007306fd037581bc40dd20921029e81c2c168a0019080a805e40f0e069301838012c1a9606e7002e84534124a0937059181bb40dea01af002d82c341dc20d93012a8013c012a00e1038180124007206f9066b8243c17fa0d63037b82a340192070f06d5843240752057702ed8230422220809088d83982007306f508a681bb40dfa06eb037881ba41242053d03858208c138a10c9037b83a8c0072003b038881c1c011f04cb05f2401760dfa06eb037881ba41242053d038582d140032101500bc81e1c0d260307000b8012c00660225002e81e941e76073700478016c00c206ed037c813641046036d01b582da40f8a064d0387811241bd2067907bb4023e0e16022505a2840540f0e0693030b8006c10460675012a8240c12ba070e802ec1c2c044a06fd037581bc40dd2092105a280064202a017903c381a4c060e001700258352c0dce0e6104d8801740dda01af002d802d40c2e07010411819d4189a0903032681c3c16ce025706f4401760cb604d9082b8193406d5001983858005c0dfa06eb037481bc411a20019029e8413c00ba114d032d8136407c6061b01b680dac1e5a064d082b4017600320825029e81bac0de206e9037e823440e160307000b800cc0dda005d002d8186c011e0701024781f34069201b7047f81664088e044503e08096e08220e6080dbc1bac0dd206fd029e84324113603dd02e8824da011f0019002e8186c0dda005b0323806bc0dd606f1037481bf411a2070b000b8413c104a053d0183800cc0c7e008f04e280f740c4a0903059181c3c080a0ef102c8818ac0891008f838581e7400ba063f03768016c0c8e01af037581bc40dd206fd04688005c0032104f0412814f4060e003305a28352c0dce008f03818122411d608ff03828166414320e1500df83afc04220d8304d94023e0e1603070376806bc00ba064700258016c0dd606f1037481bf411a20017000c8413c0f0e06f9068c81ce40f3a063f0412814f40c3610c9037b81a4c168a0d4b0373844842006061f04eb81c4400420e1f0003826c42046051d070a81c1200bb06ed00d781bac0de206e9037e823440e160017000c8413c104a053d01838012c168a0d4b0373831c414520701038181e74011e00ad00a1843241cd20495037b8164c07ba0587037c801741a321003088581c3c0e220e6104d881f240fea034705c88387c036d) (ReplayFast.packedGroup 2 0x4b037582d141a9606e70376806bc00b6022b038081ce402d6058301028013c010600e100978011c009202f1037c82ff4061a0953038781dc40ed607630436817940b4e049303438253c00fe01c70398804a40baf072108114169e02d6005b086a822ba05e3004b0376806bc0d26005b02c18013c008e012f0102808ac0e02016b039c800ec0032))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6e9037881bac1146003b03bf81a4c00320539000b8012c006606470249817bc0cbe09e702ad841f401c2082b041080f6c0df206f5037b80c341b81022b83bf81a4c0032) (ReplayFast.packedGroup 0 0xb0700950070843e4204502f18115813640dfa))))
def a9 : List (Nat × Nat) := [(12,0x3e41e00c905a01e40c2034), (21,0x35016809c04c02540aa019), (28,0x15502e20a804801a00a00380148044014008), (29,0xf906482d00f207103080d0052011), (46,0x1e00c005a02a010006803080e0068011), (71,0x7f83e41ae0cf064831812c056), (219,0x1f20c906082d01600a90478220068028), (229,0xdd05a01840ba034), (277,0xf906482d013007903080d0052011), (301,0x19a0c906282d010c034), (311,0x1fc0b403881bc09e034), (337,0x3c015009003c81c40c20380148080022008), (339,0x4441e00a803c81c40c205001c00c0052008), (376,0x7c83b01c20c905a01e40c205001a00a4040011), (397,0x3e41e20cd0648308144099049022810a048), (444,0x16007002000c205c02c0140032011), (467,0x3e41e20d5066832410e048), (468,0x4401e20cd06483081440a004902280a00300100044018008), (540,0x12805400f4070030014805c010007), (613,0x3741a80b404c02540aa019), (703,0x7c83c41ba0cd06482d01480980440214090034), (705,0xaa811106002d015c08002080e006e0340180044014004), (714,0x46016c0b404c01600700340100064022007), (723,0x5802000fd07c83b01c00bc05a02000c205802680d0032011), (747,0x5540228054014006)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x309024a8134400660445020b81c140f9207b303738352c136210cf00258209421fe0b6101a281bb4072e038701bd806a4007605e70038819ec161e05fd017e80eec07b206f7079180c1e006a01c6817ec1ba40dd60b4506a581bb40dce0b0f04d8801cc076601c7001a800dc0dee070707bc8081e08460fc880e3c272c00910071841281be40dce06e9037582d141a9609b1073081bf40de210c905c880ed40dee007102c3800d41b920c99058481c44077a1040800cc005c0e120b45080a812540dd606f1037481bf411a204d100198352c0dce053902f7820b4088a01af01ca81be4038e0e6104d881ecc0f920345000c81df40f0a06f3086482e44040e08ca800cc1bac0de206e9037e82d14202a08d1000b81c24092a04d10019814e4088a01c707308105c0e0a082d03e480d140f6606e706a5826c4035e039701ca8025c0dda05ef000c800ec10da0a9d02b081a2421920b910103c1bdc00e20b0880e3c005c0e120b45080a800cc09a2053900d780e540df20097037681bac0de206e9037e823441856082d02f7812540f820345040d82c7c0f0a001903448308a035f0b45080a812540dd606f1037481bf411a20a1f077d4025e0dd606f1037481bf4168a1015046880e3420d20efa800cc1ba40dd60b4506a581bcc0dce0b0f037881bf4202a08d1000b81c24092a04d10019814e4088a0c2b0416817bc00960019073083bec1f7a10f703e48105c072e06f901a281c140352003b043681584202e0471038182a7400b70309011281e74004a08a0801dc1be40e1e0d6507b2400660dd206eb05a28352c0de606e7058781bc40dfa10150468800cc002e07090615820b40bde0539024a8134400960a1f03e082f5c154e039501c680e5c068a0707038181be4103601a1058f815840612022503ce8054c202e002501294005e00960033037582d141a9606fd037481bc40dce0017000c814e4007610150468820b4093209590566822dc16c60e7b005681cfc10260701037a81e9c13660775050f81efc0b220599026c8133c0e4a03bb050981bb40e0a00578112831a200770019029c8012c0dd60b4506a581bf40dd206f1037381a4c0076114d037981bb41242082700d78016c219206f7002b80bf40e7201c70811826cc132207f500278025c01c603b701da801c407ba06f9083980c340f06070f087c8006c0c96114080e3c15fc05fa0057037581ba40dfa003b0379800640a7206f104908209c219206f708a681bb400b601af03498012c00660b4506a581b9c0e2e09b102f981c14099e066303818081c038601c70387821b40bca05670613816ec214206f903b881c44061a078307a28191c228d02078019800640a7206fd037581bc40dd2003b0379824840dce0b4506a58012c0d26114d0376806bc104e10c9037b8015c05fa057f02f981c14099e0663038181c5c13620739002d8081c008e0c41039081c1c1e7a0a55024c80c1c1bc601fb03b081946040a0b1c8183c0bf40076114d03768016c0de60019018680c1c0ef206f88103c00cc00320539037e81bac0de206e9001d81bcc124204cf033181c0c0afe02fd039c8015c229a06ed002d806bc0d2602070027804c40ca20a930544829240e1e079d001083d5421890651826780bf400ae003b08a681bb400b601af037e81bac0de206e903798248400320539001982b541e1e0f3304e2807ec061a06f88308c04c40e3209bb03b382a220be70719039c8016c037e00f1013a8009c1376013106ec415fe05fa0057001d845340dda005b00d7800640de60827037e81bac0de206e904908012c006606d904af81b5c128e0a6d038281de40be6070f07cf828b4037e06f9068c80fce05820e54817ec015c0dd606e9037e800ec0de60019029c81bc412420827086481bdc229a06ed002d806bc0d2600170025800cc168a0d4b037381c0412be0705013a8013c05e209b3039b80ea40f06078704bc81be205e307010437812340dfa06eb037881ba40de6092108a6810440fa207f502bf8116a04eb004704c8808ae004e1022802bc1bac0dd206fd001d81bcc00320539037882484104e10c90019805ac02f2015f038081c0c10de09470552816440b260aa70894400ee00320539001981bf40dd606e90378808ac0076005380b58057c0d31003b8115813640dfa06e9037881bac1146003b000c814e4002e0033037d81bbc05e2005b00308014c00ae06f902f8820ac07c2097505908251c16d2107d01b6820640ee208110419820dc0e02070f024c8121c0fda0b73075981ce405fa079f00e181f6c202e09b703a18266c229209ad013a804bc056a0129025080ac415aa0dad076a83f6c1dca0710813ac1c0c0e1e02fd038081ce40d2606eb08b283df41e02071101f98262c03ba0275015580b4c05cb02e5025040bc60dfa06e9037881bac045608a303bf81a4c0032001700198160c0e02073901788203c1036061105e08126418c9061180198005c0032022b02c181c0405e2086d03878070c05fa0773039c813640dfa06e9037881bac1146077f0349814e4168a0d4b037380814025e0129056a808a4088a04490249828b4125e07050555826ca0b0704d9037e81ba40de206eb045181dfc0d26053905a28352c0dce048d018d8257c183e0b3f03d3826cc0e0a0413078281f140e6e03a906178271c064b002f01b840bc605e2022b001d81dfc0d260019000b81ce40b0606f902f8820ac12ea0b1f05b481dc40036070f010280ad405fa079f00e180c9416590583839c80bc40456077f0349800640096030d02c1806bc0c22065d068c8006c1e8a070f010281dc40bca05a682c1c0c340e7202f10115813640dfa06e9037881bac1146077f034980064002e004b02c181264090e001b038180814010600e10517828b40e0e0705032b82b1c200a0f23037b80f8c07c2064d86e5801fa0b07030d0178808ac09b206fd037481bc40dd608a3001d81dfc0d260019029c8005c0096003305a28352c0dce0447083e8164c07c203db058f8156c0dee001b0497820840b05) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x91502ef81c3c1eca0a8d015c8332a00db06f3037381ba40dd60b4506a5826c4202a0709037e81bc400da03b305b181bd4017a0013069d83d94122a03b783f8819fa076706f3037582d141a9606e9037380e34072e06ed00d482c3c006a0c4b0186c021400910071800c81c2c0dd606f1037481bf4168a101504688005c0e120e6107de81be40f0a) (ReplayFast.packedGroup 1 0x193c2c3c18be015303818248c064e0471037a8360407b30b65038840ef60df20785037381ba40dd60b4506a5826c4202a0709037e81bc416c606f5000980edc0a56))))
def a10 : List (Nat × Nat) := [(11,0x1f20c905a01e40c2034), (12,0x7c83c41920b403c8134068010), (29,0x1f80c005a01e40aa04d01a00c0040019), (41,0x1f20e806483081680a204c82481140610288120068011), (43,0xa804201e40e205502680e006002900c8030010005), (45,0x55405402600f2071037016009e04d02080e00600290100064014008), (54,0x3601a00c705a02a011e08804301e40d006002a813408203801b80d0060010), (56,0x1f20e806482d015208603c8134068010), (75,0xf107403841920b404c8120068010), (215,0x1e20e807083601920b40500120068010), (227,0x4c02180b004601c009804001900b0038010007), (259,0x6b832418e0ae04f023c10c00e), (277,0xaa805500c8054014006), (314,0x2aa046013005802a80e006e02000c8044014008), (370,0xbf83f010007d03d018409a03c), (376,0xf907883241680850260120068028), (382,0x3a01920c705a02a414e0a404f026011e088043016008c03801a00a404000e), (387,0x4c02180b004601c00dc04c02000c8038010007), (390,0x9482600b0038010006402c008), (402,0xd8050026412c08802a806002a005), (403,0x15501fa0f0070834018e0c005b82d015009e04e024812208f046022811008003881a009a04101c00d0060029010006402000a), (473,0xe105a02a014209103c81a00aa03801b80d0060007), (475,0x1be0c7057023c10c00e), (478,0x1f20d8068031c1800b4050023c11008603c81c40c005502680e0068010), (492,0x7e83b81c20cf05b82d013c09c04902280fc034), (505,0x5841f808003e81d00b8031), (705,0xf907883341920b405002640a004801a00a4040011), (761,0x155019809803081600aa05002680e006e0190088028010005), (776,0x2320cc02e013c09a04400a0030010005), (806,0x140094030015008002080e006e0300148098040008), (808,0x15502c2090045014009e0300100044014008)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x889038180534046e0231037a81c44103e050d05d382c6c066307cb03ed40aee02da079d03c38361a029b0703004d81c04003204710385805b40e72079d037581bc40dd206fd04688005c0e1204950268800cc088a062b029481904025202bb00a6809840a56064303c38433c0c5e03370198800540fe207c107e4829341cc2061f0324808c40f660417020d81c440e0a050307c28212c10c203c902c881c3c1d320d7b037c808941135059188198222a0793080707e18447407910471800c81bac0de206e9037e82344002e0709024a813440066044503158433c0c5e009b038081ce40bde082d03258156c11960773040d8405c0b22094b076d814ac0c82001502388190c0e060a4d00a682a220b2306fd0378800640c9600170384817bc092a082d02ad821ac006606eb037482344219e08cb042d82194109e080703b98296c0e1e04d10222818ac01360701039c81a4c00960b4506a581b9c072a038d01cb80cd40df206ed03c1800ec20e60705007180384026a0663020b8158c0e0607a704d98055415120bd703e38008403aa07070006814c4186a06f504ff800a41b65009b800c8005c0e12009b029c817bc10de064b084f4026e0f9a00170384812540dd606f1037481bf411a200190349813440096003305a28352c0dce070b004d816440f4e09b305a781cdc072a038d01cb81be40dda0309030a8111402a2062b0382806a4004e03ea830ac1c2c0df20309037e81ba40dd606f103d3800640f0e0693000b81c2409a2004b001982d141a9606e70116814f40de60c5f0782805841e260079038181c14215a05fd8209830ca0b230019004d8187c103e070b03c3818fc002e0709024a81bac0de206e9037e823440d2604d10025800cc168a0d4b03738313c223e041102c7808b40a7a070f037980bec0b22039501c680e5c070e037b019a81be40dda0bb906a98039402c20c4b043e81c0c0dee061508598166615ea07da82c8c1c2c0e1e079b017d81bcc0f0e0693038483dc40a52070303208139c02c20ed50125815fe1aea0511812c82aca013700170384812540dd606f1037481bf411a200190268800cc013603950312817d418b208290444814ac002a071f02cb8433c087707c101db4026e0dea0019038581e1c0dd606f1037481bf411a20693000b81c2409a20033037c80c240136039701c380dec0876025d0072803840622070301a18133e189e0c1703d340d0e00320693002581bac168a0d4b037481b9c045a053d01a1411d60dda06eb05a28352c0dd206e703b981e6c19f2070f03828447c08b301a901dec26cc07670027002340c460f0e016100068369c1b89009b838581be4061206f5000c81e1c0dd606f1037481bf411a2001703848134400960033062a81c3c0f36009b02c78177c189e0a8d03d38332c182e025d0100c37140e05009b83858005c0e120c55038781e6c0df20309037a800640f0e049502688012c0a520641027381c14209a02c3015c8371419960703065c82a320033001703848134400660b45037e81bac0dd206f1080a82344092a0019038081f341f6e06f9004d831ec0dea077701888241413f60a1f0100831540e160cf902c780ecc0e1e0705029480adc0f3610fc8188c2d14202a0017038480e340dda03b3007280dec070e0397037581bc40dd206fd0468812540032070103e68026c18f60fb7037c8012c08760bab018880c240a2103b385a2840540dd606f1037481bf411a200170384812540032070103e68026c18f606f50025800cc1a9606e700a981f04219e022d029e805140de5015385a28405418f606f503758352c0dd206e701a280cb4105a06f3038580894028b0b0f05944026e168a06eb000b81c240de206e9037e8405411a20019038081f341f6e06f9024a813440096003306a581b9c1cc20c4f088f8163c045a053d029c81c3c0de6070b018181e040136038d01cb81bb417720d5307c982c3c01ca01450594801b6146e0702800cc005c0e120b45080a812540dd606f1037481bf411a204d100258352c0dce0019038581e7400da058f080e814f40b0a06f303c080ecc1cc20fbd03e481be40612009b01c680e5c0dda0b0f062f8316c02a6025103818248c0dea0b290663808ec01ca071105d58243c0a0e070f006482c120137070b037581bc40dd206fd05a28405411a20709073083ef40df2030903738352c13620781024a822dc16c6052b037a81fc400d6001307e4832e408ea050b038882a3413d20273004d40ece0032070b0036814f40de60781029b814d4203a058f03ce8005c0e120b45080a812540dd606f1037481bf411a204d10025800cc0f4a0f3b039d80334116e0b63029480c740f8206f5038181134046e0153056a81164049e0fcb0130837d2019b0f3b039d81bcc1e0a07a5037582d141a9606fd037481bc40dce039501c680e5c070e037b037c81bb4161e0c69062b81c1401ca0bab087381c3a00db0019038581e74002e070905a284054092a06eb037881ba40dfa08d102688012c006610cf022282b5400da0f3b050f81f0417ae0c1703e3810cc072a038d01cb80e1c06f60707038181be40dda01a100a980c240f0a00cd037a8308404c6025d021d403360e1606f903c280c240e0601530376806840dd606f1037481bf4168a101504688111415aa079d040f829d4068a0805013180f1c079609ff011c81c44049a027300f38033411190263838581be40f0a070300a981bb40f3a023706108095c04ba0261013182f1c121e0a4b006b81d340172098d0038c1e342291006d837581bc40dd206fd05a28405411a2001703848125409a2003302228433c0032070b03ce8012c1a9606e70730826c41f7a07c9020b81be40e0a030903c2801c40de60225003680d14116e081f01c680e5c070e037b01d981bd40dda06f700d4800ec161e0025062f80944198e0153011d81c44064f0b650381401b60e1606f3011281be40f0a030905a2840541cc207c9038481bac1a9606e90373801b40dee03bd01c680e5c070e037b037680c9c0075) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd4880a6c026c0e020019023881c2c02da079d037581bc40dd206fd04688005c0e1204950268800cc088a062b039c814a40c820129013080aec029a0cb9060b81c441cc2023303e48426c0de9014d800c8026c0e0204710385805b40e72079d037581bc40dd206fd04688005c0e1204950268800cc088a062b02948190402520261015d819240a56) (ReplayFast.packedGroup 1 0x4c612fe025700278038c0262018f065e8008401ae090f0525804b42116021d010b81d3c0f1a078b00de80cde0f2e))))
def a11 : List (Nat × Nat) := [(12,0x1f20c905a01e4068010), (54,0xd005a024411808802700d005c010), (56,0x5a02780b404101e80e806801e), (77,0x3e419a0c905a02440f2034), (102,0x8003e41cc0e407082d01500a1048821c0f206802680e0068030), (152,0x1e00d6066030013008003c81c40de06c02c015c0aa050026811808804202080e0060022010006402c0110060028010007), (162,0xaa812805402280d003801780a403200a), (166,0x10007c83a01920b405002440f2034), (169,0x94034016808e046022010e07901c00d0032010), (256,0x2e00f006702d010007103600d005e011), (305,0xf006703301800b404f0260100058026811808803801a00bc040005), (349,0x5c01e007903881b809a011), (392,0x2e011007802000e204f0178080022008), (403,0xff07e83b81c20b705a027813809204501f809c034), (408,0x36817409e049024411a08a), (411,0x3901bc0cc06402d012c08403a011007803800a), (417,0x9403e41d20c905a01e406802f), (473,0x11804c01600aa0380100064010005), (478,0x2aa046013008a04201600aa0380100064014008), (541,0xdf06382b811e00e), (556,0x2aa046013008a04201e40aa0380100064014008), (568,0x7c83c41d00c905a02440f2034), (570,0x4601c20cd06482d013009103c81c40da04c01c00d0040008), (615,0x7403841b00cf06683241840a20490228110048), (648,0x5c415006801e80e0052008), (703,0x5c41f80f005402000fa07403881a00b805001c00c0052008), (712,0x3f41d80e106e82c015e0a404f024811808a), (716,0x36816e0b0057829813c09c049023811402e), (766,0x6c033c19a0c9044021c090045)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b000b81c2409a2004b001981bf40dd606e9037882eac04ba00e1015c811c41242044d029b81c0405e20965079881e9c02c20aa70381414de0dfa06eb037881ba41242078303498311c177a0f550381833ac0cc607048226c1bf40dd606f10374824840032078300988026c0d26001703848134400660f6d022681c0419d60bbd029ac1c140cc607028238c1a4c0dd60b4506a581b9c068606f28116c00640df2078300988026c0d26001703848134400960033037e81bac0dd206f103878179c045a114d037981bb4124200590238821b41fd20f55080b80c2409be04ef86238095419d104df837e81bac0de206e9037982484006600170384830ac0e1e086d02f383fa410b60827009881c04223e04ed03d38218c0f8e11348238c1be40f060693037e81bac0dd206f1038580c241aba047081e4c3d340f4d022d8387800640df2078300988026c0d26001703848134400960033037e81bac0dd206f10116824841f3206ed002c811340e1603c90184811c6223e0b3503d3805841e99044d834483d520793070b0184802d2045b070f000c81be40f06009b03498005c0e12004b037582d141a9606e701168018c18aa070101e481c2c0612040580b6800e4197903c9800c81c3c002e07090031831540e020739037e81ba40de206eb002c81bb4114605e703c1804c409a2004b001982d141a9606e7024982cfc1f0e0c2b0295841f415aa04f502c680f6c0dee1077009980a1c0f3a0ce48143c21b4129a08cb052d816fc202e085b0236820840b920a408116c1c3c003206f903c1804c401360693000b81c24009606eb05a28352c0dd206e701a1808b40e02115b03858124c14b60821037a82ca401060bbd038183d6c072d022d837381bac168a0d4b0025800640d26009b01a18005c0e12070f02f381be4026204d10245813b40a62022d01438251c129a08cb0410824740b920397838882a3405e702f3048740a1e002e0709024581b9c0dd60b4506a58012c00320693004d80d0c0df20783009881344006606fd037481bc40db20309088f8300401ae07a700b082acc1822096d038181c140d56096f085681bb2045b00170384813440916070f02f3813b40a6206e7037582d141a96004b000c81a4c01360343037c81e0c02620033037e81ba40de2070b01848317c22b600d700b08447c0ee20ab30381827a413660d2f0042825bc0e0a06ed00ccc009c18690131804d800640d26001703848012c0dd60b4506a581b9c0b1e022d02cb814f40a6a0539029b816240de6070b03bf804c40e020287037c80c240332006301a182eac01ae070f03b8823ba0687077f00728038400f2087d03b281d44214e001e8143c005c0e12004b000c8026c0b1e022d02cb814f40a6a0539029b8162402620701024581bcc0efe070b0349813440dd60b4506a581ba40dce02870184806640732038f01be80e24080204030376802940f36021d00b081c0c0686053104b3813f413d20bff038880684015e0251072f81a7c0dea087f03fd8199c078a087d03df80214072b097f04d840d0e0a72070b02c7814d40a6e058900258005c0e120019004d808b40b2e053d009881c04050e019901be802940f360403020081bc40dd206eb037e80cd407120309037981dfc0d2604dd0273813c40e0a092d016180adc04a20343043e81a7c06f706f50333821fa03330539038580c24002e07090025800640136058f01168165c0a7a0535029b8162402620701024581bcc0d2604d1037582d141a9606e7062a814ac0a52070f0273813c40f36021d038283b5402c2092d0381827a4058a0cb900cc832ec0e210287800b81c2400960019004d8163c045a0597029e814d40a72053702c4804c40e02048b038581bcc0b0a0693026880a1c18aa0889029482d6c0e1e04ef03db81e6c04b203868143c1c2402620701037981dfc0e160693037582d141a9606fd037481bc40dce039901c780df40dda00a5017d81e6c043a0161038180cd406f602590161802bc1566028700d080ac413d204f1029840dee0e12038901be81c2c0dd606e9012880dec09ba051903ed820cc070e0409040e81bd4198e023b015e40e1e0e1606eb037482a0c15020711072f81bd206f7070b038481bac0dd2053104b3813f417fe071104198397c0dea033f840e82a040811033581c480df409da0873041c827dc0b81021d83bf800e412b900a5837e81bac0dd206f10052404c60de6077f038581a4c0dd60b4506a581bf40dd206f10373805b400720cbd06bd80c2405de070f037c81c4410720dbd082c81014081207df071e4026e00320693000b81c2409a2004b001981bac168a0d4b037e81ba40de206e70468812540136070100988163c045a0597029e814d40a7206f3038581dfc02da0335037c8087406120c5f056a832f4072e00590226809640a5606ed01a182a3c06d6036d037a826cc1e7607ad02598426c1f09033581ca8189406170829012bc22240e3e052a810ec1c040e16016d03ce81bcc0efe0739034981c240df20309062f832f4072e026102948190402510131800c8026c0e020739000b81c24092a06eb037881ba40dfa08d1034981344009600330222818ac08e2070b03c381e7402da013101858179c0b2605f5038781be413060705020b81e9c21d2061b011283c14042f007900a6c096419790131804d81c04003204710385805b40f3a0787037581bc40dd206fd04688005c0e1204950268800cc088a062b039c81a4c0096014d01ca80e5c06f606f90184804c419aa0255012e80984004200d704878292c025a074f03c681e2c031f079108a4404c6002e070900a680e340dda0019019a80cfc06f6038701cb80e5408e2070b03c381bac0de206e9037e82344092a04d10019811140c5610cf03178026c0e02004b0324804c40e060237011881bd40e220ba703ed824ac0a6204df026d800ec0e090131838581be4061206ed0380805b40f3a0787039c81a4c0dd60b4506a581bec0dd206ef03738305c08460e6104d881c1c082e01a1001b804c40e09) (ReplayFast.packedGroup 2 0xf89010e8058402da06988226c1be4045a02ff03c7800640f060131004d8005c0e1204d10025800cc0dd60b4506a581bf40dd206f103738124c0bde044d0031801640a5606ed08a68228c20fa0c2b01ed81bdc20ee00e5006d838041e2a00c30060820840e220cc102a5814340e0605610473814e61ba60b9c8226c1be4045a02ff000c81e0c0262))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd5d059a811c40e02016104908313c0791053d822681c2c0df2022d017f804c40136001903498005c0e12004b001981bac168a0d4b037e81ba40de206e7002c81bb4229a) (ReplayFast.packedGroup 0 0x3c98385814f41756))))
def a12 : List (Nat × Nat) := [(77,0x1f20c905a02440f2034), (82,0x10007a03981c80cd05a02780f8034), (152,0x1f20e906482d00f2034), (166,0x9483c01000710340134060011), (199,0x5a02780ba04b01d00d003c01c), (204,0x11804c015c0aa0380100064010005), (267,0x7802a010007103401340700300148090022008), (270,0xaa80f0054024010007d03881a00a00380148044014008), (278,0x7c83241800b403e01e40d0034), (299,0x8003841b00d006082e01600a004902280c0040), (323,0x4001fa0f907a03c41d00df068031c0f8070), (377,0xa003000fe07902080f8070020), (389,0x8003841b00d006082e014009204882280c0040), (410,0x10007e83d01cc0e407083341840c1051028412408a), (415,0x2000da06082f01700af04e0248114040), (417,0x15502820a804801a00700290100044014008), (445,0x3e41dc0da06082f81680b004f027012407902080d005c027), (451,0x5c01e00da06082fc16809c03c81b00d0034), (458,0x2aa046013008a04301600ae038010006402200a), (459,0x2800fe06002d015c07902080e0068020), (484,0x7c83c01d00e106c03241840c005a028812409004502000fa079034012008203801a00c0022008), (514,0xaa80f0054024010007103401340700300148044014008), (550,0x7c83c41920c005a01e40d0034), (568,0x14105a02a012006801c00d0040011), (623,0xf9078832416807c03c8130068028), (631,0x12008003881b80d004d0180080022008), (666,0x1e20e806c032416808802a0138090034), (667,0x2f811007883a01c20d806482d015209003e81e409a04802080d0040011), (668,0x3b81da0ce05f02bc13c090043013c05c011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbbd000e80e64000e006304b6826c200370019000b81c24005a05f50385820ac019e070308af804840dfa06eb037881ba40052092103bf804c411020701039c8124c11961017004d81a4c00960b4506a581b9c00f2007f014580a0405220221010d8073419da071100f78006c13620007039a822ca003700cf0381804840e2201ef000c8005c0e12002d02fa81c2c1056115f037e81ba40de206eb00148228c0dda077f0098822040e02073902498156c0ee608cb080b83f640e1e009b03498134400960033037d81bbc0dce0f3b04b6803d400c60399000d8325c009e02db00e982f1c05a6022d816c81d341a8901cd800c8005c0e12002d02fa81c2c105600cf03818457c0242049300988156c10d6088103808232c202e094d004d81344006606eb05a28352c0dd206e7037a83df400d60069016d826c4204606f703d2825b401ea03d707e583ce40e2201ef0069c395c05a500cf809081bf40dd206f10375800a4114606ed0490800640efe0017038481c2c0262002d02fa820ac11020701039c8124c0ab6086b04658405c1fb2070f0349813440096003307ad815340a8a046d037a82afc089e07ab056a81e9c1f960f0502b18008c00fe0069037b80f5c1b6d0023837381bac168a0d4b0374826cc0e22047304f4809cc05ce050b028480b74137a1101016c8008c019e00d30091c0aa422910121837e81ba40de206eb00148228c0dda0921000c81dfc002e07090385804c4005a05f50415822040e02073902498156c10ca086b03b983f640e1e08cb004d81a4c09a2004b001982d141a9606fb037781b9c0a560531057280df4071201d5075a826641356099d04d3825440e2601cd022781eac15aa07a704d983f2c192e0f0503da823e409b6015503a081c0c0a9a0545023d81bd41fa601210091826940e2a01e9003c8301c010600230005c007c0016114880f4c0884043609ae80e6c1dfc0e1605f50415822040e02073902ad81dcc1196101707ec81c3c129a0693037582d141a9606fd037481bc40dce07bb042d826c4157e00e302a6833b40e060f85038882ef4020a000702b780b9c056a0f47037b80f5c07d205a50204843cc191100e383bf81a4c0dea00c98002801ac0127001f004180254006f08b5003f400a60032077f03858005c0e12002d02fa8124c0262082b02ad81dcc1102070107ec81c3c1196009b03498134400960033037582d141a9606e90373830ac088a0ad50014814ac0a62039901c7807540dda0c9700aa81c0c0a9a0663060b8108c085206f50382826c40e0e01a90002800dc010f006b00e3400a60e1606fd000b81c24005a05f50249804c41056055b03788232c00660c2b042d82afc1102070102688111415aa001903bf81ce40ee60fd903878026c0d2606eb05a28352c0dd206e7023681c0c22be006301cc80e3c0a320bbd064b81bb4039a0705020b81e9c13660f0505eb810cc0f8e07c104e381c1c005201e9079f81bd42106056306d94018e003200170384800b40bea070b041581c0c22be0131044081c0415aa077f039c8124c0ab6086b040381dcc1fb2070f004d81a4c09a2004b037582d141a9606e90373825ac111201d5009483eec0266012f04d883c041efa07a5078283c8421a20fcb002cc33cc0795002d809880064002e070902688012c006606fd037581ba40de206f903c1808b40516002d0031801640dda114d0451808940e16049302f7830ac20fa08cb02958163407b61017023681bdc0e06008703c783d240e220abb037a83c54017a0069000682892010f070b014381c3a005b022d014880a2c003206f903c1804c401360693000b81c2409a2004b001981bf40dd606e90378800b40e1e00e3038580894079206f3006b8243c1242077103b580a14188e016d012a827bc049a06f505468024c010e0d93011d80324017a0703037b8448c20890285837e81bac0de206e9037982484002e070903878179c09a2003303808447c091604ed04398091e1ab2058d02dd4038e002e0709001681c3c0bce022d014080a2c0df20131000c813440dfa049304368038c0e0204df08b0813b4044a11730406820840a6205bd06da8117420c608cb037a821040b92070307ea81c44001a06d105384038e005a070f04368005c0e1205e7011680a4405160019037c81e0c0262009b03498134400960033037e81bac0dd206f1007181e74044a03c9012381b640de600d7049083ccc1e0e0fe903b881aac10b60c97027a8218a01c70019039c8005c0e120493001681c3c0bce022d014581be40f060131004d8134400960033037e81bc41eaa0a5b04a68232c0de6080904108333c0e0a00e30070804bc01ae090f03b582a340a02053f02a181c0c118e086306fb8055409ea08bf05134038e0dea0739024981be40f060693037582d141a9606fd037481bc40dce0bbd000f81c0c000a0f5b04d88408c151a07a504b682a9c1e0a00f504878228c138600270376400b6045a0291014280a0405160019037c81e0c0262009b03498005c0e1204d10025800cc0dd60b4506a581bec0dde06e703c782eac05be00e1015c80f240e16049302f78232c202e044d037980884043600e3039c81e7c177a001f038183d6c0a9a0711054681bd4220202d70005800140a56053106a28408c0fbe0e4100ea82754005a07048071c1be40096001903c182eac01c202b900198005c0e1204d1004d804c4045a029101e4811340de6070b02f78124c1196101700738038c0d2606eb05a28352c0dfa06e9037881b9c0e0209470410830140dea0705029b8228c0dda004700138408c000a006b029ec233c003d0537834981bac168a0d4b037e81ba40de206e7062781e9c13660aa707a8411360e160131004d80064002e07090268800cc0a6e0f5681e4c038401c60693037582d141a9606fd037481bc40dce02250623845340de6070103768011c1242048b06278111402fe09b2817fc009c0e09022d800c81be40f060131004d81a4c002e070902688012c006606fd037581ba40de2022d017f811340791) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x170384800b40bea049304658405c105600190268800cc0dd60b4506a581bf40dd206e7001480484019e070308af8013c01060147000d81d441e0a102304d98001c0f56044f042d83e14020a0505009f4013e003200170384800b40bea070b04158033c0e06115f03bf804c411020701039c8124c013606930268800cc0dd60b4506a581ba40dce) (ReplayFast.packedGroup 0 0x14c1bcc07ba0b7a800dc1c2c0262))))
def a13 : List (Nat × Nat) := [(5,0x2200b404f02400b403a01a00c005e02000e0044018008), (13,0x3e41920b403c81c0068029), (17,0x2520fe07783841be0cf05a02100fa079037011006802f0120064018008), (20,0x7c83c41920c206082d01480a20490228068028), (22,0x1f20c906002d00f2034), (27,0x9704a015c0a803700e006002f014809801c008), (44,0xe106e83681aa0c105802bc1540a6049023811402e), (67,0x98043016008c03801780a404001900b0038010007), (73,0x15c0a804801b807003001780a404c0200088038018008), (100,0xae05402400dc03801800bc0520200088030010007), (105,0x17e08003f81820bc05c02c010007f03b01b80bc02f), (113,0x5a02b815009003700e00680290100044018007), (145,0xb404f01fc0fa07b01d00d003c01c), (244,0x38183a81cc0e403c81a80d2029), (278,0xbf03f810007f03e81d80dc066032017808403f011007002e00a), (291,0x4001fa0f907603701b00d006482f0152092045022010807c03c81a4090028), (383,0x1a80b401a006402a005), (667,0x4401e20e8070836019a0c905a024011004801a00c0040011), (670,0x97044015c09003700c005e026010004401c008)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27704f44009e006a001b0330800a40d12002d04158013c044a001903c38005c0e1205f500988026c0d2604d10025800cc0dd60b4506a581ba40dce021b04698311c0e02086f0795802040a6e0705014680214056e004900238009c204609b303958447c1a7e0aed000f81c3c1f3e06db01218092411c9028d834981bac168a0d4b037481b9c16520079037a81d940a9a0f4e810dc00a4003600350344800b41056004f0112800640f0e00170384817d40262009b03498012c0dd60b4506a581ba40dce028d00d481c140102070100b68311c00720083067482ca40f6e087d080b81bd40cd6017f856c815820103003500278006c026200170384813440066086f036c8257c182204e70039c34fc1cc1003580148006c005a0131004d800640d26001703848134400960033037582d141a9606e70039802040e06021b01cc80e3c0dda017f038080b5c082209730383806840dce06eb05a28352c0096001903498026c003600290039800b4002e0709010d80e64071e06ed00bf81c04026204d1004081c0c006602d70208825cc0e0e07190811800d4080204030184817d4009e028701c480df4044a07870374802bc05220251034f825fc010a0b2901bd821f205af06e7037582d141a96004b000c81a4c0136001b0014801cc005a001703848086c0732038f0376805fc006a07010027808940f0e01310268800cc0dfa06e9037881e9c12da0f05034a8103400f202c5885681c12052306e903758005c0e12002d004081c0c0436037d01c481b9c168a0d4b0025800640d26009b000d800a400e6039901c781bb402fe07010140808940f0e05f503b381e6c00f2070f069780214223e03bd0382409ce004e09b2811dc1e1c191d017f811281e1c1aba0c4701468234a006b002d000b81c240436038f037680e640102004f02fa804c40032069302688012c006606eb05a28352c0dfa06e9037881b9c0e0202730042800d409da111f029881e9c136609e904b6805fc1869003580168005c0e12021b01c481bac0dd2037d0268817d4009e0081038181c04050e07db013980adc04b2001b00148089400320787038780bec0f36025101c3800d41cbe023b03888141c12ce05d302788139c0b62028b876a823da006b001b0014808940032078703cd80bec04e6025901288005c0e1204d10016817d4009e0081038181c04050e06f502ab800d2050f04dd027e814c2006b002d037a820740dd206eb000b81c2401020703010d80df4071207010140809cc04b2038f03768013c003600290112817d40262001903498134400660b4506a581b9c0fb6038703fd8102410fe03c501eb80cbc0f7e06f70730826c41e460411001a82734050b0429022740a0610320817041983a2204e7070100168005c0e12021b01c480df40102070300398013c003600290112800640f0e0693002581bac168a0d4b037481b9c16520c4b003c81edc0dea06f703a88207407ae09b3048c8104410660221885981f6a043700810381801cc009e001b001480894002e07090016817d40262009b000c81a4c09a2004b001981bf40dd606e90378825ac0a560cb904f481c4405de027300e6805b40e02096f0678813c409ce06ed0387806840f360ed5014e807be054202c500e9c2acc056101cd83c381a4c0e1206eb05a28352c0dce0039010e832f40e1e0cf103804020600e6001b0014808940032078700168026c0d260017038481344009606eb05a28352c0dd206e700b0800e41af6070f041c805bc061202ef004081c4407ae06f7069b8020c163a040701cc805f619de06f480b7c1c3c1072016103c381c240dd606e9065e8092c15ee070103b9808c419e204ed038880df407120e2c8040c00b40036001900b0800a4044a0787037381bac168a0d4b002581a4c01360073001c835ec0e1e0839000b81c240dd2008101cc82c7420120083037a81edc0243081d048c40206003600290112800640f0e06e7037582d141a96004b03498026c00e6003906bd81c3c009e00170384800b40bea04d10678825ac11120b5b0380813cc0f3a03868039c013c00520019000d81e1c005a0131004d81a4c002e07090268800cc0dd60b4506a581bf40dd206f1037382484104603dd033a840c4088a04470376801cc189e040d03d3826cc0e0a0c17078281f1c0e6e0c2f038180eec1812081101cc825a200e700290027804c4002e07090268800cc0dfa06eb037881ba412420445033c8111c005a067501ee8208c00360225000c81e1c0bea009b034981c040e72079d00b6801cc0e060c170212839840f66041701dd81c140102025501308311c0252039907ce402060dce06e9037582d141a9609b1041181bf40de2024b06bd80bbc1d2e070f038880df407120e9a8039c006c0032070100b6800a4009e0131000b81c2409a20033037e81bac0de206e90490811140cf2002d033a80f74044a0787004d81a4c0242079d039c8095404c20c47054480e640d06096a8027c006c0052022500168026c00320693000b81c24009606eb05a28352c0dce048b0249805f4090a07010381801cc007208230027401ce0f3a017d03c3817d40576024b06bd808dc04620239018481c3c0dea0711041c823f419de03f102c38146c1609004f800c8005c0e12048b038081ce4090a0703000d805f409260029011281e1c005a0131004d81a4c009606eb05a28352c0dfa06e9037881b9c124203dd033a8013c077600730040826c4000e001d012a8048605760d7b011b808c40e1e06f503888033e10720afc8040c1a4c0dd60f0505e28020400c7008307be4013e0cea0225037e81bac0dd206f1040881fd412d207a701cc80df40712051f079380bec05de10ed0388400a60036002d00988026c00320693000b81c2409a20033037e81bac0dd206f10379827141242082301ee83c1c183e044902238226c076a0701056a805bc090a06f503fa81fdc0e72079d07e581c0c1c520ecd01cc83612003700170384800b40bea0131037e81bac0dd206f103858124c1056055b040a8006c0051) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x701039c81e7402da001d009482b5412da044f04d881abc0e5600070381827a41bf601a107a14011e0032001b03c381bac168a0d4b0025800a4006a0689011281b9c0dd2002d04158005c0e1205f503508013c09a2002701cc8222415ca071f01eb81bdc1a6e02a1012c804c41e56008106708405c0e0a070f07cf806a405f6079b012980a7402c2) (ReplayFast.packedGroup 1 0x4f06eb05a28352c0dd206e7001380e6415ca096b044481b740e3e06db01eb81bdc1a6e0083009980644008e))))
def a14 : List (Nat × Nat) := [(13,0x1f20c905a01e40e0034), (19,0x2000f907883a01c20d806803241820b405802a012007903881a00c004802000e00680300148064022008), (20,0x1f20c905a01e4068028), (26,0x1f20f006482d00f2034), (39,0x1f20d106482d00f2034), (49,0x4a419c0cc05a02b812409002800d0052011), (57,0xec06e034019a0b40448218098034), (103,0x1fe0fd06082e015e040), (144,0x3841820be05e02e015e040), (183,0x2e00f006c03241820b404001f00e2068030013c068011), (190,0xff07083041780b4050010006802e), (191,0x2000f107703a01a00be05802bc14c02e), (230,0xf006c03241820b4054028012008003881a00c005001c00d0052011), (233,0x17c09403f015008003e81d00d806802e00e0052008), (247,0xbc83f015008003e81d00d806802e00e0052008), (272,0x3841a00cf066831017409e04e024811404c), (285,0x5c02200f004802000e20680280080022008), (313,0x155011408402a806402a00a), (320,0x1c20cf066830417a09e04e024811404c), (322,0x7403601a00cf0648310090047), (323,0x8003841b60d8068033c19a060), (325,0x17c07e035016808003e81e80f205c), (354,0x554094835016808a042011006802900c8044014008)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x353083c4040e0926070b024281c0c04620b45024a840540d2606ed08a681e0409160701039c81e74092e04d9037e81ba40de206eb0451800641a9606e7000e80954028e0cd50127829340bee02e90113804040206059b0387826c42046044907a0815940f4a00f5807a83f2a01a30b45024a840540d2606ed08a68124c0e160781024581c040e72048503818125c0dfa06e9037881bac1146001906a581b9c169a03db0668826c416be0711000381c1c0462001d00f3804041161004f8376813640dfa06e9037881bac114600190027806241112052b0294804640e16094d006881bdc07b609f906688304c0b3a036d084381f840e2203cd01e880d5c0ffe07db00c9816d4112900d18376845340de206fd000c806240232070b014881be40efa08cb080b813640a52052b04448013c013e00d106fd8140c0a0a07110060804240dea082102a38220414b6055b038081c3c0ee60abf001481e3c05da056f006d8168c05720185880d80ac2021306f9006081c0c229a009f03be81c2c0bc6102f05a2801a402120149070080bb40e1e0a9d052d83154202a082103808056c1e05014b839c83bfa0293009f03be81c2c0ec6075b03c7805941629010d84108296a0213070302f184534205e06fd037481bc40dd608a305a28352c0dce00e500a5834cc00fe010d008481d441e0a013f08118001c1df500d18376845340de206fd000c81c2c052206f903be8232c202e094d026c81ba40dd608a30383805240e22027900f6806140a9a054102a281bd401a201d08148c24cc1a5a082b07d9403460e2200d1037c407460dfa06f10387821b4118e05a30609816fc03230879079a4034601a2078f017680b4c05be0f7280c2c1c1c0e2201ed013c81c2c0dda114d038183e3401f2114f03f78056c06da03e501f081be401820185037a8208414b6070f03c780bb415310185838181c4404f2070b00348356c211e02ed00b2c20840cd90149838584534205e0019037582d141a9606e903738140415760cd102878000c0e0606f5037c803e40eee00bd003483c7402b2008b004c805241a66010d009f405660dea0703038581bf40dd206f103758228c168a0a730006836bc202901198376813640312052902958013c0bc6114d081781bf40dd206f103758228c00320b4506a581b9c044e078100b2832e40a06050d06688143c0e060707037b80564053a070f03cd80adc0232013300c8806140e0a0e51027581c0403160f3b00cbc03ac1c35018b837b81c1c0dda06eb05a28352c0dd206e70730826c4069e003d07e380dc2030b070f038381c0c01f20019066881bdc0bc6114d0817813640dfa06e9037881bac11460b4506a581b9c03a2019701488139c022a041300768114420460f3b07c2800f4108e084d02b98062c0b46018502b540ade0f020227083682fac07ca0f0501b680aae00860fc68148c178c0e0200e9014883dea053b015903c08089c0bc60bf7062a813d40e0a070107bd803a40f3a0291808c804dc130a0bea80b2c1bb4229a004f011381364031205290295822240bc606fd037481bc40dd608a3000c81c4405220bf7062a813cc09ea070503808059401d2029d01ed8304c2092036d02da816e407a2057901e680d5c118e02a186d28222a053b06ed08a6840bc0dfa06e9037881bac1146001905a28352c0dce06f7014e824cc07c20c6d06338069c0fde04b504d8800fc1f8d029d837b81c040f3a0781037582d141a9606e9037381be405ee0f1d00608312c01ca013304808036a05230711037684534205e06fd037481bc40dd608a3000c81c3c032601a10499834b407c20c6d0633821d4096a101b0254815ac04f70847079a4064e0e1e06ed026c81bf40dd206f103758228c00320b4506a581b9c158e0b4d01ed827e4182607050730826c40b3a036d057d82d7c0f5a034b01a88406c03a20579043a815f406c204510383813ec1f0a056b007f8065c03da046504298061c08be019304c340626009e06ed08a6840bc0dfa06e9037881bac114605ef02f38177c0bea070b038781c4403420b4d037e81ba40de206eb03768228c09b2114d08178013c0bea05ef03858179c0e1e05df038880684158e070501ed82d7c0e0e019701b680d8406ae09f9037c81e3c0f0a022702fb80064168a0d4b03738398413620afb03d68114401fe0277012880974031208848128c1c2c0f36114d011382d1412ba025104aa80564046610150132c1c0c21ca06f480c4c1b9c0dd206eb05a28352c136200ff03838065c0e1e078f038581e6c0f0a071102f181bf404be02650161823c4055202ab01488406c0b3e0579013d83e14030e018903a58061422920115002a80594202a08b70380827ec15610291838581c3c0f3602b107d4807440e02052f043d83a54051b083f07c6409de0f360249012880994058608f1016580b1c030d0249816880b24059e0243847880896057e0186810dc1e6c04b202b704a48094203530785004f80304199501a1837c81e140dd60b4506a581ba40dce06f7078e841b4018200e506654013e0dda04d9037e81ba40de206eb045184534168a0d4b0373841f4088a03e501f080f6c0df206f703be802040bde05e702fb8177c0e16070f038881e3c01820ccb016f804d4009e052f00428398413620f2306278105c0e02070500ea8360c202a08b705b181bd40026103e8042c305c17ae0f188027c1c440dfa06e9037881bac0dda08a302228011c009e0c17075b402060dfa06e9037881bac0dda08a30223811140a56052900238013c0f8a037103f08129c034d004f838381bdc0dda06eb05a28352c0dd206e70730826c40f62003d01b8801260fde0fc68023c1bf40dd206f1037581bb4114604470222829dc096609f30730400d60e0609e9065c8142c2205002987ce813ac0e090019837e81bac0dd206f100198005c0e1204d10098800b4009e0019037680e3c004f03e1083e400660052001b001a81a24005a06a104158013c044a001903c38005c0e1205f500988026c0d2604d10025800cc004d) (ReplayFast.packedGroup 3 0x20706ed08a68124c0e16078105a281254202a048b038081ce4090a0703024b813640232070700f38040a023306ed037e81ba40de206eb045180db4168a10150349845341a9606e7073e80d8c1cc209b1079182bec000e001d04e883d8c19b901038376813640dfa06e9037881bac1146036b01b68013c0926070b024281c0c0e22023105a281254202a069308a681e040916070103ce8125c00320d4b037381c1c0206000704d88408c0f4a0f0501aa81f1402120119078f81c3c05d20cd5078b83c2c15aa0448808cc45341e0a07a5038581c040f3a0b45080a813640dfa06e9037881bac1146070500d38391c0faa07e1078b83e340bee052c8084c1e9406d6))
def a15 : List (Nat × Nat) := [(12,0xf906482d00f2034), (19,0x1f20e806c03401920c206082881400990490228090018), (20,0x2000e106e83601a00b4050017409a034), (26,0x5f82000e106f83601920b405002000dc060027010406e034), (35,0x3a01be0d806b83401920b40500120068018), (36,0x1be0d605b025c10c016), (39,0x1f20e807083401920b40500180068018), (64,0x10007403841b00d006482d81680a00300120068018), (66,0xbf03f81d00e106c03401920b605a022010e0800388120082034), (104,0x1f20e807083441920b705a0280068018), (122,0x3901a80cc062821009a005), (129,0x1fc0f907403841a20c905c02d81680a003f8180068018), (132,0xd805c0288140099044021c030015), (134,0x3f41f20f1074034015e070), (140,0x3a01b00d706482e016c0b405002400a004f01a00c003000c), (164,0x3e41d00d005a02a00fe070037010407a03701a00bc052008), (165,0x2b812006e028013407c02f013004401c008), (172,0x1f20e106703241680ae04c81c006800f), (178,0xf907883a01a00b405781f00e0034), (194,0x17c07e03e41ea08003e81b00b803c), (197,0x3601ac0d505b02d014009e0440218068018), (200,0x1fc0fb07b83981ac0b6), (203,0xa603300d805c0280134092005), (208,0x1800b605a02a00fe07d0388124068029), (212,0xa003000fe07d038810406e029), (232,0x2000fe07c83c41d40e807303601ac0bc05a01f00f0034), (269,0x9483f01e008003f81f40e206802a80fc078030), (274,0xbe83580ec05e02c015c08c016), (289,0x1f80d604001f40f407603601780b005702a8118078016), (292,0x1f80d604001fc0fa06f03601600ae05502300fc078016), (296,0x1700780384168099044021410007f03e8124068030), (306,0xe105a0264122088042813806802e), (315,0x7e03c01ac08003f81f40e206802c015c0aa04601f80f0060016), (317,0x1fc0f707903941ac0b6), (326,0x1fc0df06b033819609e), (328,0x8003e41e20e806803241840c105102640f0070), (336,0x3f41f40eb070837417c0bc059027812408a), (341,0x35816c09e04b82180ae037), (347,0x55409403e41b00d605b02d01500a004f0264114088038815c0920370148060014008)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x165841081bd201fb06ed0027845340dfa06e9037881bac114602d1002883984168a070b00ea80b640bde049304658405c00320291037c801840dce0d4b04d8840bc01c2018d007e82ff402ca070f039c8447a01fb06f1037e800640dda070b0249817bc052206f9037381ba40dd60b4506a584534114602d10028826c4009e04d901f283c7416a20b5f083e8167419a203610383803f40d86071100ce8061e03b6018680b2c1be400c2070b05fe8059401c502d9837881bf40032070b0249817bc052206f9003081a4c0dd206eb045182c7c153a0635011481dcc10de0aab038781c040e0a01c300b581ce4119202d780978366a05a30b4503c081dfc013f01d50385401460dda06fd037481bc40dd608a305a681bdc1e76004f08a6840bc09b2001905a2801440e16049302f780a440df201d5039b8018404c2009f038183d6c154e071100b983a94057f00e105ee4027e0df2006103498027c0e1606eb05a28352c0dd206e700af83024010600e108c182f74157607108130c36bc0c6a07c1086740756158210148028c1bb40dfa06e9037881bac11460b4d037b845341e0a004f081782d1400a2048b00ea84054023e08b705b181f34188a05e3011381804063a06f5037c82fac0e0600998034802f401320e9e80eac0144091606ed037e81ba40de206eb045182d340dee114d078283cec009e102f026c81a4c0e6e017900ea81f340c6a1081083e8305c0dea03e501f081c0c00d206f905a38093e0106007e80eac013c02f20f3b039b81a4c00a2048b037681bf40dd206f103758228c169a06f708a683c14205e04d9000c80754044e06c105f58096401060aff05c181c3c0df20b6902f3813b4126603e10633820e4103a0533048e82d6c06aa05c500fac20bc1d0101d5879d81cdc0d26048b0376845341e0a07a50027813640dfa06e9037881bac1146107d053c8371c088a03e1038281f14082606f901b880184005e09c704f3401460dda06fd037481bc40dd608a305a681bdc1e76004f08a6840bc09b20b4506a581b9c0e02079d039d8014407ca03e1037c80c4c023a0c1703818047c0d26006100ea83d1418c610f103c681e2c01c2012f05cf8243c1fea071101fe802fc22920355079740756168a06fd037481bc40dd608a3008f81364182e0703037c80c4c0f3a06f703228433c224207c703e0818742102081f0402843aa023f1069080a40476044e106d03608040e04b20c788028c1bb40dfa06e9037881bac11460b4d037b81364168a036d073e8404c00a200db86508405200a306fd037481bc40dd606ed0451839f40e0e04d901b681f1406aa0109002781c0402d20f3b039d81e74169a06f708a683c140f4a102f05a28352c0dce0693002a81124219e0ad507138271c025201f504f34013e0dda114d0817813640dfa06e9037881bac1146001905a28352c0dce004f02458124c092a0497024281c040e161015038181ce40f020693006881bdc0206005101b68328c02320707008081e941e760f05008480d540f8a005507a08112400f30a01038240156187602b68028c040c009e00d1037b82d14092a1015034981bb4229a0493038581e0409160701039c81e74090a0703024b81bac07ca03e1037c8093c0e0e01010782801e41e020f7d07908014400aa0b3703c780c0c04c20133009a8335401b610d1011c802de07fa08b8802ac013c09160701024281c0c00a2011d05a281254202a0693039c81bb4229a0493038581e0401a206f7008180f9407c20497012781c1c02020079037583df41e421085078081e940f3a102f026c81bf40dd206f104518352c0dce070f0165813cc09ea04e900d3804ac06e2013301aa81f140f86106d044583b442106083502b28298a00a306ed01f081be4168a004f024a8405409160701039c81a4c229a0493038581e0401a206f7008180f94092e048503818093c0e0e0101003c8244400aa0051000e83c041e0a04d9037e81ba40de206eb045181bbc0dce00b7028b8047c0e1e0ce702798069c06e2035508a481d041115011f839c81e740f1e030300ea8047c02560261009a824fc19aa10ef03ab808bc1a8d011f818181ce40f3a011f009d843d419a900b7808181bb4229a004f024a8125c090a070305a28405409160701039c8124c0e16078100688093c0e0e0101037581bdc07ca03e1003c83df4210a06f903498244400aa0051079d8177c0f3a102f026c81bf40dd206f10451814b4059604ff028680c0c2292107503a0843bc044e07db009a834f41a9e0ad504c082ad40891007988a683c141e7606f905a281254202a0693024981c2c0f02048b038081ce40f3a048503818125c205e04d9037781b9c04aa00830097801e42306007f010c8087c210a0069005b80b1c05960b37018180afc045e0cd48165c177c0dfa06eb037481bc41ede070e8163c1bf40de2077103c78444a057f00e1087782764196a00db03ab81d241d5900b7815a804bc01c206f9038081e740df606ef03738145c1d0a07050673813ac0e1e012b066581e3c0606011f005b82764056602b1014ec1d5c04f307a104f2404060dee0b45080a81a4c0dd60d4b037481b9c13620f23000380404007a0c148127c1bb407c206f901f28040c0bbe004f006881bdc168a0495080a81a4c229a0493038581e0409160701039c81e74090a0703024b840bc09b2001903758352c0dd206e70281824c40aea05a300c9807b413620f23000380074010602b508c1801fc175a076302da81c3c060601d500c2407b60dfa06e9037881bac0dda08a304fe81f84095201a680c9c1be4168a10150349845340e160781039c81e740dd60d4b037481b9c046202f700608335422420255012c80974003a0193006d4040e009e00d1037b82d14092a1015034981bb4229a0493038581e0409160701039c81e74090a0703024b81bac1a9606e9037381c440462010301f280f840df202f700608335422420255012c8097405c6001d006d83adc03270011000381d8c13620189886883f5a020707110027803440205) (ReplayFast.packedGroup 2 0xb5b049982bec0fda03d1037b83c8c007e0fc707f3812dc205a071102288089c0d8202f502428414c0e05018d80bc81a4c168a031300308449c13ce0aed03b681b040e5a1006807ec1bb4229a06fd037481bc40dd608a30168801441cc2004f000c82d141a9606e703858124c0bde029100ea81be40d260061016c803f417820701035a8251c226e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6c106ae80b7615fe02d9888f81c3a007f004f007e805e40d2606e7037481bac168a0d4b0376845340dfa06f1045180b4400a209b1073081364003206f902fa80f8418ce) (ReplayFast.packedGroup 0 0x2e9837b83c740c9902e780bc81a4c044e))))
def a16 : List (Nat × Nat) := [(31,0x3e41d00e106482d014009002000d0030011), (39,0xf907403841920b40500180068018), (40,0x1f20e807083241680a004380d0060018), (42,0x55407c83601ac0b605a02a014009e04c8228110084038815c09a04901b80a404801800a0028010005), (60,0xf506a033018a0c205a021009a034), (76,0x2520ae038813c08203701800bc05200e), (79,0xafc0f907403841680a004401c0068010), (91,0x3fc1dc0af053023807e02e), (109,0x15f81c20c90500238110010), (126,0xf907403841920b405001c0068018), (128,0x2d8168090043015c0a004f01a00c005200c), (129,0x9483c0100071034018409a030), (142,0x15501c20c90540228100071030813409203801b80c005200a), (143,0xafc0e80708324140099044021c090010), (178,0xf105a02c406802e), (195,0x15606b01fc0ec06102c015c08c016), (196,0x94035c1920af04c823810e03801800a4048008), (198,0x11007403841b00c905a02a0120088038818408203401800a4022007), (201,0x1e00d7064830016809904801fc0a004f02680e006e034), (234,0x57e07c83c41d00e105002200e0010), (246,0xf506e835c1920b4050021c068018), (250,0x1fc0fb05f82d815c09e), (295,0x8882a00700300148098048008), (304,0x7c83c41d00e1064826412208804381c00c2011), (316,0x5501ec0ea06a033019008403a01700ac04400a), (334,0x1ec0ea06a033019008403a01700ac04400a), (351,0x8883000fe06102080dc052020), (355,0x7f83e41cc0dc05a010407a034), (357,0x3fc1f20e607083701b00b405001f00c0034), (360,0xf907403841680a004400d0062029), (363,0xa683c41c209904402140a00300100044018008), (364,0x3841920b404281f0098034), (366,0x17007803841920b404281c40d00610280130068030), (371,0x5c01c20c905a024010a080038818409203401800a4040011), (372,0x28012806002d81680a804001040680300148098040008)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23100f380b4c151a0db102b2821540e1e0fb102224004600320009066881c4407b6114d05a280e34202a077f034980e3c0df20393026c81bf40dd206f103758228c0e16049302f78421c182608cb04a681674101e080d04108405c0ae2057902bd81bd4151a070700088025401c201470097822140e1e01d1043183c7c0a8204f5027681c140e060159038083e5c03ce008d00aa83cfc115a075f045e400460926114d05a280e34202a077f034980e4c0dfa06e9037881bac11460d4b037383b840022070302a08213c10aa0445022883d2c08ce045f038040046168a101503498056c177a0537038040026229a0b4501c6840540efe069301c781be40726102f026c81bac1a9606e9037381bdc1e3a001f000481bd4000a000d0034802f413620703001f83c14090a016d003f81c2c1eb60929007281c44202e0149006e40026003e038f037c845341e3a06f705a280e34202a077f034980e0c06ee0393081781bac1a9606fd037481bc40dce000902458124c0a460485028f8146c0e02070b038183dfc0e72079d000380044001a00830070826c418960f050868800f40e2210850163832d401ba09d90181808fc0186075703878229c17ea080b0888400f605ee0b9e8004c0e3c0df2114d078e81bdc168a038d080a81dfc0d260393026c800240182003d0385804340bde082103878232c11020bbb02a681c0401c20bbd0381400f6168a038d080a81a4c071e06f901c984534205e06fd037481bc40dd608a306a581b9c05ee090f007080d0c188e016d05a58096c0e010009800f80e3c0df2114d078e81bdc168a038d080a81dfc0d2603930817813640dd60d4b037481b9c0e2200d50004800140112006904d8800fc02d90009838880354003e038f037c845341e3a06f705a280e34202a077f034980e4c205e06eb06a581ba40dce003d04d883c8c000e000903818141c0aa60479023b810941f9a0927006180fd4007e0d7f06238035e08a60700801ec1c4401aa05df000f80e3c0df2114d078e82d14071a101503bf80e0c06ee0393026c800640dd606e9079d80cac210a016d00708041c01ae078f001e83ca40e09010785a2840541e760737038884214229a0f0502ef81be41e3a06f703bf81a4c205e04d9037e81ba40de206eb0451800641a9606e7018181c3c1e520107001e81c1202db0b4501c6840541e76073708a681dfc0d260393037e81ba40de206eb04518352c0dce0d9d0604805d41e990107818184214010600e106258434401ba08d501208420c018608e704ec8153c0eae08c704ff8202c14c5003d82ef82d14202a069303b881dac058e115503808311c02da012f07424007e071e06f908a683c740dee0b4501c6840540efe069301c180ddc0726102f03758352c0dd206e7002881bd4007a0f23079d81cdc003e008300708051c025e0c4b01738243c01ba078f038780bbc021a02f708368041c0e21010d808681c2a020f04d9037e81ba40de206eb04518111c0862078f038781bd401aa02c7017b80914223a01068177c124c0a3e070b017b81c44210a02c68173c1b9c0dee114d081782d14071a101503bf81bac1a9606e901c781be41e3a069301c980ddc0706003d079183cec0e6e001f00418312c025e01470070801440dea04d9037e81bc4114600c3006081c440bbe1085006a841b4182e070300b08041c0a3e051b01638229c196a0303038780b46113208c7048b4041e09b206fd037481bc40dd608a3060b81c0c0dea0711006a842140bbe0f3b08a682d2c11aa0bd7047381c1c047208ad0287807640a620e650207810540e020e8703824035619be070a801ec4534205e0b45080a81be40d2606f7078e801440dea077f026c81bf40dd206f103758228c1a9606e7007e800f40106001f057681da40e6e0739024b832d401ba09b3038080354189e071100ba80b42007b114d081782d14202a0693037c83c7401fa06f7002881bd40efe06eb06a581ba40dce0c4b003f80ba40ec6076503a883c140bee00dd000f8408c136600d5006181c44020e003d011380b461576070a8083c1c440bee0b45080a81dfc0dd606e902498125c090a070b038180c0c0202070f0383822641661003d8388813640dfa06e9037881bac1146044502238106c03f20707001e8041c13a101f982ba810ac19fd00fd83bf8039401c200d1877e801fa00a3077f0034802f4007e001f03b281da400fe004f807280372007f0083007082fea000306ed026c81bf40dd206f103758228c229a0b4506a581b9c05a200510730826c4007e1015024a82d8c116e06f500098013c00020b41006881ec40dee037103f58404c13ea0fc88027c1b9c0dd206eb05a28352c0dda114d037e81bc4114602d10028826c4007e1015024a82d8c0dea006b045b8004c01fa004f073083ef40df203130817807e40dee0f1d005e82c4c1516075903ad83e6c00fd01f9802780b9c03f206e7037481bac168a0d4b0376845340dfa06f1045180b4400a209b1001f84054092a0b63037a801ac116e0013007e839841f7a06f901898396c09b2001901ed8334416be00d101b682bec0e22070701138194c08a2023300838272415ed02e7837381ba40dd60b4506a581bb4229a06fd03788228c05a2005104d8800fc202a049505b181bd400d608b70009803f4009e0e6107de81be406260e5b081780064031a0cd1006881c4402e20d6280c6c1bd40df206f7078e802f4121e0b130072845f41515003f807e81bb4229a06fd037481bc40dd608a30168801441cc2004f0817813640d260179001f812540c6a107d02228313c01a203e103138105c0e020f23037c81c140f3a0739018980184037e01290099804d405d1003f8349803f40dce06e9037582d141a9606ed08a681bf40de208a301688014413620e610027840bc09b2003f018980184031a025500418038405ce00d1079180ba40bea02ed873081bb409b206fd037481bc40dd608a3000c80f8412660afb081683afc0892085d07c2403460dda04d9037e81bac0dd206f101ed8034420f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6fd037581ba40de206f50546808cc01b20cd503b581da40e020ffb04b74007e01c202db037c8006419a20711017b80f6c229a077f026c81bf40de2049302f78304c0b3a057102bc815f40af60abf03838007c0e060db9037a82a34046600d9016981e340f1601eb00f284522003f02db012a81c4405ee04d9037e81ba40de206eb04518453402c2) (ReplayFast.packedGroup 1 0x2360ed6076902f383c7c2092111f07fd8304c0e0a057102bc811140aca0bb106c1827dc1b990089837c81c4405ee114d05a2840540efe))))
def a17 : List (Nat × Nat) := [(0,0x7c83a01c20c905a0280068018), (4,0xf907403841920b605a0284132034), (8,0xf907403841920b405082640e0034), (15,0x4441f20f107403841920c005b82d013c09903880d0040011), (30,0xa003000fe07102080dc052020), (31,0x4441800a802080f80700300148098040008), (39,0x94830008203e01e00e0060020), (40,0x6002a012004101c00dc05e029010004401c008), (68,0xb805001fc0f907803a019e0c906002d015c09904801c4068020), (70,0x5301fa0f907803a01c20d806803241840bc05c02dc1680a204f0270124090045022010a08003e01e00e203d01a00a4040011), (104,0x94044015009001c00c0052026010004401c008), (106,0x7f83a01c20c905a02bc0e0034), (107,0x1b60cf06582d0098034), (126,0x2820a804800e0052026010004401c008), (134,0x7e83e41d00d005a02bc0e0034), (182,0x4401d00e106c03241680a104c821c0e2034), (198,0xc005b02d015c0a804000d0060029013008001c008), (252,0x10007f83e41c80e106b832418e0c205f02bc14409e04e024811407e), (360,0x2000ff07e83e41d40e606e030814409e04e024811407c), (374,0x4001f20e806483041680a00430120068018)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20f008a803a40e0201750174801ec07b600c480bac1e040cfa11090125811a40ee60fe48062c1be40ece076301258036415ae0a8c805cc1c241fe210dd0380401060dce06eb05a28352c0e321023037684534202a06fd037481bc41146048903e48248c0dea006b03d2800040e1206f9018981e0409b200b9022282d2c08a20bc305958282c0bc600ff0211844e41616075303838063400f603db04e68010406dd00b985a2840540dfa06e9037881bac0dda08a3024481f2412460001038481be40626114d03c08136400320d4b037381044083a0417038081c14037e00c504fa83074044e01a3037b83c740172102508928384c20da0169812c83c22018b07090380806fc168a1015037681c1c032a00b90812827e406e208b7080981bda017307090380805a40f3a06f5037c80c4c0dda114d03c0807ec1bc6101101068084405820769039e80f941e3a1067049d80dbc06ae0a8d005c803140aee1149082481e4c0942070e800ec00040e1206ed026c81bf40dd206f103758228c02f2001d02448005414620ebf04b782b0c13ea0e61038081c140e0e07b100df806541b060211009b81be400c2016d8189807ea026f038b04a240056091206930376845340f0200010384813640dfa06e9037881bac11460b4506a581b9c0c6e02270319804dc071603e1031082d241052036b030682da40c12070f0180837a402920e6104d881f2415f60349022880054064600ff04e48058600d606f480a4c1e941e760f05078583aa2026f06ed08a681864044e06370244800040e120179034981e0409b206fd037481bc40dd608a3037c8018406260c5f01f283c74026e07a5079d83c14084e031d01ad82ea40e6e045101b78184c01ee060904de83f82026f0001038481be4062600610376845340c320227031b8122402f20781026c81bf40dd206f103758228c168a0d4b0373839841362013703888056c08a2042300a481c1c0ed601db00ce8221c12a9015b838480c4c00c20411020b81c041b52070480a4c1c240df2031300308089c02f2069303c0803fc0846070700ed8067403fa0267010480834042a0955057b82e1c0ece02cf084a404de0f9206f90376845340c320637011381a4c000207090189805e40f020061062f83c7407ca04d9037e81ba40de206eb04518006419460577031c841240e1e078f07fc835d40e0a01c300e582aac082e0e90800ec00040e120179034981bb4229a0781026c800640dd60b4506a581ba40dce01490113804dc0e22001d037c8018406260b830576844dc1d4a076d03b281da40dea09b1039683dd40dee03db01fc82b5c124e03a3080340076029201370388800040e1201790376845340f0204d9037e81ba40de206eb045180064168a03e102f08328c11f6059d02b6800740e02047f00ad83984082207d105f18213c118e087102b48215c0e1e0fe5022d81c141d2601c105704056e08fe05e101f081364084e0ea502288019400c20b03020782d6c142e005582e58171c0087086905c04007600320149009b81c440dda04d901f0833340dee05e102ce838940e0e00010384805e40d26114d03c081bf40dd206f103758228c168a0d4b037381ce418c60bc103ce8007400ca036d05ad8348c2026004303f6817340b9606f507e3800340f4a0f3b07828109c02120b01002a8428c1c4e015980f9804a2029300010384805e40d2606ed08a681e0409b206fd037481bc40dd608a3000c82d141a9606e7075f825bc0e020739063182f040f3a0ad5037c8019407c2107d057d8121c0f4e0f0500848389c02520ba500df81c3c181e0704809bc00040e1202f500bc81a4c0dda114d03c0813640dfa06e9037881bac11460b4506a581b9c044e0149039c8318c1782079d000e81be400ca03e101b5801540e3207ad03d780d3c204610fb038281cbc034601bf008a8097c026e0f090359825ea00ab06ed026c81bf40dd206f103758228c06da114d011381e04168a0d4b037381e9c13660f0505a6839f402120355085181bdc0e0e005507bb819f41e110149837684534044e0001038480bd402f2069303c0813640dfa06e9037881bac11460b4506a581b9c0e02047f00a481e9c13660f05021383a940e6e045107638019400c200f7038282d340df206f701f0839f420f2070704de826e403b60beb04768208c16d2070e80a4c1c0408fe06ed08a68089c00020709017a805e40d260781026c81bf40dd206f103758228c08220451021181c1c03b6019d00a48056c1ad6006100ac81be202b7070103e8810440e1206fd037481bc40dd608a301018072c08b60873055581c3c11da070480acc0bd402f2069308a681e0404ce0d6b06f482bdc00ca070f011982da402ab081d037a40526000207090380811fc0dfa06e9037881bac0dda08a3026c8104408a204230383806740dce0b4506a581c64204607d108a68089c02f2069303c0819f410de0fe5022d8119c0396020301048041c0df205f1041581582020f006105c182bb4011307650008c1cb400f500018376813640dfa06e9037881bac1146114d000c82d141a9606e7081780004071a038f01c9840540df2069303bf8002419a20711000880bdc0112016d0623839840e02111f062781c3c1746022700ba836840e06068d04ae81bd40bde00dd8437836e2011306ed000080e3c0df200190004833440e220011017b80f6c229a0b4501c6840540efe038301bb80e4c09b206fd037481bc40dd608a3012a8007c0112070300b0808c419aa024d057b81c040f3602270245829e41b8e070f062784124011b0f8107c140226168a1015000f804bc01c20255037c8006419a20711017b845340efe0693037e81ba40de206eb04518121401120cb7073080234017600cb00618089c04a20d5d016c4030e09b206fd037481bc40dd608a30222825bc082e070103828360c039e01bd08a4402360dfa06e9037881bac1146001906688095401c20b45080a8007c01120cb7073081214025e06f9038880bdc07b6114d03bf81364110a00d9038781dc40119) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe1304fd822dc0026046900de809641e1201cf87f281c02037b006b03c082ca400f60f1d05a881d9c06c2108c80bac2d14202a0489037e81ba40de206eb03768228c09b2004103d881144084607070222800040e12034f03828068c0dce0d4b038c8408c01fe017102f184534169607c9049181bd400d606f9018981e04003200b9013380824041a) (ReplayFast.packedGroup 1 0x4e0dd608a306a581b9c0e3207a503e48408c124606f5002081ec4088a0b4b02288178c02e200ff00ba84094224a))))
def a18 : List (Nat × Nat) := [(0,0x3e41d00e106482d0068018), (8,0x12805401a0060029012003c010007), (9,0x2bf03e41d00d8068033c1920c206002d0144099048822810a080038818408203401800a4030010), (10,0x3e41d00cf06482d012207102480d0030011), (14,0x2200f9074033c1920b403880d0030011), (33,0x1f40ee075833c19a0aa), (42,0x3fc1ee0eb067833417e0aa), (68,0x12805401a00600290078034010007), (70,0x3dc1b00d4067031c1840b805a02781380990450220108018), (92,0x16007003401880b404602000ae0550280124068020), (97,0xa603e41d00d0067832416809e04c82140e204801d00d003c011), (98,0x5c02800f907403601800b805b82d015c08003c01c40d005001a00c004a020), (110,0x4001e20e8070833c19a0af), (131,0x25011005402400d006102801240820300148044010007), (155,0x7c836018209904a0244110018), (164,0x17105a02c0140091044021c09c04901a00a4028008), (170,0xc105a02c406802e), (172,0x2980cc04081b00c2050026811004200c), (173,0x1c00c906282d010a0710248104068011), (176,0x1680ae01a00a404e007), (180,0x9483c01000710340134092030), (182,0x16007001c40c205c02c0140082020), (222,0x15502500f006c02d01500a004c822811008604001c40d0050023010405e0290070028010007), (231,0x76033c1940c905a0214098034)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f5005e80034018f0baf0545401ee07b60ad6800ac0384040a00010384800140e06015f037c801840dda114d03be813640dfa06e9037881bac1146001903888077405f20bdd0447807fc0dee070501ed82b1c1872070f0442806ec038601c905468031c017600cb03808208422920aaf03ec81f4c0fca080503e88004e1a560d968002c00040e1206ed026c81bf40dd206f103758228c00320b4506a581b9c0026070b02808121c0e22002f037c80be4000a010d052d81794002a06f50546820b4119609b1080a815040a8a0aa70030844dc118e00e102cd80f94121d00058376845340df2077d038881c2c090e0709037e81ba40de206eb045182d141a9606e70387800140f4e09b3021382a9c08a205e3007b801ac00c2073700488221400f600e9807082e0a01230711037e81ba40de206eb045182a3401820cb7037b401ee229a0619018e81c2402e606f900308178c084e02f903be81bf40dd206f103758228c110a0e09007281c1400f60ec7008783bc40e01006b837c81c440e1606eb05a28352c0dfa06e9037881b9c202a10b5085b8384c0e020a8d081281e7c0e7601c300b182a1c1109002f82f880a42000b0711038481c3c05d606e7037582d141a960719081181c2c090e06fd037481bc40dda08a308a681be40efa078f000284054216a10d70709820b40f920701037a82a34204a037f00e1801ac1616088506b682b8c01ce02b900b18022c003b0e9d025040016229a06f903be81b9c0dd60b4506a581c642046071103858121c0e120693003080074105a002f037a82a3400d6000504428039c01c2008b00488405c0eba055d033280082005f0709017581c2c0dfa06e9037881bac11460aa5072581dcc15560701038283b4c0e72016b06dd83afc155208c903838084414c1001d838481be400c2069308a681df40e2202eb037381bac168a0d4b038c8408c0e1606fd037481bc41146001d055281dcc10de0aab038081c1402d60d6f076482b541d7d001d834981be40efa0711037a82a3400d6000506af82212002b0711038584534168a06fd037883f64021a0a5b02f281be40dea0a8d03b7820b4119602f9003584054202e054102a280184000a0a6f046380f940b350013800081c240dda04d9037e81ba40de206eb04518453400320b4506a581b9c0f0200130349805e4003a0255010280384022e02b5000a80494044e002f0730826c403b606f9003080c4c02b601e700f984124041e0487061c837c408a20705007f8068c01d201148107c1c240df20313011381e040c2e0f09078e81c040af6047f03e88424c0e0e00b903824080e0d9a0de880f9c1c240df20313003084534044e017903c081c3c0f36078f06f4830dc17fa0c93012981c141e3a034f075c82b5c0592071080edc00bc1cc206ed08a680494044e0013000e809540f020001038481bf40dd206f103758228c003201db0387807ae0602079b01f0805e409b20de901298121c0be2082b080b816740b360561043a8406c10d60aab02b54076e0dda03e1001783984229a012501138004c003a012f008b800040e1201790349813640dfa06e9037881bac1146001900f2817a40e0a059b00d1803a4022a0429007681c04025b079d05ca403b608fe10908074c13640dfa06e9037881bac114600f7007481c0408fe07d1082e400be0dda114d00928089c002a0013000e8045c01060205000081c2402f2069303c0813640dfa06e9037881bac1146001903d283cec1e0a0737009681c1401da01a304e380454005e01eb01f082f3c06d60a5303f180d6c0f8607bd01c880e040e0e06f7007c82fac0cfa0823033783fe40776070f040a82044100207f702f48412403b60eab050b83bbc11320bb280edc1c2402f2114d044783c9c03b60e450388407ae025a0705079d81bb4229a0f05000981a4c003a07a5039b8049401da09c700178109c044e00150041808140002070900bc81e0409b206fd037481bc40dd608a3037c8018406260ff10380811fc08a201e701b783ee406b6007b078e819f4201901e781f280f8c1801012d800983cec0e6e0427037684534024a0227000a80074025e0083000081c2402f20781026c81bf40dd206f103758228c00320ec7038081e742146012900e181c3c03ca06f9003080c4c1e4e067d061c80f941a690125800a8004c003a012f0041809540002070900bc81a4c0dda04d9037e81ba40de206eb04518453400320b4506a581b9c1d7e096f038081ce40f3a0ad50094804b4039601b900df8070c038a070503878198c082e041502b381e9c13660f0502138271c13d6035306a0812bc024a06f900f2c0f84181d0125809281bb4229a0f05038081e740e720179034981e040dfa06e9037881bac114606fb03778018406260f27066a8434c0432021f03cb8276c1fbe079502318115c08aa084f00c080d741fae0a5307c880ec407ca007e80c0c1e540e0e01810814400560026001d0097800040e1206ed026c81bf40dd206f103758228c002a0a31075f825bc15860e61038081c1402e301bf06c14004e0dfa06e9037881bac0dda08a305a284054091200130099c0e2c105210008009c2d14202a04890376845340f0200010384813640dfa06e9037881bac11460d4b037381be40626001303d3826cc1e0a0a31021380c740bc6022700b881144116e00f70812807940266007b041280cb407c60a33040983c741f69007b8782834d400f60f1d065682ea203cb06ed05a2840540dfa06e9037881bac11460489018e822dc06fe110900f2404ce02660209012c81c2402e206ed08a68089c0bc606fd037481bac0de207a7078281b9c168a0d4b04d981e040df6070103ce83c241fe2073b061d8094c0d6e07050094804b406a6074706a081e5c037206b1009283f7a03cb06f905a2840540dda114d03c0813640dfa06e9037881bac1146040d07028069c105a0c5f01f2829441e39017583ce83c2404a606bd0020c405c08ed0013800081c240df2031305a284054091206ed08a681e0409b206fd037481bc40025) (ReplayFast.packedGroup 2 0xaae8073c00040e1206f90385800140e0606e900308057c0dd60b4506a581bb4229a077d037381a4c01ee0b1d024c820b414b6070f018281364003205dd003d82aec11960947037b81bd41e2a1017005e80034168e00e707cb403de00020709037c801840dda114d03be81c2c000a0703026c80064012a00e1000a801ec0dee0f1d05fe81c3c1956))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf8a808bc1f34105a0005000081bb409b206fd037481bc40dd608a3084b842fc082207a7089e80d6c218d011583e682b14212e0ece8087c0704038607050380803fe0f9a) (ReplayFast.packedGroup 0 0x56e20fa07a701b98049606fe))))
def a19 : List (Nat × Nat) := [(2,0x3e41d00cf06482d0068018), (9,0xda06102dc1600af0550288138092047022810802e), (10,0x4441fc0f907883a01920c005a00d0030011), (14,0x2f816007e038010007f03e81bc0c205c0280134078020), (23,0x3e41e20e806803241840c105102640f0070), (32,0x7883781a00cf06302380de04e), (53,0xfe074036019e0c906002d011007d038018409204401a00c0020005), (61,0x7f83e41e20e806c02dc132078), (72,0xfe0678324168099043810407e034), (99,0x140097030015c04101f00e006e03001780a404000e), (115,0x1fe0f907403241800b403800d0030011), (116,0x14104801840920410180044018008), (118,0x74036019e0cd0648318110085), (123,0x2220f907403241800b403800d0030011), (127,0x78835419a0c904881f40c205d), (135,0x78832416809103e81840ba034), (138,0x7883a01b00d506703341920c204c8244110011), (139,0x4401f80f907883bc1d00cd06482e016e0b4057824409804901a00c0030011), (146,0x1b00d406382e01680a104f026412208a044021c108018), (150,0xa603300e206102a8134092011), (153,0x1a00cf06103041440990490244110010), (173,0x1d00d806a03401920c706102e01680a204c824812208a0440210090018), (184,0x14c064831410a071030815409a011), (186,0x5c01a00cf064831811c08003881a00be0500270134092030), (192,0x1b40d606982d00e6034), (242,0x7e83e41d00d806a8304132078), (243,0x1f20c005c826412008003401400820300148080022008), (245,0x2e00fc07c83a019e0c906082d013208804281f40f00710340184060011), (257,0x5c01fa0c904001f40e20680308124060011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f704a0403e60e12070300ee81be40626015d037e81ba40de206eb03768228c229a0b4506a581b9c0d7201a300fe808340426003d073681bdc01f600f901ed826c40e0e01a7052940466229a007b02a581bdc0dea006900c6403de001a06ed08a6819f4044e05e3000081c24011606f90189800140e06015d03c081364003206eb05a28352c0dd206e7031b82c7418020015003d83c72011700010384800140e06000d00ae81bb409b2001905a281bf40de203e102f8820ac0b3a059b043a8022c0e1e01e50436815940e0a011903808123401ee056106d88178c0d2e01a3050481bd416d2071101c580e4405ea0e59080a40466003206ed026c8022c0e1e01e50382820ac229a000d03c0800040e1206eb05a28352c0dd206e703ce806fc02320697035982da40716039105db84052023300010384800640dda04d9004581c3c03ca070500df800340f3a05f101f081674000a070300ae845340f0206fd037481bc40dd608a305a2803dc0232014701c5840540d26073905e08325c025e00f1045483cec02ae085d07c280bd41a42071080abc2d14202a0693037684534001a0781000081c241782020500df81e74000a070300ae800640dd60d4b037481b9c1c6201950383807fc1a42114280a3c1c140dda04d9000c80f840b36059d037e81ba40de206eb045180db405da07a503e2832ca0233039105ba841f4093210148045c1bb409b2001902f880f840b36059d000081c24000a07030006805740dfa06e9037881bac11460301080d8022c0722036d008c81c0403860147017681e940f8a0f41065981c12028f079b01f0845340f020227036681a5c12ea0771015880b0c04a60fb1009fc08dc01be0710808cc1bb401160391000681e6c000207090180800640be204d901f08167410560005038180574229a078103758123410de00f7081a81584044e06c905908405c04a6068f02e580b8c0d35008b8006800040e120301000281c0c02ba06ed08a681e040dd60b4506a581b9c0116071100ee8046403fe0fed008781c04202a00f703498089c0cfa068d07d840466000a070300068022c0e22023103cd800040e120301037680f8402ba114d03c081364168a026701028084404a60fb1007b81c0402320499080a81a4c188d0119838081bf40dd206f1037581bb41146114d05a282d2c20fa0ad501c582a4c0e721014807bc00640be206ed026c80f840b3a0005037e81ba40de206eb04518123406360a79060f841f40f4e0f8101c08039e034e0bce8045c1bb409b2001902f880f840b36101b000681e6c0002070901808167410ea082b000281c0c02ba114d03c081bf40dd206f103758228c1c4a08fb038382afc03b2008b0380812340ac210170504821540ad2044505a581c141c6a02528045c1e6c0e120301041580f84168a0fed00e180814041602c1003280ac4107206a3076b83924071606f504418405200cb082b01f0845340f020b4503b881d6c0f1e0e4904ba8344c0dea038b05a984052001b00050381800040e1206ed026c81bf40dd206f103758228c229a001905a28352c0dce070b007380f84005e05f10415816740b36049b02468126410ea0701080a81ce40d26077f003282c74040a0147007b8022c0e1e079f00e183b2415aa0449042e82afc16e61017008581c441c9a0e25037a81c1c001a08de8085c0774012b02eb00ff4022e168a070b037e800640dda06f10073800bc09321015000281c0c0dd2049b03758352c229a077f037381a4c09b20001038480f840be2059d02cd821d4091a0701039c80194163a00950102820ac03ca08390436815940e0a0b730567822ec147e1017038881bd40e0e000d072b8022c0af60a94807bc2d140e1606fd000c81bb40de200e7001781264202a0005038181ba4093606eb06a5845340efe06e70349813640002070901f0817c40b3a059b043a812340e020739003282c74040a082b007b81c3c03ca0565038282b3c037e01a3044f81c4200cb06ed08a682d14202a077f0385820ac0dfa06e9037881bac11460065059082bbc06da081901e882dcc023205cb079b403de0e1606fd000c81bb40de200e70017812340e02079f08a682d140932101503bf81a4c0be204d901f0816740b360875024d820ac000a0703000081c240dd60d4b037481b9c1a060b1d076481c14040a010b02b482bac159e11428073c1c2c000a0703000081c240dda0b450073840540932082d052d81c3c02be037f05718055c01ce06ed05a2840540e16049904168296c0e1e015f01bf82b8c0002070908128043c0df2030508a681df4000a0703037e81ba40de206eb04518352c0dce00f703e6821bc1c160a4702ae8387c0e22101700ee807fc041a02130442804fc151a00fb063d826c202bf0001038481be4060a0b45080a820b4093206ed08a681df409b206fd037481bc40dd608a305b1839ec206a07a701ed8287c1e2a0135021f403de0e160b450073840540932082d052d81c3c0e02079f000081c24021e06ed08a681be40efa0005038181364003206eb008a80f9401ee103501bf82b6a022b0709037c81c3c060a078f05fe8299417a202b900ee81c1c0562071102ba8406c0bba05a2807bc1c2c168a00e7080a81264105a0a5b038781c040f3e000103848043c0df2030503c781bb4229a077d000281c0c09b206fd037481bc40dd608a3000c80f941e3a1035056b80dcc06fe071100ee807fc041a0211016082214094202b1005d8032c0552101b08a48167c1b2a074502bd815e40ae20a89038382afc15aa00eb02ae811441e760aca8073c1bb4229a06f903be81c2c000a0703000081c2409b206fd037481bc40dd608a305a28352c0dce069300308057c01ee0b1d024c820b414b6070f03c780c1401ce071100ee8043c03fe0a6501068084407ca0f1d044282a34022a0701039c82a4c00420ad5000381114022f00eb0811404560e16049904168296c000a06ed026c81bf40dd206f103758228c10de055d008a8056c0c62011680adc126409b208a3018d8056c088d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x114d033e8089c0bc60313000281c0c02ba0781026c8006410da05e5007c815840f3a101701298099c18b60ff101f28046618720704807cc179410da06ed05a2800040e12008b037c8019c01ee101501bf820b4001a114d033e8178c062607810002813640dfa06e9037881bac114600190380812340f9a056107058180c02320711007c81c1401f7) (ReplayFast.packedGroup 0 0xf9800081c24011606f90033803dc202a04990416800340dda))))
def a20 : List (Nat × Nat) := [(6,0x3e41d00c905a01c0068018), (50,0x9703fc1f20f106082d013207d038813c07a034), (69,0x7c83c41d00c906082d0068018), (74,0x16007001fc0fa06102f01700a0020), (115,0x3601a80c105a0270132096044021c068018), (123,0x1f20f1074032416804901a0080030011), (124,0x15f81fa0f907883a01920b40508124068018), (125,0x3f41e20d5066832411804c), (133,0x16007001fc0fa06102e014009e020), (138,0xfc07c83c41d00e006c030016807803601700a004f01c00d0060020), (139,0xaa804d0248114014006), (140,0x1fa0f907883a01b00b805a01e00a8034), (159,0x3e41820b805a02800fc071037813c080034), (163,0x10007c83a01a80cc06483041680a00268120068018), (173,0x7c83c41d00d406683241840b805a02881320920488228090018), (175,0x3e41e20e806483001680a003e80d0030010)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe7038882df418de022703cd8307c0e1e01bf037b80f6c2092057b02bc83e14169a07c501b781f74034d01bf83888453401820bdd037c403060e2203e1041c817a40b3a027d05bc8283c018208c3037a4039e0e0a0079038080b0404120267000a800040e12000503818003402ba06ed08a681e0409b206fd037481bc40dd608a3000c804ac0dee00bf01f0838940bc20ca3047d804ec0ee6076703cd81c3c10720565073f8138c09f200e7060f8178c044e0beb0411819bc150900e7837681bf41f0a07c50073404ee002a00010384800140e06000d00ae81bb4229a0781026c81bf40dd206f103758228c04960c2101268089c047200f1060f402fe0dee020d013381e040df20de1065a8089c0ed60c210126808e4017d012b81ed833340aee0ca3037c841240e1e079b03c7807040309007981608099c002a00010384800140e06000d00ae81bb4229a0781026c81bf40dd206f103758228c0032079d063c806fc18de0c2101268089c0e220239003c8307c01e206f900ed802fa01e306f5000281bb409b20019037e80f841c4a05e101f8823ec11ce0f84805fc1bdc183e06f50106808140dd60b4506a581ba40dce06f9065a83c740ed2090f01fe8239c1cc209b102088416a00f3000d013380054000a0703000081c2402ba079d061081bd40dda114d03c0831bc0e220c79011380934037e02c1010880834040a04d9037e81ba40de206eb045180064168a0d4b03738019c15aa00f106bb826cc1e76081f03e4801e40df201db037b83c74196a090f087781da40f1a00bf06fc804ac2292013b01b980c84068e002183498008203b703db02bb8328c2092070f0094c1e3c030900eb837c81bdc1e3a01728045c1be40e220cb5006c81bdc18ea008382bb82c9a00f3007903764019e002a0001038481bb4229a000d03c0800140e06026703ce831bc0e220c7901138084402ba04d9000c82d1402520e23039d81ce41e7610150033801e60bc2038b01764019e058202110106845340df20a4b01f283c7419460577082480186030a070e800ac00040e12000503818003402ba06ed08a681e040dfa06e9037881bac1146008b037c80c4c01d6006100338020c04520373003c81c040f3a0ad5000a81c4403ba01db0382806fc111e020d0108804a421860e23039e80364017700bb0065c032c229101db8376813640002000500068022c01d60709037c8018400ce0083024c80054032a03db038181c4403ba06fd037481bc40dd608a30114801e40e020ad5018980064168a0d4b0373830e4082e070f04d9807260e760a9680cac1c240e06071100ee81be40626015d08a681bf40dd606e9037881bdc007a020d016f8223c1e32015b85bb81c12002b007903808005401d606fd037481bc40dd606ed04518020c04520ad5026c81264088e006101bf80dcc105a000103848022c0df20067000680c4c229a0781000281c0c00320b4506a581b9c00f60f1d00ad81c1416ee0417038381e9c136601d903e081cec152e034507af81c3a02b705dd038081e740e1206f90189805740dfa06f100df804542022086d00ca815840e0e085b029f804d60aea00bd84638168a00f3008304168126400020709004581be400c20067007580034062600050381805740dfa06e9037881bac0dda08a30437829e416da044303828056c0e0e0195044780f9407b61131017081bdc017a0f1900dd81bd2002b00830006803ac0dfa06e9037881bac0dda08a30114818a40d26000103848022c0df20061003380c4c000a070300ae845340f0204d9000c82d141a9606e7039c818f4026a03db056b81c44002a01dd001082a5c000e070f04d8830e41be207a5003c404d600020709000281c0c001a015d039c8022c0df20061003381e7406260083031e837e401d606fd037481bc40dd606ed0451808a40c520693026c81264088e03730416845340f020b4506a581b9c0dee0f1d00b980b7c01c2013505a380084152606f5000381c3c1362086d00dd810b41e3101bb82ee8068e0a96056080b9c1be4196a090f087781e34017e11488041c00040e12008b037c8018400ce000d0189800140e06015d0376845340f0204d9000c81bac168a0d4b037e81ba40de206e7080a81a4c163a00830070800540bba007b037b83c74196a10f104ca82ff4121e10ef03b181da40f1a082102a581c3c07fa00bd005f821b40ac2048d0380837e4229207e503f4822e419b210d1042f842641cc1006180758003400020709004581be4062600050381805740dda114d03c0813640dfa06e9037881bac1146001905a28352c0df606ef007c81a4c00c20583038081e740e720df900b983dfc01c20015003d81bdc1e3a0dd50487843bc0f1a00bf00bcc45240fb207d703e98268c1d6609a104da8267c133209a90870405ce0de206e9037581bf4168a06ed04518136401d600f9000081c24000a0703000680574229a008b037c801840b060701039c81a4c06260781024c820b40452107d0223818a407b6062d00b981e941e760f0503e0810c4085a07c5076d81c1c06e2081703e580764034e060b054b812ac082a09bf0387837dc1e310173837b81a4c0dda114d037582d141a9606e903738398413620f2303e481ec4000e0c6501a480dc413a2016b81b18404a01f31015024c8349201ef0b61054d403ae011606f9037684534001a07810002800040e1204d9037e81ba40de206eb045182d141a9606e702f18089c0cfa00f9007b80184202a0499041682d8c16c2112b04ac822dc156e07a704d981c040e7e07cb018c8180c07ca07bd0075845a406e2016381a98301a01ef00f9000681bb4229a067d01138178c00020709004581be4062600050381805740f0204d9037e81ba40de206eb045182d1401ee1015024c820b416c60acd055b81bd40e0203e5011b81e7418b60252807cc022c0df200010384800140e06000d00ae81bb4229a0781026c80064168a0067007b8405401f2070f03cd8043c022a03e5078e82b5c0e22015787d8804be04ce010a807cc2d1401f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x12b01af8328c209202c3015c8258c097a070f0217821dc0f36095d03c782ff41926101b02b5809340432021f065a801d400ee03fb0424808bc0472013d01e98173c13a6083104228350c204e05b303d18277201cf0705000a800040e12000503818003402ba06ed08a681e0409b206fd037481bc40dd608a3000c8223c04ce020d0170801e40e02) (ReplayFast.packedGroup 1 0x3bc2d141a9600010384800140e0600e700ec81c1c0dda01e100ee81c440aea0a3d04d8800641a4206f900ef81c14002a000d00ae845340f0204d9037d81bbc07b6))))
def a21 : List (Nat × Nat) := [(10,0x3e41e20e806482d0068018), (16,0x11005a0140068030010004401c00c), (48,0x2f80fc07c83d41680800360170078034), (51,0x16107c83a01980c905a02000b804d02200d0040018), (59,0xf907403501920b705a024811408001a008003000a), (60,0x5841f20e806482d010005502680d0040018), (65,0x8003fc1f20ee06d82f816e07e), (69,0x14008003e41dc0db06002d010007e01e00d0060020), (93,0x5a02780fe05a02080fc06801c), (94,0x4001fa0f907b03a81d00e606c0308144078), (95,0x2c20ff07803a01b00cd064830016c0b404402000e205002780d0052020), (96,0x17e07f03f41f20e806c030416809904001e00e206102f013c06e034), (101,0xb404f01fc0b404101f80e806801c), (115,0x1f20e806a032416808002f00d0040018), (117,0x5001800b605a027810005a01a00c0052020), (120,0x3fc1f20ee074032418e0c105a00d005c018), (123,0x1d00d806803241840b005102801240910450220090010), (124,0x57e07883a01b00c906102881400920450220090010), (148,0x17c07e03e41ea08003e81b00b8041), (149,0x2f80ff07c83a01b00b705a026410007803881840aa034), (151,0x17107001fc0fa06102e014009e020), (154,0x8003fc1fa0f907503a01cc0d806b8308144078), (157,0xb803fc1f20e806683241820b404001b0068018), (171,0x3800fe07d03881840b80500278124052020), (173,0x1d00d806b83401920c205a02881320920450150090034), (177,0xd5054026412a08403401100700300148030010005), (181,0x16c09904b823c06e017), (185,0x5001800b404f02000b403801b80d0060020), (188,0x1840b4051016808403a01a008803c01c), (202,0x3f81d00e006c034019c0c906002d81680990388120068020), (209,0x8003fc1e20ec07403401600af), (221,0x7f83e41e20ec07403401600af), (223,0x2fc14007f03f41f20e806c02d013208003c01c40c205e02780dc068020), (228,0x38019808003e81840bc04f0268110040005), (237,0x2f80ff07c83a01b00b705a02641000780360170082034)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1cb00e18158c0ad2070102068123c0f9a0451022d821a41556084f003ac10c40f4d00078072804ec0b020069038781be40f1e000d03cd801dc002a00010384800140e06015d0376845340f0204d9037e81ba40de206eb045182d141a9606e700da81c0417260c1f080a802fc0d2602550070825741842024d065a82ff401b206f5011c81bdc07ca007501fd8239c1cc209b101a780414000e036f01b082742036b070f037c81e3c0f36070900ae81bb4229a0781026c81bf40dd206f103758228c003201c307f683ff403f601d700ec807840e0e0b99051e83984069e0c1d037b83c8c196a01c1012e80ae4036a0eb904ae8250c0562027100efc087c033b07a10135404ee00d2070f037c81e3c001a079b003b8005400020709000281c0c02ba06ed08a681e0409b206fd037481bc40dd608a3000c8286c0dee0f1d065a8097401c202b904ae8089c017e0ac503808070c17a20943044881c1a017f06eb05a28352c0dd206e7005f8405201cb000d003481c3c0f360077000081c24000a070300ae81bb4229a0781026c81bf40dd206f103758228c00320b4506a581b9c07c20e2503838076415d60fed00ce81c041726013b080a80954017f0693058e401a600ee0015000081c24000a07030006805740dda114d03c0813640dfa06e9037881bac1146001905a28352c0dce01e505ab8159c0bb606f902ba815cc0ada0577065181c1c176206f7078e80f8c03b20069003c80974041a00e500ff841b40396091702e081e6c1fda0dff04018202c10220817012681c040dea0a57011c82e4c183e0def03d3801fe0f8203c6803cc32d417fa077104f6401a600f200010384800140e06007703768136400320b5702ba81c1c03b20567065180f8c03ca06f908a6815dc1e3a06f702b681bf40de2057305d88176c002a000d00ae81e040dd206eb045182d141a9606e702d48170c0b8e0a2302d581054144e0811040981d4c0ff207a704d9802fc03fe0209003f841b400d20449047381bd2017f06fd037882ec40bb6056703748072c1c421111025881c04127a08d90367840a200ff06f9078e81bdc02ba0781010480834042200bf003f832d40e02071d0073c38841c450079800081c24000a0703003b81bb409b2001905ab815d40e0e01d902bb80794002a000d00ae81bf40dd206f103758228c229a088f003c802fc0e010077800a80034000a0703000081c240dda04d908a6800640dfa06eb037481bc40e0a00e700eb8076403ba01e1038381c441a420575051e8398400ee06f70791807040bb6104902d18159403be05b70511816d408560963053e80da406b2089900f9c1f3c1fa101df837c81c44175a05d5037a84064222901c1837c83c740dee071100ae81e041d6206fb037e81bbc0e1e079b03c78070417fa025d015c83e9c12ba024d015980ac40e2a0219010f808bc0472026904f18278404fe01df02d7816c4055a0bbe80efc173c055e101903c482b9a027b05ad0422840aa00ef06e7037481bac00ed) (ReplayFast.packedGroup 3 0x34f056384124073609b302bd81f64138e01810034c277c1fb90067838481c4403ba015d0376845340f0206fd037581ba40de2079d063783ff404aa025d01718070c037201c5005f81c3c03ca01bf037c81bdc07b60ac7082480dcc0afa00bb05bc4001e00ee0015000081c24000a07030006805740dda114d03c0813640dfa06e9037881bac11460019003481c3c0f360007013380814041a02c104ae83084049a00bf0113808e4158a070100e18019c15aa0449007881be417fa01db078e4001e001a0069038781e6c00ee0015000081c24000a070300ae81bb4229a0781026c81bf40dd206f103758228c003200e5037c81e3c000e022701258095404ba02c3005f832d417fa06f701f28076c1946))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6e705c984054017e0693012a8081405b600e1063782df41126088f00ff81d9c0eda079903cd808640396070f00f28159c037e06f904ca812b4096206f701f280d4c069a) (ReplayFast.packedGroup 0 0xbb80ae845340f020b4506a581bec0dde))))
def a22 : List (Nat × Nat) := [(3,0xff07c83a01920b404000d0040018), (51,0xfe07c83c01d00e006c035416808804001e00e204f02680d0040018), (52,0x3100e406a03301900a804c0240114084022), (58,0x73832418e0c20510248114084), (59,0xf907403501920b404000d0040018), (60,0x28010007e83e81d80d506002000c204101c00dc060020), (63,0x77031c1600af055029810e02e), (93,0xfe07c83c01d00e006c035419a0c906203081680a204c824811408804001fc0f0071030817809e04c02400d0040018), (95,0x8802d012005002780d0060020), (115,0xa604001fa0f40760330178061027813408803d), (158,0x1fe0fb06a034c0f6052), (206,0xba03d00f607803a81900a8034), (239,0x2e80f403d81e00ea0710348150068029), (249,0x1b80bc0500274128085)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s23 := by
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
  exact h23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2244 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2244 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2244 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2244 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2244 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val) < 2244 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val) < 2244 ∧ newAt (outRef (384+i.val)) = (384+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val) < 2244 ∧ newAt (outRef (448+i.val)) = (448+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 11, outRef (512+i.val) < 2244 ∧ newAt (outRef (512+i.val)) = (512+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 523) : outRef (i) < 2244 ∧ newAt (outRef (i)) = (i) := by
  by_cases hp0_4 : i < 256
  · by_cases hp0_2 : i < 128
    · by_cases hp0_1 : i < 64
      · have h := routePg0 ⟨i-0,by omega⟩
        rw [show 0+(i-0)=i by omega] at h
        exact h
      · have h := routePg1 ⟨i-64,by omega⟩
        rw [show 64+(i-64)=i by omega] at h
        exact h
    · by_cases hp2_3 : i < 192
      · have h := routePg2 ⟨i-128,by omega⟩
        rw [show 128+(i-128)=i by omega] at h
        exact h
      · have h := routePg3 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
  · by_cases hp4_6 : i < 384
    · by_cases hp4_5 : i < 320
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
    · by_cases hp6_7 : i < 448
      · have h := routePg6 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
      · by_cases hp7_8 : i < 512
        · have h := routePg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
        · have h := routePg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 523 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 523 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 523 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 523 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 523 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 523 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 523 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 523 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 523 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 523 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 523 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 523 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 523 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 523 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 523 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 523 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 523 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 523 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 523 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 523 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 523 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 523 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 523 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 523 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 523 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 523 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 523 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 523 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 523 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 523 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 523 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 523 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 523 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 523 → wantedMask (newAt (2112+i.val)) = get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 523 → wantedMask (newAt (2176+i.val)) = get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 4, newAt (2240+i.val) < 523 → wantedMask (newAt (2240+i.val)) = get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2244) : newAt (i) < 523 → wantedMask (newAt (i)) = get4 s23 (i) := by
  by_cases hp0_18 : i < 1152
  · by_cases hp0_9 : i < 576
    · by_cases hp0_4 : i < 256
      · by_cases hp0_2 : i < 128
        · by_cases hp0_1 : i < 64
          · have h := newPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := newPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases hp2_3 : i < 192
          · have h := newPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases hp4_6 : i < 384
        · by_cases hp4_5 : i < 320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases hp6_7 : i < 448
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases hp7_8 : i < 512
            · have h := newPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := newPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
    · by_cases hp9_13 : i < 832
      · by_cases hp9_11 : i < 704
        · by_cases hp9_10 : i < 640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases hp11_12 : i < 768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
      · by_cases hp13_15 : i < 960
        · by_cases hp13_14 : i < 896
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
        · by_cases hp15_16 : i < 1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · by_cases hp16_17 : i < 1088
            · have h := newPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := newPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
  · by_cases hp18_27 : i < 1728
    · by_cases hp18_22 : i < 1408
      · by_cases hp18_20 : i < 1280
        · by_cases hp18_19 : i < 1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
        · by_cases hp20_21 : i < 1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
      · by_cases hp22_24 : i < 1536
        · by_cases hp22_23 : i < 1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases hp24_25 : i < 1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · by_cases hp25_26 : i < 1664
            · have h := newPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := newPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
    · by_cases hp27_31 : i < 1984
      · by_cases hp27_29 : i < 1856
        · by_cases hp27_28 : i < 1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases hp29_30 : i < 1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
      · by_cases hp31_33 : i < 2112
        · by_cases hp31_32 : i < 2048
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
        · by_cases hp33_34 : i < 2176
          · have h := newPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases hp34_35 : i < 2240
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := newPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 9830
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-9830 < 523 := by omega
    have rr := routeEq (i-9830) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 9830+(i-9830) by omega]
    change Replay.Sat f (wantedMask (i-9830))
    rw [ne]
    exact good _
