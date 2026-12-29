import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xdd83790e703852d089d32740a322720a3728a42620978a3d096c25a28c0258095ca24275c121047c9dc047411b04649cf2738118272c9ca045c9c90c503160ce83251d58752172464a192464808cc22e195c22b193422a08a422717b00fe03e40f5175c0f0174c5cf17380ef03b80ed else 0x3ae07a22c80b1f1daceb42c78f4a1ec0b311db4f463d14b303a74e9c1e70b1d3a6dce37359cc572cc61228306221860a451974665196c65a2905cd57311cb2162c58d26d059f163859427985dc1768e3438b4e2b730dcb113904e514004ef14cca3e7309cb012184712f1dcaf2e84375) else (if page < 3 then 0xf1c3c80f303dc0f4519746591d946111da0a8429d0a7029b0a50293474014305051a0050013f04f119004ed18f4639cfb73c5ce4735dcc672d08d623708d924fc9414008d673d448923598f4b3b10c8a3278ec13b008643224c953ae8c883ae4fb41f14b461dc87713eb87c12cf476f else 0x19bd1e64fbc6747475d1573d5cca72e117616905b216945a616b05f34fb93ea4f9dd1c7451d0573d1ce77369cc972dd1be143c511149c51c15092ce4771d137411cfd7399cd97321cb612551751258497129049812744c946844cb4b1c4c746712cd4b152c44b09cfc73c9cd8731dcb5)) else (if page < 6 then (if page < 5 then 0x3698dac4f10d984f00da44eed3bd4d74cbc4d4935832eccc94d5d3514d5161e2dc4b6f2e50b6e58a4b924a7cb8e2db4b9072e889b4eb48994ead3b24ec54a54ea53b54ea934e21b534121ad3404cfd3464cf87ec1fac8051f9c7e94a0c80349f1d1673f9cdc732dcb918a863718ac633 else 0x72f0f8b3e80f8d3e60f9458c972572b8f0c3c20f663d88f743d94f6d3d8cf6f3d90f6c3dc14b13db93fe3b6545c3b614543ba545b3b5cee05ca8ee85164ed63b9d4585c59d3074b1d267481d187425d0073ddcea7379ccd72ecde937acdfb37ccded58a9617586d61a593561659e8d9b) else (if page < 7 then 0x1c58824679867b6830678643590c6821a07642c608180c60262cc60467a860162bd8ae67a19e762b513857411465c111345ec913c5bf11365bf9d3b74a5d2374310495521d3c74e9d287489d0b73e55023fe0ff34035520546d4fd74e5d3174b5d277485d197429d0173e1ceb737dcce else (if page < 8 then 0x3bd9ad33be0ef56d51acf66f0d2834a4d346724db46b85ae06c94c4d3138c6131659ac335daca6b25b0f2f99b0c6c2cabe2afcac12b38ac62ee8bb92ee1af22ecdac82edcbb66b05923296992229559216480a58647dadb6b189f827f1acc63309f6632c9fb63289fa6325ac31c3471d else 0x43350d6434d0d1433db996e1503a40ed050699db3569adb386999a686cd1b366ddcffa406db1f408da556c91a506da1b1e6d9db226d98fa63e90fc43f21a3568f0fc76beda343f29a396bdda323f25b6468e1af668edafa68ccfcb6dd5af96d81b5f6dd0f2a686db566d94e9139f0e7f)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x50c5427507142451799fe5185a0070adc274e259d2673d9ce6f4d9d06f413134c6d3624d999b44d8136466c19b34d95bbd6fd5bf348e523a490523e4ae52b84add2b24ac5bbc4ac1bb96ee12b64ad52b46f35bb347c51f747d992a6f391f564a51b563491ba6345bbb46e58d06ed9a7d else 0x6bf5bec6c09beb56b15b256b95ad7131c5a54d15355531a715545c43553554f69b955269c1c115551c137109c5b541550654a1a5b54a9a5d6961c076969c037019c387149c0570dda4353bda426fa1a466901be453a9be66911c33526148f521548a68814bf687dbd868894c06885bd4) else (if page < 12 then 0x5eb57a55e917a05e8d7a15ee97c06e21b8c6e25ca25ce9c475d2db7c6df9b827125c7e726db695cd17316dadb6d5cd9b7170f9c766d156ee5bb16e9707d6826cfdb415a116866ced68a5a2564759156615999b2b5995b276cb9b266cb5c0b7029613584563d6bfdafe6c11bed6fa9be9 else 0x59c5c7f719dc615429c4a70fdc327099c0e6ffdbf0496dbc94605ba76e80fa86d78d5831dcbc66bbdada6afc9c31d1464016f9d3f61698586179ba86181ba971a18616191baa71a58676ebdc6b61a1bb06ec5ca46135848611dc636e99c6672498045ffd7fd6e75c5c6e71c5e717dc58)) else (if page < 15 then (if page < 14 then 0x1594d46157044f113044b110534f4a9d287499126249710fd43f10f943e0ee53900d7b2f78b772dd8b752da4b662d70b4e2d24b242c1cafe2bb8a4b29209ef27ac9e01fd87cf1ed07871e187841e0877e1de47771d8c75f19c466a19805f817c05e072a184f6019ca55ebd73f7279c94 else 0x54c04475cdd615f357555a59562558556051ad465518d40750053fd4de53754dbd2f94bc52ec45b516a45a508341ed0744170f183c2ce633968d153448d0f3418cff33f8cfd33d0cf233accdc3368c383094bed2a60a8760b89985ab899556d899426306d21b2982815a96a2159d576) else (if page < 16 then 0x633d8b462c98a462818774fd8be047ad5f75c6d2d24b3d2d14fcd2d04fc94f94cf0bd438e0e072c50b13321cd612c089431d5c754216874622347495400fe422808753f7887221613e1255094924f03fc13384b614bc53c14b821613044b303580d4098c23608b421104880fa03cc2ac else (if page < 17 then 0x6fe9c2d70b1c517079be26f840007005bde7041c0f6f7dc006c45b136d61b126d1daf46bcdb1c6c6daf06cc9b316bc5b1a6a11a3069b19c26849a1169599a567c19ef6685b9369c9a6a69299346d21a8565a59b566b99d3672d9a064159ad66919a262958a36285925644590f6419902 else 0x3d657801278c6d16e451f65199482b4c97a433845b15f550e142924334d50d748a0a8c64bcad04500acd147461755e194750a0126524448050bc7141cd4de13764c4f2e78b276d69c306c5db166ff1c866ba5aec6f6dbda6f65ad46b5dbc86b59bc771d1c6f722dc7a71d5c7271b9c2e))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x2ba49ab2698f271eb09a02b583ac60c532e3df8ff24444f6713e0f962821bef53d12560ecce945ae15c14d31936650c4da195562531599e25e9c5862c9555e37b0c276024f7d5ea1a311c70d8b0e68dee0e64a03491179455e8b9a1cf8ca5530848511890cc5d9c5bf6fb82c1202565c else 0x25ac9b92ef02b613544d6116418a01142ca0b082c30b001a0068819c065c198065819e066819d068c19f065419b0198060017405b017005a0188061019c05901a005f155d5ef57fd5f6355898422288561cecfd657355ce6139d7575c5d6f75b1d657580edb31783400b182c53f94889) else (if page < 21 then 0x1ed8609583048150a8f3b3440edc565079e2a847a9082477b16cc74a436857a32c824a3fa95a943786e01b7c27866e07be5c1c12308846f9645d8e115b5432134cd3a01c50d04e9c6f727490ca1b2590a2b0cacb61ec7b83b188d2276959a55ec3b41908a21294c6775cb097b25d896e else 0xe503b14cb18fb567d6f83e0847c58b48630a0ce1564e826f042824542f50e142ec9ae3004882091c4ff5ead8f02bc49bf26a91cd1d9d0c20990c7a48053011d9470261e4e7e0330caf318d8c009403b9042d8a73aa8cb762a15b83040dde144c75c3154c546240cc20efc7bd51047b5)) else (if page < 24 then (if page < 23 then 0x5e589c046e0ac532acc445224d522e7c39e254ca131c896f90d958ab61e063d4318a010d1c01c13b05cc5d908cf5dc99512e702e72cb46f042341015a8109d316918c2aad1b21ea8e19620805206490c818290c508710ba569cf9f1eac952183cd1642d05b0473cb10470cac72b2123f else 0x10b82a258e475a50750c05ec508401181b45b815a056856ef3a0d4211490ea056f8516148873d5648c6a436459e0140f95078838f0e4409c011c1c324504835e39793548899e0ed43b650884a3559962f60cc4e85b2824d388c09d01e91865594c1303dd9b660d0c510aa805334a8e99) else (if page < 25 then 0x20d81506ab1aaa415c98060890564589aa8472027202ec2f10e083930f04ccc13b446c11b483b07b88af432d0c969e83ab254560945d178a08dc6cf3d682811d0575b1ce50c156e476143110a70f5879d40600580ca0ea5729c0ff020167405dcb9507509d40e0038d345183004a1d74 else (if page < 26 then 0x34c829633942820b4cc7e4f886ac0a202804ed0af90a60c4356218dd20c459529880435bc4012310589e4bdc390627423c1448d2f1b8ce1d37c0a06288c7152bdc08e4c7cc92365047a6468af8417c4700ea46a701ed7d10bd42f304c8c7942dccec11fc704544059057d18e604d547f else 0x4ff084d0c109b630cc6b7098162357f4dd2213c615095521f3b2d88c2a802ab30f06b446f13b906018a909cd81b52f10d2607d21961d02bd14949b326c8b2202cc48d04b89a82a98a6d57a93c10480110374c49a14a53c260a84161668e063f4c1390ae5342037069d30c812f0530a14)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0x362871a6458dbd051cb382e64e8820e4a500519a031cf073858917433dc8cba0e1093a5604b971bf990054dd94b40e00ae269c08c63e91851e993ac28d8e252aa4f545fa94bd32b01e31b10b4c47106e50a8118820b421b16c5a9f146d6c647b0de725158b9093962848846882a6c330 else 0x9b06d902c5589558d14101b86b50d14515363ce2c36e555958d0b960d1812450d1999231c68c02e8c205571a2b08d08b95acc0e23710c3506e8526092130531141f407b473263143771c0d0e85c0074258843b269e4b04348d82f6af991d647808663703c52cd06340b5c84e3640d44) else (if page < 30 then 0x61f0a28538910f16242ee2608b7c37617b4568d02726b448b375959d16104616538c821b5d0be0eecc7263acb7d3d010460b34cde039849c1e00a543e0cb44304980761e9055416020506bc26a1b793563728332323c1ff314cca61538f7c2218ddd130c20712641936b609af308495b else (if page < 31 then 0x1b206f81a94cb04d6c48e04783cb255d88d117c1050db58d838a0bc527a5747052d52158b929019a0a47411d72f41f437f29d0a755f78ab4375c3e642c10b55ac815f0085909626db215bd18e52b9c72e26c49bc26f49be2878a1728658de16f463b62b12c14f953e4667142c02bc0b0 else 0x2a949e4561508c55f98c104585793964aac0508ad401e438b1bac11433345a3328d8c665006da05b5885466469111d8203232818128702320e380e10cfc09405202205b0433107cc1252fe01c036ec0db0cb4d960390cbf129c79f5888b6708741e456f5aa623a98ec0ee0a160c1d7f8))) else (if page < 34 then (if page < 33 then 0x41481d65e897611d0c72407a4de25e3c378567008b12855950c40cb80dc008a51450eb25a00a90f38ad55e44df43eb00571ccd76315e00f401d032c4d354140b91ab212802a63260f613a980e816a132f5da890d286cb935a395874448f3748c8b4508c026112e14a331d57284c2561f else 0x831de58811a0bf7ed607b7981dec807a0947c19f017c11e78797de498271eff7c25fcf794e0b579460b97eddfce7f460268129fcd7f25d7d7905e4078fe04482560c38305fc783260b782e20a38321d877765e4b831a0c07c8a08a82c9e837ab9f6b8281d977ba42fa0f64c8306384f6) else (if page < 35 then 0x83ea1c87a81eec7c39dc27f51db57fa1e827c1dfd87ce5f087d1dde27d65f6181cdeda796df5d7a2de8a7c2dfd3813dd9d77d5e507939e2777fdf6475fde777829df18249f277a5de867d79d987cb9f317fbe0d6791deaf77c1d947d1a03776d1e07795de317759e8e7ee5f3682f9fee else (if page < 36 then 0x841617a8502176860e10c860217483c616b862e14f852e10e85c61d08406172876620b854e1d185b210a84f215285b616e863617383ce150861a18886321c1853620887de15883da0f58702130876214883a6129845a112837a1ad86961be850a1db858a14785560e08566119875a1bd else 0x885616f85c217785e21a484e217985d613b87c212b84b2198863e18e))))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0x20a40c6f81b17e01c430f308c2200c8540ce1a03d005186030130c20bc2105c8300f2034411591e05040514002424eea0891524fc220c424a198b08010342000c0a70523343b96017c408310171240b43d83b1604342b81e else 0x21e1201c9153ba09c301a609c321299060c28346a8ff258054881132c65ccbc11c011b042494c0b0024bb24131432c2780b1da0903a26d0562bc118b618012c1790a0e003cc08ba06600c22820176058070432b43809d085) else (if page < 3 then 0x2b0144108721140440992d06218c9a8bd06407c1106a212a000e2a006a0b020aa612c2447a2670b41010081009a1e0460a62303e87895d0285d45c0b52de251030871023043787c098190348ac0a60082511a0a03ac718f8 else (if page < 4 then 0x1ee2347b07d28e880808c91d82dc1c03c06c23c8c8ef1fa42c5513e1ca0f42e91e4dc41cf105c178000f78652ae16c388063b83402f86b06e7787f26f1501f84194526c6f0822232c4a644c08b0aa4007e11f24e0a0af83f else 0x41a03a11c399a208460c1a05607c094291da13e2c4470991ea4384803a05448c3a8040d85486b262)))
  (v >>> (11*(i%64))) &&& 2047
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x6044dd4f402420faf56bbcd571525acd6e2828c740caa2bc1c1ec23d0b6245a2aac57a485900236ad1e04c6a1104118dc975c87d74a0271144c2e2e084c4671d37061042521828e2 else 0x8eb49f88c028c44e9e06c760a598caf1ba4f46c763b036c2c1123219859c08a5b024e6796c8add2e46f28e3a6300c518e3443c457c832e9dd3e8b29214ca7e8d0dc92192245d52a2) else (if page < 3 then 0x1d82d68e32393052957b151291d8ec761c032b4763a888ebb436d3082723b1d8ec763b1d87c763b1d8ec7618c98ea9e3a920f01d4d0979435fc9d642ec3836480e4802a688951e12 else 0x38355dec58ea6a3a807fbf616a51c475322378474b6f7414763b1d8ec75d71d40c763a421ec763b1d8ec763b1d8ec04e31d8ec763ada8ec741d1d2f475f0768ec763a18178b11c53)) else (if page < 6 then (if page < 5 then 0xd3b23b1d8e9063b1d8eb3d6b1d8ec763b1d8ec75706f8ec763b1d61c742f1d834763b1d623a23a688ea11e29b8ec74f91d364763a6d3fc28051d771415f1d731d07ecd1f029f2c6 else 0x8ec763b1d8ec763a698e9852d1d354763b1d49c763b1d8ec763b1d8ec763b1d35b2c2a0c60c75311d8e90c48bf6fc763b1d8ec0a3b1d8ec763a648ec763b1d7dc75a11d8ec744420) else (if page < 7 then 0x8ec763ace8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8e9e23b1d8ec623b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8e97e3b1d8ec763b1d8b4749b1d else (if page < 8 then 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d70c763b1d8ec763b1d8ec763b1d8eb963b1d8eb58f6db8ec423b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d else 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d664763afa8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec74e51d8ec763b1d8ea463b1d8ec75431d)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d6a39cb11d8ec763b1d524763b1d8ec023b1d8ec763b1d8ec763b1d8ec763b1d3ac763b1d8ec763b1d8ec763b1d8ec763b1d8ec74c11d else 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8eaa23b1d8ec763aac8ec763b1d8ec75951d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763aae) else (if page < 12 then 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d else 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d)) else (if page < 15 then (if page < 14 then 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d else 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d) else (if page < 16 then 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d else (if page < 17 then 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec723b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d else 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d else 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d) else (if page < 21 then 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d else 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d)) else (if page < 24 then (if page < 23 then 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d else 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763a1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d) else (if page < 25 then 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d else (if page < 26 then 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d else 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec74cd1d else 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d) else (if page < 30 then 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d else (if page < 31 then 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d else 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d))) else (if page < 34 then (if page < 33 then 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d else 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d) else (if page < 35 then 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d else (if page < 36 then 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d else 0x8ec763b1d8ec763b1d8ec763b1d8ec763b1d))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x12805400e006002901300900112805401a006002901300900112805401a007003001480980112805401a007003001480900115206901c80a6a40d2029012e901c80a404b52039014809ea4052027012d4829c052027e406e029013d380dc04e007a7017809c00f4e037017809e9c052027003e7014809c00f4e037014809f7014809c00f780a404e007dc05e029013d48294052025a501a809400b4a02d01280169406a02d012ea02d012801694052025002e5014809400b4a0350148097280d4052025d4052025002d280b4052025ca02d0148096d014809400ba80b40520258c016007002000c80580280088c026007002000c80580280088c02600b0038010006402c0088c02600b003801000640280089902c80840336407202100cf202100c80566404201900bd9010806402fc80840320179701b805c00f5c06e017003cb80dc03e017dc03e017003d701b806402f2e01900b801eb806402e007dc032017003f502a80d402b2a05500a80165406a015002d501a805400b5406a01d00aea01d00a8016540aa01900aca80d4032015aa03500c805654032015002d500c805400ba806402a005,0xd3d0cd90c750c110bad0b7e0b4f0b210af20ac30a940a670a380a0909da09ab097d094e092108f408c708980869083a080b07de07af07810752072406f706c8069a066d064005dc0578051404b004810453042603f703c9039c036d033f031002e302b502860258022b01fd01ce019f01710143011600e700b8008a005b002d0000) else (0x5c81e4072035f203901a8066e4072035014f901c80d4053c80d4052019f204101c80d6080e406a029b903c80e406fe407203700cf901c80dc053c80dc052019b902080e406fe408203901bc101c80dc0537203901b80d7c80e406e035e406e03500cf203701a80a6080e406e0359b84be6e12d9b84a66e1199b02d807c03801b80c804c0169b02d80ec03e01c00dc0640269b02d80ec03e01c00dc0640169b02d80ec03e01c00dc04c016b703b80dc04fdc06e02700bf701f80dc02ff80dc04e017dc06602700bfe037019809e6a12d9a84a66a1199a01d007803801a80c80480149a02d007803801a80c80480149a02d00e803c01c00d40640249a02d00e803c01c00d40640149a02d00e803801a80c80480149a02d00e803c01c00d4048014ea03d01a8097d01a809402ba80cc04a015b505980d4067cc06e035019f603701a80ce5e1299784665c0ae01f00c005e02a013003a5c0ae03700c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003b780bc04e00fde03f017809e5a129968466580ac03600f006002d0150032580ac03600f006002d0120033b01780b40572908cf482a40d20299401a00700300148098048008,0xdf30dc40d960d670d390d0c0cde0cb00c810c530c250bf80bc90b9b0b6d0b3e0b100ae30ab60a880a720a5c0a460a3009cc0968090408a008710843081507e807bb078e07780762074c06e80684062005bc055804f404c60499046c043d040f03e203cc03b6035202ee028a022601f801ca01b4019e013a00d600a9009300640000)) else (if page < 3 then (0x14803401600a004902301100114806401600a004902301100114806401a00a004902301100114806401a00b005002481180114806401a00b00500248110011920690248117240b2049022e481a4092047c9024811c08b920c7024811f1c0ae047003e3813c08e007ce04f023801eb813c08e007ae049023801e7812408e007ae04f024811f1409a045002e5026811400b8a0550268116a813408a005c5024811400b54092045002e281340920459a049022801728134092045aa04d024811682137a084d68212fa084b682129a08466800c002080f80780380180082800c0040010407c0380180082800c0040010407803801800820408203d010c0810407e0218102080fc07bfc07e037017ff02080fc06f0407e03700fc101f80dc05f0407e03b01bde81f407a035fa03d01a80b7e810407a02dbd02080f406bf408203d01ac101e80d403b0407a035016fd01e80ec05bf407a03b01afa03b01a80b6080f4076035c105c81040737207901c8066e40f2039014dc80e4052019f20390148066e40f204101cdc8104072019f204101c80a6080e4052019,0xcb50c510bed0b890b250ac10a920a630a340a0509d609a70978094a091c08ee08c0089208630835080607d807a9077b074c071e06f006c206ac06960680066a0654063e05da0576051204e304b404850457042903fb03cd039f03700342031402e502b70289025b022d01ff01d201a401750146011700e800ba008b005c002e0000) else (0x7702b811c02fdc0ae053023f702f815c0a77c0b205700bd5429b550a4d5426b55094d542335406a01d00b805802a81480895406a01700b005502901100295406a01d00b805802a81480295406a01d00b005502901100295406a01d00b805502901100295406a01d00b805802a8110029540a604500ae9816c0ae053e605b02a814ed815c0aa053a785369e149a785069e135a784be9e12da784a69e119a703380dc05e028013c094046a703380bc050027812808c00ea703380dc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00ede04f023803f7817c09e04bde04f025811e9a149a685069a137a684be9a12da684a69a119a601b00b8050026812808800ca603300d805c0280134094044a603300b8050026812808800ca603300d8050026812808800ca603300d805c028013409400ca603300d805c026812808800ca603300d805c028013408800cda04d02280376817409a045da04d02580376817409a04b9a04b022803768134096045cb02d813c0979604f026812f5813c09a04bb604f026812e92137a484d69212da484a692119,0xcf70cc90c9b0c6d0c3f0c290c130bfd0be70bd10b6d0b090aa50a4109dd0979094b091c08ee08c008aa0894087e08680852083c0826081007ac074806e40680061c05ee05c00592057c05660550053a0524050e04f80494043003cc0368030402a0023c020e01e001b201840156012800f900ca009c006e00580042002c00160000))) else (if page < 6 then (if page < 5 then (0x3bc0de067017f781c40de02fef03881bc09fc40de04f017ff03881bc09fc40de067017f1037819c09fc40de06b027f681f40da04dfa06d02680b7e81b40ca04ded03881b409bc40da04d016fd03881b405bf40e206d026f1036819409bc40da06b026c081e40e2069e90348124053e40d2049014f481c40d2029e206902480a7a40f2071034f903881a4053e40e2069024f10348194053a40ce049014f1034819c0536108cff02f813c03fbe05f02b813ef815c09e01ffe05f02b813f7c0be05b027ff02f816c09fbe05f02d815ef816c0ae04ffe06102f813f0817c0ae04fdd03e817409bf40ba04d00eee81740aa04dba0550268077e81740aa04dc205d02a8137e81740b604dba05b02a8137c8164092019c20590248067c81640aa019b20550248066c815c092019c205902b8126c815c0aa019b205702a8126ae149ab84deae12dab84a6ae119ab03580bc05802b814808c016ab03580ec05e02c015c0a4016ab03580ec05802b814808c016ab03580ec05e02c015c08c016,0xbd60ba70b780b490b1b0aed0abf0a910a630a340a0609d809a9097b094d091f08f108c3089408650837080807da07ab077d074f072106f306c506af06810652062405f605c70599056a053c050e04e004b104830454042603f803ca039c036e0340031202e402b60288025a022c01fe01e801d201bc01a60190012c00c800640000) else (0x2f2119bc02000f207603a01a00b0038bc03e010007903b01d00b0038bc03e00f207603a01a00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b00388103c81dc0d30207903b81d6ee117bb03d80fc07803b81c80cc036bb03d80fc07703901980ac036f703b815c06fdc0ce05701bfb81fc0ee037fe07702b80dff81dc0ce037ee07302b80dff81dc0e6037f207702b80dfc81dc0ce037fe07903b80dff81e40ee057f207703980dee80f403e01e00ea0720320153d40ea05501afa81f40ea055fa07502a80d7e81d40ca055f503c81d406bea07903a8157c81d40aa035f207503280d7d40fa07903afd03c81d406bf40f207502af5039815406bf40ea07301afd03a81cc0abf40f2075039dc42af710aadc429f710a6dc4293710a0dc426f7109adc425f71096dc42537108cdc010007103701b00d00500185c01e007103701b00d00500185c01e008003881b80d80500185c01e008003881b80d00500185c01e008003881b00d00500187882040e20698103881b40d3e207103781a6040e206f034c081c40de06de206f03681a7c41de071037f781bc09e02f,0xcfe0ce80c840c200bbc0b580af40ac50a960a800a1c09b80989095b092c08fe08d008a208740846081807ea07bc078e072a06fb06cc069e06700641061205e405b605870559052b04fd04cf04a10473045d04470431041b040503ef03d903c303ad03970381036b030702a3023f01db01770148011900ea00bb008c005e002f0000)) else (if page < 7 then (0x6c02e014009904a02200317209904a8066e413209704adb826412e017d705b826412f32097043805f5c132097043db826412e087d704f826412f6e09f04c825e7c132097043ea82d412a015d504a821402b6a09504280575416a095042da826412a015d505a826412b32095042805754132095042da826412a085d504e826412b6a09d04c825674132095042c04102071020c081e40e20618082040fa0418082040fa0718103e81c40830104081f40f30207d03c8106040fa079038c081fc0e20418103f81e40e37f0b8dfc29f7f0a6dfc283fc0f605f01fff03d81dc0bf7d0bcdf42e37d0a7df429b7d0a0df426b7c07e02000fa07a03a01b00b97c07e02000fa07a03a01b00797c07e02000fa0740360170079f40ea05d01efe82040fa05dfa07b03a8177e81ec0e605bbc85c6f2157bc8556f214fbc8536f2149bc8506f2137bc84d6f212fbc84b6f2129,0xa5f0a0909da09ab097c094d091e08ef08c0089108620833080407d507a607770748071906ea06bb068c065d062e05ff05cf05a005700540051104e104b2048304540425040f03f903e303cd039f0371035b0345032f0319030302ed0289022501c1019301640136010800f200dc00c600b0009a0084006e00580042002c00160000) else (if page < 8 then (0x17a0b505280d7d417a0b5052fa82e416a035b905a829406bea0bd05a82cef416a0b3052f702f81600af055029811d7c0b005782a814c08e0177702c015e0aa053023805ddc0be05802bc14c08e0177782fc15e08fbf057829c05fde0af055829efc15e0ab053fe83b417a0adbc05802b41540a404600b3b01600ad055029011802cec05e02c015a0aa04600b3b01780b0056829011802ced05e82b411b7a0ad05580b7b415a0ab052de82b41560a5eb05d82bc1575e0ad05580afac15e0ad055dd82bc15a0abb805802a414c0a404400a3a01600a90530290110028e805c02a414c0a404400a3a01700b00548298110028e805c02c01520a404400a3a41720a9014f482c4152029b905882a4053d20b905882a6e41520a5014f482e41520a5e9054829c053720a905380a6e41520a7052f382bc14e087b7057829c04f6e0af053821ea414e087013f382a414e087b7054829c10f5e0a9053809ebc1520a7043db82bc1520a7b905a82a414b6a0a50428096d415a0a5012f282d415a0a5b5056829410b520a50428097941520a5042da82a414a025b5054829410b5a0a90528096b41520a5042da82b41520a5d8050026412c0940440063601700a004c8258110018,0xe090dda0dab0d7c0d4d0d1e0cef0c990c430bed0b970b680b390b0a0adb0aac0a560a0009aa0954092508f608c708980869083a080b07dc0786073006da0684062e05ff05d005a105720543051404e504b604870458042903fa03cb039c036d033e030f02e002b102820253022401f501c6019701680139010a00db00ac00560000) else (0x6082f81780b805802800810006082f81780b80500102000c105f02f01600a00204001820be05c02c01400408003041780b805802800810106082fc17b820bf05e82e70017e0ba05b02b813c03efe05f82e816c0ae04f00fbfc17e0af01fff82fc15e09fff05f82dc15ffe0c105f827ffc1820bf057e082fc15e09fc105f82dc13f820bf05b82bf0417e0bb057e082fc1760b7c005e82e81680ac04e00f3f417a09d01efe82f416a0adfd06082f407bfa0c105e8277f41820bd056e082f415a09dfd06082f416b820bd05a82b7f417a0bb05ae082f41760adc105e82ec16bf00c005c82d81680a801c7c02e416c0b40540260071f20b904c80e7e41720a901cfc82e4152099f906082e4133820b905480e7e41820b9054e082e4152099f905c82d4073f20b905a8267e41720b5054dc82d4152099c105c82d4073f20c105c82d7041720b504ce082e416a0a9f905c82dc133f20b905b82a6e416e0a904ce082e416e039f906082e416f820b905b82a7e41720b705ae082e416e0b5c105f82e416fec0b805b82c814c09601b7b82fc16e097f705f82dc167f20f505c82d7d01780b805a82c8148034f405e02d41640a404a00d3d01780b805a8290128034,0xde70d910d3a0ce30c8c0c350c050bd60b800b2a0afb0acc0a9d0a6e0a3f0a1009e109b20983095408fe08cf08a008710842081307e407b507860757072806f906a3064d061e05ef05c0059105620533050404d504a604770448041903ea03bb038c035d032e02ff02d002a102720243021401e5018f01600131010200ac00560000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x1e80dc06c03541a40c402a7a03701b00d506902500a9e80d806a834818809402a7a03701b00d506202500a9aa0c504a8157d41aa0c504aee835418a055f506a834c12be60db06b834f6c1ae0d5069f7034019e0ca063023809dde0df067823fbc19e0c7047ef833c18e08fef06f833c18fbe0cf065823f7c19e0cb063ee034019a0ca0620230099d80dc068033418808c0266e833411a04ded06e833409bda0dd06682373418a08d026ee833418a04ddd066831411bda0cd06582377419a0cb026e883341960c5eb06d8334197d60cf066832f601a00c90630310110048e8068032418c0c40440123a01b00d00648318110048e806c03401920c40440123a41b20c9024f48344192049d90688324093d20c90628127641920c5024f483641920c5d10648314093d20d10648317641a20c9062f4832418e049d9064831c093a20c90638127a41a20c9063e8832418e0c5c9063821c08fce0c9063811f5c1920c7023eb832418e087e706b832418f9e0c9063811f3c1920c7043e4831410a045e5064831410baa0c90628117541920c5042f283541920c5cd064831408b9a0c906282175419a0c9062c001820be05e02e01600a0,0xd950d3f0ce90c930c3d0c0e0bdf0bb00b810b520b230acd0a9e0a6f0a400a1109e209b3095d090708d808a9087a084b081c07ed07be078f07600731070206ac0656060005aa057b054c051d04ee04bf049004610432040303d403a503760347031802e902ba028b025c022d01fe01cf01a001710142011300e400b5008600570000) else (0x3a41ce0c9054fc83a41ce0c9f1074839c153e20e90738327841bc0dc06c03401400608003841bc0dc06802800c10007083781b00d00500182000e106e03601a00a00304041c20dd06cc041c20df06ef0037c1b40d606702780bdfc0df06d035819c09e02f6f835c13e05fff06f835c13fbe0db06b817ffc1be0db06bf0837c13e05fe106f833c0bfc20df067827f841be0d702ff0837c1ae09fe106f835c19fc20df06d817f841be0db067f0837c1b60d78083f41c20dde006e83681a80cc04e0173f01ba0da06a033013805cfd06e83540bbfa0dd06a8277f41c20dd02efe83841ba09de106e833413bfa0e106e8337841ba0d504ef083741aa0cdfd06e836c19bfa0dd06d8357f41c20dd06df083741b60cde106e836c1abf20d90648267841b20c902cf08364192099f90708364193f20d906a8267641aa0c904cf083641aa0c9d906b82640b3c20d906b8327641ae0d504cf083641ae0d5f606f03601ae0d2063015bd81bc0d806b834812c056f606c035c1a40c604b015bd81bc0d806b831812c056f706b831c12fbe0d7063815f7c1ae0c704bfb837c1ae0c7f706b834c12fbe0d7069815f7c1ae0d304bef835c1a60c7,0xd9a0d6b0d3c0d0d0cde0c880c310bda0b830b530b230acd0a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e4078e0738070906da06ab067c064d061e05ef05c0059105620533050404d504a604770448041903ea03bb038c035d032e02ff02d0027a022401ce01780149011a00eb00bc008d005e002f0000)) else (if page < 12 then (0x10007c83d81e80e806c01e2000f907b03d01d00b803c4001f20f607a0360170078f907b03d01d00d805c01e2000f907b03a01b00b803c4001f20f40740360170078f907482e40f30107c83a40f3f20f507482e6020f907a82e7e41ee0e905cc041fe0f907bff03dc1e40e606b02d80edfe0f7073835fe41ee0b703bfc83dc1ae0b7f907b839c16ffe0f907b82dffc1f20f706bff83e41ee0e7ff07c83dc1e7ea0e506a82d7f41ea0d503afc83d416a075f907a835416bf20f507282d7f41f20f503afe83e41ea0b5fd07c83d41abfa0f907a8396000f107703b01d00d00584001e20ee07603401600708003c41dc0e806802c00e10007883b01d00d005801c3c41da0e9068f7833c15e06fff077839c15ffe0ef07582bfc41de0af037f883bc19e06ff1077833c15ffe0f107781bfc41de0eb037fe03c01da0ea07202b00d9f80ed07503901980ac0367e83b415a06dfd07683340dbfa0ed07282b7c41da0cd036f883b419a0adfd07883b415bda0eb06682b7f41da0eb056fe83b41d60cdf107683ac19bf00f007483981c80c80347c03c01d20e607202a00d1f20e906481a7e41d20c9054f883a41920a9f907883a4153f20f10748327e41d20e5064f883a41ca0c9,0xe150dbe0d670d100cba0c630c0c0bdd0bad0b7e0b4e0b1f0aef0a990a6a0a3b0a0c09dd09ae097f0950092108f208c3089408650836080707d807a9077a072306cc0675061e05ef05c0059105620533050404d504a60477042103cb039c036d033e030f02e002b102820253022401f5019f0149011a00eb00bc008d005e002f0000) else (0x3de06ef483a3c20e0ef837bba05cec8363ae0d6ea8353a60d2e7833b9a0cce5832b92048e3831b8a044e083037e0bedc80e36a0b4d780bb5a02cd580ab520a8d3829b4a0a4d2809332018cb805b2a0148003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d03641ae0d606a83501a60d2066032c1948083f81f80f807803001010107f03f01e00e00600202020e10608206020f10708306020f90608206020f90708306020f90788386020fd0608206020fd0708206020fd0708306020fd0788386020fd07c8206020fd07c8306020fd07c8386020ff07c8206020ff07c8306020ff07e8306020ff07e83e6000ff07d03d81dc0de03f4001fe0fa07b03b817c07e8003fc1f40f606f02f80fdfe0f7077837ffc1f60f705fff83ec1ee0dfff07d83dc1df0007e83e81e80ec06e01f2000fd07d03d01d80bc03e4001fa0fa07a037017807cfd07a83b417bfa0f50768376020fd06e82f6020fd0768377f41f60f506eff83f41f60db,0xc060bf00bda0bc40bae0b980b820b6c0b560b400b2a0b140afe0ae80ad20abc0aa60a900a7a0a640a4e0a380a220a0c09f609e009ca09b4099e09880790073906e206b206820652062205f205c2059205620532050204d204a204720442041203e2038b033402dd02ae027f0250022101ca0173011c00ed00be008e005e002f0000))) else (if page < 15 then (if page < 14 then (0xe0030004eb812602eae017004ff80fc00bf0038002f800c000bae017002fc41be0cd038817c09bf20ed06481e40da049ef06b83240de057024f8833419207102681275c19a0c902b8134093a60cb064814c096049f906483040f2049020fb83241820770248107bc1920c10378124083da0c906081b4092041fd07882d40fa07101afb832416607702480cf2417a0af02480f405ff20c905581e409202bf906482a40f2049014fb832415207702480a7d41920a903a8124053ba0c90548174092029cd06482a409a049014fc830415207902080a7241820a90248104053920bd054812407a029c905a82a4092035014e482bc15204901780a72415a0a902480b4053920ab0548124056029f9064829c0f2049013e4830414e049020809fe41920a503c812404b920c10528124082025c9057829409202f012fc83241320790248067241820990248104033920b704c812406e019fd05482640fa02900cfc82a41320790148067d415209903a80a4033da0a904c81b4052019d705482640ae02900ce682a413204d01480672415209902480a4033920a704c812404e019c9052826409202500cfc832412e079024805f24182097024810402f920a904b8124052017f906482540f204900ae4830412a04902080572415209502480a402b008403fe07efe81f3f60fafc81e3ee076fa83d3e20f0,0xf980f760f540f320f100eee0ecc0eaa0e610e180dcf0d860d3d0cf40cab0c620c190bd00b870b3e0af50aac0a630a1a09d10988093f08f608ad0864081b07d20789074006f706ae0665061c05d3058a054104f804af0466041d03d4038b034202f902b00267021e01d5018c014300fa00b1009a0084006e00580042002c00160000) else (0x10a005e005e046efbf45e7fe07e01f80f9fc0f803f01e3f81e007e0387f03800fc060fc07001f00c1f00e003c0183f81ac07e02b7803580e0056e006b01800adfc0d403f0153c01a807002a7003500c0054fe06701f809de00ce038013b8019c0600277f03300fc04cf006601c0099c00cc0300133f80fc043f0038010f800c0043fe06001f8081e00c0038010380180060020660300098040fe05b01f806dc00b603000dbf816807e01a7002d00c0034fe05701f805df00ae03c00bbc015c0700177002b80c002ed6057015805da80ae02a00bb3815c04e0176602b809802ec8057012005d5c0430175b02b806c02eb405700d005dfc0ac03f00b3801580600165702b005c02cfe05401f8051c00a803000a3f814607efe03f008fc0146070f0038008f80146060e0030008eb805c023fe04c01f8031c00980300063f812607efe03f004fc0126070f0038004f80126060,0xa890a740a640a4c0a340a0509d609a709780949091a08eb08bc088d085e082f080007d107a207730744071506e606c406a206800651062205f305c4059505660537050804d904aa047b044c041d03ee03bf03900361033f031002e102b202830254022501f601d401b20190016e014c012a010800d900aa00880066004400220000)) else (if page < 16 then (0x18a0a5042e2825410b4a095042e2823410b2a08d042c38217b81cc0a7ac09602bee067023ed0348197cc0e7ec0b604bb6053025df02d812ef816c0a7740b604bba05b029df02e816f8814409bd80cc057e80ec067c4082031e2031014c101880a7880c405bc406202fc405e029c2041010e10108066080840330404201d8403a0198202100fc201f00ced816eec0773e01f9d00edb01ddb00efc03ba2051a1010d1010e2021840134401b080361007cf017803e7807c01f3c01e0079a02d006cd00e80366803400b6803400b1c04e0078e017003ce017003ce00f003c501280162805400b2805400b0e007,0x7550733071106ef06cd06ab0696067506540633061205fd05dc05bb059a057905580537051604f504d504b50494047304520431041003f003cf03ae038d036c034c032b030b02f602e102cc02b702a3028f027d02680253023f022c0219020501f201df01be019d017c015b013a011900f900d800b7009700770056003500150000) else (if page < 17 then (0x6f836c197be0db069ee836c1a7be0dd06df883841a3e20d1064f08344193e20d1066f0834419ba20cd064f8834419fc20d1067e8833c193a20cf066dd82cc1577e0bb055df82ec1677a0bb055f88304163e20b1054e082c4153e20b1056e082c415b620ad054f882c415f820b1057d882bc153620af056f08304143c20a104cef82fc13fbe09f047ef827c12f7e09f04bee82f413bba09d046ee827412b7a09d04ace825411bb60bbdb04fdd827e7c13ba00b00500238118088d1058e8828744113a208db1046e8823ec411f1e08daf047821f3415a08dcd04e8236b413a08dcd0468216b411a0859d04682171c14e087c704b821e9c12e087c7047821e5c11e087,0x80b07e907c707a507830761073f071d06fb06d906b7069506730651062f060d05eb05c905a7058505630541051f04fd04db04b90497047504530431040f03ed03cb03a9038703650343032102ff02dd02c802b3029e02890240022b0216020101ec01d701c201ad0198017601540132011000ee00cc00aa00880066004400220000) else (0x2f00f804001e40d005802b810406f0007c83a01aa0c905c02d40f14c06601f40e205c028013408800cfd06682f01600ad05200b35016809c04a82100294e06701fc0e205e028013c08c00ed006682b41520a00470223341920b0056828011c088e805c02d415a0a904400a2ea07203501980c80420117f83041780b805802800814104e017007802000e80500193405a0104070035019009003a014fd07083601a00c10300177f819c08003f81d80dc05e028013c08c03e0077403601aa0cd0648220091fe0ee06082c015e0a604700bbf41e20c105e02e0140040d806b83401920c4044021c091e20b805482981100690147f83f41f60e6072021fe41e20b80548298110028f007002040f2041f906482e01600a905302200517106701b80bc050027811801dfc0b604001fc0ec06e02f00f8070037013005b841b80d806b834018e0a004b8183b41a00bd05802b414008e0447e83d01b60d806b83541280549402a00d003801a80c0052005ff07b036c1b00d706a82580ad2c05601b007803501800b405200cdc06c03541a40c405a81536016e0a004c8250110018d805b82a414009904b0062e00f004001fc0e206802780c2e00f004001f40e206802680c3f41600ad055029011802c8003c41d80d005801e40d2029bc03e010007d03c81a00b0035014f9834c167ee0f3069f783ac157da0eb055f683ac197de0ed075f3831c14fee0e7053fb839c18fde0e7063f4839c18fca0c5052fa839414bea0e5062f6839414bda0e5062fa83b41cbda0e9072f983afac1cfe60e5eb072f38397ec1b60d3,0x121a11a9114510d4107e10350fc40f6e0f180ec20e6b0e150db10d400cea0c530bfd0b9a0b440ae10a8b0a4209ec09b0094d08e9085207e2077f071c06b8065505e4058e053804e2047e041a03c4036002ef02cd02ab0289026702450223020101df01bd019b017901570135011300f100cf00ad008b00760061004c003700220000)))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then (0x1e20c905c02a414c0289602b00fa04d01e00c005a0249602b00d804d02080d406002d0127b03041700b7057829812c036bc03e010007d03c81a00b003500cca015007102480e0052024e805c02dc15e0a904400a2500a803400e006a02d0148022000ff07d03d81dc0bb05781fbb01b80cd065031009971060020008203e01e00e2e20fc04001f40e806c02e00f2e00f004001c40d80680280107f81ee0f2073035816c05701bcb815c07f03880dc05e0260075e01f007d03c81d80d005801c4b815c07102780f805e026ff07e836c1ae0d50657f83f41b60d706a83280b5d00d806483181880489402a00d003801b80bc052008f405f82f01760b805a8290069f20f10760384152070f107083781b00c10307a03601aa0c404a01f40ba04dd006082bc13e08c0446783341600a004e82381114e06701dc0dc057028013c02e00e97043806402fa00c9063031011007903881a7b01760b0056829011802cdc06682f014009d04a7f83f41f20e806b83540f13405a01f40f203c01a80a4048014bc03e010007903401600aa035014f0026412a08503c81d40c17007801fc0e206c0340140061f80f007203301780b0056829011806c0167e03b41ce0cc05601f6800c0040010407c03c01c7f83f41f20f607403601aa078e806082a414c0a404cea82e014009904b02200314e06701c40bc050027811805ff00a804001e40ec06802c00e00600290130022f20f004001c40d806802800c3e015008003c81d00d005801c00c00520260047802b8100071036014009e03e01800bc04df20e806a83341920880244001fe0f9074035c1920b803c4001c20de06803241400990304001fa0f106802b40f2069014eb832416e0a905002640317c07e02000fa07402e013408202db0038010006102f01700b12c05601b006a03001680a80192c05601d40d803501800b402a00c8003041760b805802800810007f83e41d00d705c02640f13605b00f807003701a809804a01600afd03781b80db069032a52050018008001c00c0046a027013009504902100aa019f0076833015806d,0x17c11778171416a3164015cf1578152214be145a141113ba135612f2128f122b11c71170112710d1108810240fc10f780f2f0ecc0e830e2d0dbc0d8d0d2a0cd40c8b0c350bc40b530afd0a990a0f09c6096f090c08c3086d08090772070e067705ed0597053304cf046b041503a4034d02e90278022101bd013f00f6009f003c0000) else (0x4540e406a03301900840229483900e806c0340194088024a082e80f403e01e00ec06402a9e02f014007c030010007c02c00e00600225e09e02f00f804001f00b003a8209e02f00f804001f00b003a5209c02e00f004001d00a0032180a004601800980400160070030010007840280110060024010005001c00c0040016e2050018008001c00c0044b40a0030010003801800897814006002000700300111902800c004000e0060022ae086023009802c00e004001ee2086023009802c00e004001e92086023009802c00e004001e5a086023009802c00e004001e5e086023009802c00e004001e52086023009802c00e004001e9e086023009802c00e004001e6e086023009802c00e004001e9a086023009802c00e004001ef2086023009802c00e004001eaa086023009802c00e004001e32086023009802c00e004001e82086023009802c00e004001ee2084022009002800c004001692084022009002800c00400166a084022009002800c00400165a084022009002800c00400165e084022009002800c004001652084022009002800c00400169e084022009002800c00400169a084022009002800c0040016f2084022009002800c004001632084022009002800c0040016fe084022009002800c004001682084022009002800c0040016c915a4124012e060ea07303900d406603274238b83a81cc06a03371637683900c9888bf20ae0175e62de82880456f0b4e09e00f5a62be8270039648afa09800c64c31182e8075c08dda0e00306ef0700183b583f80fdda8e87bb8d8fb18d3fa78cef888bf77e0ba3a80b404e025410805501af6030416a0b005682a411802c8c02600b004101c006402c008a4814006002000700300114102800c004000e0060022000fc06082e01680b0056028013804001e70835c17c0b7050027c11c01e,0x150314ac144813e4135a12f61292122e11a4111a10c3106c10150fbe0f5a0ef60e920e2e0dca0d660d020c9e0c3a0bd60b720b0e0aaa0a4609e2097e091a08b6085207ee078a072606c2065e05fa05c8056f052304f104bf048d045b042903f703c50393036e034903310319030102e902d102b902630200019c014500ee00630000)) else (if page < 21 then (0x17807c02000f206802b80dc0331804c01600aa035014806402df00f007483901920c6057825810e0689602b00e206c01e00d405a0290067a03841b00d506202d413a054f605f02f41700b705a829814a036fe078039819c0be05802bc14c08e03f81c405d7807c02000f2076034016006bfa0e106a83401920c105001823009802b815406e03500cec832418a0b805802a41100850145e01f008003c81a00aa03500cdc414e08602300dc03200e003de01f008003e81e40d00550148066a80d403e81d00b605802b81540297104f01fc09e03700f8067f41c20c105a82c01520408c035c16e09702c00e0032014a6037419807d036014009a044016dc410c04f02300dc052019003df01f80dd04001f40e807102680f3841b60d806b83541a00a00307e83841820b705802b4081b00c105a82801320880428063601700b5050026411008500c4a015006801c00dc060029003ef02f814009f04b023af00f804001f40f206802a80e0033fc0f007783a81cc0ce03f81c6500a803400c005a0290130016e208602300bc052016003eb83241700a004c822010e018d706482bc152099043eb832416e0a6047022010f1804c016007001900b0053f41e80db06c035c1aa0c402a5c413c07f02780f804001f00b003bb81820b705802bc15208e0175c410804401a80a402800c0040017f41820be05c02c0140040fe07b03801b00d7067031813c09603f815809fb00b805b828013208804380638016a0a503000a404b0006082f016e0b00500103801b00d706082dc11006000c64831815e0a904b021f0416e0b005782a41480880146082d415a0a90530220051aa0c905a8290118088042de01f008003f81e40d005801b8066f00f804001e40d005802a810406b40060020008203c01b80c0041fa0ec05a82c015a08c0160096000f907083701920a00304001c20dc06482801320609402a00d004101b80bc05200897042006002f4e084014009ea414e084013cc825c108017f505a81e40eb7703901a80cc064021008abe07203501980c80420114ac0e406a0330190084022,0x17c1175d16f9167c160b15a8153814a1143d13da1383131312af124b11da1169111210bc10580fe70f830f120eaf0e590df60d930d2f0ce60c750c120bae0b570af40aab0a5509fe099b092a08c7085608000769070606bd0666060305ba0557050104ab043a03c90365030202ab025401f001c1019201630134010500ae00570000) else (0x4a015006801a80c00520260044a015006801b80d405e0290047e838419a0c40568133401600a7050023010f0007083601aa0cd0500182000f107703b01d00708003e01820bc05a02c01500a004c0100071e00ac04001f40e2068028010405a0240067482a40e2069a0020008203e01c00d406001d9b02d80ec05701f00e006e02f003f403801700b005782a411007103000c73c1920b005782801180889702b80dc03e01800bc0520079402a00d003501800a40320059482180ae04601780a4032007fd07c83041700ad0500103e41c20c105b82bc0810006082dc16a0ad0500102580bd05281f409a0300168093041780b805802bc15a0a705202801180400166222d3828813c02200f4a015006801b80c0052019003ca415c06e01f00c005e02a0074001fa0f907983a01b00d703c6b832416e0af044021ef01680b005682a81500a204a823006a02c014f482d01580a805282880492c05601c409a03c01800b4049b00d70680334192088042812008f2805401a006e02f0148066000c105c02dc15e0a002053819c06e02f014009e027003dc01e007103581a00a003001780b7f81b00d0064831011008703f0138091fa0ec070834019a0c90428132500a803400d405a02900cec02dc1520a004c821c031aa0c90520264118088042fa02f016e0b5052025006971042011006a02d00c803000b4c06601c40b8050026811005bd80bc05d82c015e0ad04600b3701780b5050027410b5606b01d80bc05802b813c0320079402b414a08503400e00600290045501a807402e01600aa04d00c8017401920b0056828011c085d980dc06b7007801fc0e2068028013405ba00cd06482c014008e042fe83841b00d006683040c1780b0056829011807103681340597007801fc0f2071034013c0614e06701fc0a004f025011801d3405a01e40e805501e00d4048019bf05e02ec1600ad0520230059d80c105a82c015a0a404600b3541920b5056822010b7007802000fa071034014005b2807f02b815007e03400e006e0290045e01f007d03c81c40d005501c0066f00f803e81e40ec07103401600ab7807c02000fa079034015406e019,0x187f181b17b7176e172516ce168415f9156f154014dc146b13ee1398133412d0126c121611cd11761112107b102f0fcb0f670f030eba0e230dcd0d690cf90ca20c4b0be70b760af90a960a3f09e90993093d08d90875081207c9075806e70676062005fd0599054304ed047d041903b5034402e1027e023501d1015300e200710000))) else (if page < 24 then (if page < 23 then (0x1f20f407883841b00c905c01e3141680ac0528288049d00d8068032418c088022f402dc1600a905202200514c06601b00a004d025011005bd80bc05a82c015a0850167b03781ae0d506302580ade20cf05f02bc14c02efd07883b81a00b003c81a40532807883a419203801800a404c008e00600260043de0bf05b029c1440860135922be83601700a004b0220031c0c1e0070a403a4190079028012408c019004688310148094042e2029012808c04402175816c097049023c02dfa0f906082e016a0b005001033815c06e02f014009e04601f00c005e026d606401d80d006102c015c09e04900b00238014408403001080440120024b815c06b01f00c005e0260076a02d015c02e00c8057fc1f20e806b830417009903c50018007f03881040700370180082000fd07c83a01b00b505481e3601820b804c82581280888003c41d60d005801e40d2029a081c409e0300178080018008c505a02a014a0a201a80a75c1aa0a004c825011008700c4001de0d006082e01600af0500230110040d105c02d013809904b021006a018002c001e20ec05802bc15608f0384001de0c105e02c015e0a00478103f41e20c105802b414808c0167403601aa0d00648220090045b805b82d415a0a9044021c051aa0ad0548264110085022de01f007d03c81a00c205801a8067c41700a905202200d2031c405682a4128088042da02100e804401e00e006a02400a0030010005b604301d808c03e01c00dc04c016007002000f0006082f816a0b005001023009803c81600aa03500c805a000ff06082f015e0a00205402600d005801c00dc06002900c805000f820be05b82d415a0a00204001c20dc06d833c1400608c83e010007903b01d00b0038bc03e00fa07903881a00b003500cdc01e007d03881b80d0021d606701d80dc05e02c015c09e046010805bfc1ee0b0057829811c07f0174001fe0c105b82a4140040aa03500e805c02d81600aa04b00a7403601ae0d00648220090047b803c00fe079038813c060029e606f831c12e08f042811ba01820b80548290110028f106482e01520a404400a3e41e20d80648310110048,0x184d17ea17a1174b16f51691163b15e5159c153914c81499144313dd13b81347130b12c212791216118c1102109f103b0ff20f8f0f1e0eba0e640e000d9c0d460ce30c580bdb0b770b060aa30a4009dd0987091608c0087707e0074906f2068e063705ad05570500049c042b03d4034a02e70290021f01bc0158010200ac00560000) else (0xed408702a812408a04201100480154806401a00b004f024801ff81d207e034da02a00e806802a80f006a0300148090033fa0d806a834818809402a7f83f41820bc05802bc140040f007002040fa079fc07c03c01c00c105a82b41520a0040010260088038012008003201600a0030010005bc82180ae049013006401c008003fe83c41d00e106682c00e1f20f1070835419a0a00304001f20e106a8334140060fd07883b01d00e105801c3d01820b505682a4128034f406e035c1aa0c404a01529c0ce03f81b80ae04f024803a800c004001f408203e01b80d7e41c20de06c0340182060a703380bc05b028013c09a04600753819c06e02f015c09e0490076c035416a0a90500264031fa0f1070836013a060ec05e02b41540a4016518102680b403a00ec07003701a80b40290806802200e0060029013009002800c0040016320f803e81e40ec06802c00e33810c06e02f015c0a004f01300640100079401a007003501680a404c0089402a007003501680a404c0089804201600aa04d01c00b405201900b002000b3008402c011007002400c805802800c00400173810c06e02f014009e0460130058010007b0038010007f030816009e0209602b00fa06c01a80b405200c8003e41d00d806b830416e0788003f41f20e806a8324170078e106e81f40bb3405a01dc0e803c01c00dc06a0270127c02a00fa07903b01a00b003701780a40112805401e40d003701780a4011e80db06c035418809402a5f419806c02e01540a004d0248033f81fa0f807083781b00d00600280100060f907481c40d30007f83e81ec0db06b82bc0fd2e05700f807603001780b404c00e8003c41d00cf05802bc0e11802c015406e035018806400ffa0f006002a00636809803a016007803801a80900400190040016d010807902a811007803801a8090018008002f403401920c6062022008e045fc07c03c01c20dc06c03401800a00400183f01e00e406602f01600ad05202300fa04d0166c02e014009904400d402a005ff06f02bc14009f04b023a000ff07d03d81bc0af03f7e82ec1600af056829011802ca403c019007003401600ae050003fc021010007903b01d00b004401c009002800c0040017fc1600af055029811c02ea0030010004101d80e006e035,0x19e0196d191618e7185d180717a4176816de165415e3158d153714e0148a143413de137a131612c0124f11eb1195114c110310ee107d0fe60f820ef80e940e300d990d020c780c140bb00b4c0ae80ab90a3b09b1094d08f7088607fc07cd076906f806a1063d0601056a04d3047003e6034f02ec0296023f01dc016b00ba00640000)) else (if page < 25 then (0x6ee2be82880b404201d008803c01ce406a033018a055002ff83e41ee0ea072028bfc1fa0fb0730390145fc0f807803040d00600280120081bb8b260a2021008bf81cc0d6067031c10c07efe07c03c01600680300140090040cec64d0217903a81cc0e405173035819c0c7043011a500a803400e005e029003d200f205802b81540a004f02480a4010005ac05401b00d003c01c00b40520240060022500af053821c07003701800a40480089402d414a08501c00b40520260045200f2058028012408c0440148022000f1074034016007d03680b65c0ad05581b807c030017809801d2c05601f406002d01500900192c05601f407603001780b404800cddc57d05101fc0fa07b021008803c01c9402a007003501780b4052008003d0018004101f00e006a02d0107f83e41820b70580280081fa0f906082d41600a00207f83f41820b705a82c01411905401a007003501680a40117004001c40dc06c0340086e00f004001c40dc06c0346d03300f406c02f01700b605202801340940448003e41d00e106b82e016e078a703380dc05e028013c02e0078003e41e20e106f83601ae0a904c81e00317e07f02000fe06e02f015c0820379402a00d004101b80a400fc20d705b82a41320188003e41d00df06c035c17009703c70832417009904b0063041780b805b82bc140040fd070836019a0c10304d816c07902b80f80700370130066000ff06082e015e0a00207f83e41820be05802640814803401600aa050026812408c008f804c01e40d005702a80dc06a019c105e81f407ba808403a01700b0055022009002800c00400169209802c00e004001900a0022f00f804001e40d005802a80dc06bed07eff026412a07e00a80169205502200d405200c0040017f811e08703f01c40dfae0a604c8238110087023801bf81600ad050023810a07e03c81a405350098034016007003701800a4040019004001ff815a0a503f00a404b28054010406e02f01480900112805401e40920410148090011fc0ee05802a814c08e03f00bbf81de0ea073033815c07e9402a00f206801a80c0052005ed4703,0x18031790174716fe16b51645160615b01540151b14df1496143f13b4132a12ac123b11ca116610f5109110200fa00f2f0ecb0e750e1f0dc90d650d0e0cb70c200bbc0b580acd0a5c0a0509bc094b090208ac086307f2079b074506d406640635059e053a04c904b3046a040603bd035a02dd024601fd0199013500d2007c00180000) else (if page < 26 then (0x7702ec1600af053023805dfc0e106f81f8092047003c001fc0c105c02dc14007e02000ba500fe05702a00fc06801c00a400f3c05e02b814009e03e01b80c004001f0060022580b805802b01520a604401b009a03c01a80c005b0007f83f41e80ec06e03581a609203e014b801aa0a004c8250110087030013c09204700c5581ac07902f01600ae04601b801fe015008003c81a00b005702080dc052007ff070037c0c005f027cb015806c026810406a02d014eb0338092047003fe83b01820ad05482140590007e83841aa0d004c81834018e0b00500230110087ddc57d051016808403701a80cc04401e00e5e416807401e00e006a02400a7882e01680b005602a414c0a2044021006a02d0147f02100fc004fd07883b81d80e105801c3100da05402280b003800d0050013b01780ad0548214059aa0c40520264118085fe076037019208503f01325a06801c00d405a0290130023701780a004e8264118085c105b02c015c0a904f026410a02800c001ee20ce037014009e04a023003bb817c0af056829811c02ed706a82801320960428062b8158071018ca41e008003881b80d00500187802b8100071034014009e03e017809ae016e0b00548290110028013eb82e014009904a02200312c05601b009a03c01a80b405371042013409202400a002000bd80dc06a833419208c0267a82d01580a5051021006a02db803c0100071034014009e02ff005602000e206c034014007802d0120033fc1ae0be050027c10f2c05601c409a03c01a80b4053a20cd06001380812c05601ac0780300168090019e00a804001c40d005002680e006a02d0148023e01b00c005a02a014009904a02200700189482100aa04901a8090018008002c001fe0fd07603541780a004f026411808703e5602a00d806802080e006a02d0148030011580a803601a007803801a80b405200c0047202d01500a5051021006a0059602b00d604d01a80c005e02d8003fc1fa0c105782b4140040d606702b80920470174b015807102680f006a03001680a4019ae0d505c028013208700c4001fa0fa07a03b00f806102ecd016804101d80e006e0350120053f41d80e807283541880a40326302bc152096044021f901680ac0528288108035002ff83cc1ae0d5063026412c056,0x19eb1995193f18ce185d17c61721169615ff158e150414bb1457141b13c5136e1318128b12271183115410fe108e10450ffc0fa60f420eec0e620dfe0da80d520d230cbf0c420bdf0b890b250ac10a6b0a0809a4091a08d1086d083107cd073606ac063b05a30519048f042c03c80364031b029d024701e30172010f00c600630000) else (0x3801920a404c82301100850300152be838014407203501980c806002100e804401cf004001c40d005002680c005a02000700230016808003a010407603801b80d4049fc0fd076036815209e04281f8059d00e106f835c1920990428120031700b00548290110037013801f241820b8054829011007903881a7b51d08e2e0ea03901a80cdc0c2e00f004001c80e2066032014009e04d0186ec2be828808403a01100730016c08002080ec07003701a809802dd00a90520220080037014009c00fd00d706683241100850246f4082035cf06482bc15a0a00440217a016e0ad054822010a028d605b027812e085003fe83b01b40ad054827810a02ce806c03401920b7050026410a04800c6c03581a00ce0648310110086024011b8015c071037818009fc0085030001b3815c09e0478216500ae05602a00d003801a80c00520078003fc1fa0f606b82f817409e04e02140fdac0b604f025c10a057ff07e83041760b00500103fc1fa0e9073837818209c04281fb601a80d0066032418c0880420123901a80cc06282130010005002080f80700300100038018008a703380dc05b02b814009e04a0074b01c00ac038818009a03c0180093c01c00ac04001b80c005002680f0060024bc03e00fa0790340160082035014ca410805502680d4048008002f80330100071035814009e04d02200c00193405a01e40aa04101c00d405a0059602b00fa04d01a80c005a024e805802a413209704a822010e028f807403001680b0054829013008801c00a38181c80d40660327f83041600af054823810e071037813ee01600a9053022006a025002ca00d003801800a404c024002dc01e008003881ac0a004f02680c2980cc02e016c0a004f02681100194e06701c40d605e028013c09a00ebe05802bc14c08e03881bc09f0007f83f41ec0e406f02f814e0a203f6a03301900b404201b80d406602200f007002400a9a03f41820bd03a00e006a02400a7f83f41e00c10540280080031c460d605d02d80f207701d6c03401920c60440134090045002d601b00a004d02080d406002d012008001c00c0047203501980c5042015409ba808403a01700b005502680a4048014002fe83e00fc07902c012406a018fe04682140fc02c9403801500680300104070035002d3019806c02e014009a049002ff83c41de0b6053828810c026,0x1ab61a4619ac192218a5183517c5176216f2169915ff15a6152914b91463144013ea1394134b12e8126b11ee11a51176113a10bc10310fe80f920f220eb20e760dec0d7b0d0a0c800c0f0bab0b210ab00a4c09dc095209130896083307cf075e06ed067c0619059b04f80487042403cb035b02b7026101d70174013800c700630000))))) else (if page < 32 then (if page < 29 then (if page < 28 then (0x29a0ce03881780a004f02300bf6016a0a004c8258110018d706a83241700b5050026410ff00f004001fc0f207103401600a004f01c00dc061d00d006483181100550228016f00f804001fc0f206802c00dc053e20d8068032418c08803c81a4053e80bc05a82c814809901a6ee2be82880f605a02100f404401e00e7883241700a904381a404fd00d0064831811006902a811400baa0c905c02d414009904b6a832416a0a90500264031c20c905a826412c018d8068032418c0a904401e40e2069fe06b02d80f2077fe06b01e40ee037b803c0100071034013405bf00a804001e40ec06802c00e006002901200237715f414405a0210104074022010c001fa0e106803341920990306a83401920c605402200f2069014ec030416e099044021c031ae0c9053026411c087fe070037c1ac0ce02f6683241820ad0500238111fc0bf05b02b813a03ee0068832415c071030014007c03001300800100059602b00e204d02080d406002d0124a410804d0248090028008002fe83b01b40b005782b414809e04e023010fb00d006483181880880238116a80d403c81700aa04401a8066000e106c034014005f02b813e9c10e029013cd813209704381d807c03801b80cba018c0b705482641100870145f81fc08003f81b80ae04f02080de000fd07d03d01b80ad03e6b02fc16c097042815fc019808003881a00b8050026811005b29043015c09e02600c802000fc20df06b032418a099042815c031fc0f807803040f20710300140090040014eb033818e0af054829c10c046e106f83681920b004f826410a018d8068032418808802b811c00fb00d0064831811008502401177715f414405a02100bc05a02b01100780391805402140b005701c0080032014003d501a807402d81600ae0550268053f41ea0f207503981aa0a2a683380dc05e028013c08c00efd07883a01c20ad0387403601ae0d006482200d20479482000e206e03601a00a0030d506482dc1320850208087f41c20bc04e826410b1803081600aa03801b80d4032007d8064831818807903881a7a01c20d5064822010a048e806c02e01600a905002641100850140063a01700b005482541100850145a02a00e806802080e006a03001680a4028008,0x1976191218bc185917b5175216e11671161b159b154514d5147f142913e01370133412f812a1120a1197113310c3106d10240fdb0f850f3c0e980e270dc30d390cd60c720c0e0bdf0b6e0b0b0a9a0a4309fa097d091908a9081f07bc074c06e9068605f9057b050a04b40450040703a4034002ea02a1023001da018400fa00970000) else (0xf005402000e2068028013c07003001780a400fb00d005b82c0140099047022010a018f005402000e206802780e006002f0148080010005fd07083781b00d706802640c1fc0fd07083601ae0d006783001400800307f03c0102079020d402100d004401c00d406002900a0030010005f9070832415209904281200316c0a803b01a007c03801b80bc05201600453819c05b02b814009e04d023003bc01be0ce04001c40d0057027811805fbb41c006a03301900c003701a80cfc018008003e81c40dc050026810407c03701a80c3c01c00a803c81a40c1fc0f005401f80f2069fe07801f80f2069014db02a00ec06802080e006e02f0148058011e00a804001c40d004d01c00c005a029002fe83cc1b60d806a83100a9fa0d5056828013a09904678030010007d03881a00a004d02080e006a0300107403601700b0054828013208804380a003129042015409a035014802000bfa0e005802a814808c03000b3441920700307f835c15e0a004f8267841920b504c80dc02e007a003000fa07902080e005a0208003f41e20cd06482a40e150084034015409a03801800b4052014002fc03c010007f03c81c40d005802b813c070030fe07e83c41780b504281f80597906702a00d005e028013c09403801800a401c008003ca419c06e02f014009e04a0074d816c07601f00e006e02900c801ff41e20e1066832410a04cfd07602d41600ad04280b29006802c015409e04d024802000f6c08603c815c09e03e01c00dc04c008003f0832417009904a0063f41c20da05e02e816a0a004f02169e0a801c00c005202601200235c1920b5050026410e018ff07e830416e0b50207f0380102079038ea83241820b504c8063601a00c905c02c015208804381e40e2069f005402000e206802780e006e02f0148022000ff06082f01700af0507802b8100071034014009e03e01b80bc053dc0c105b82bc10e02efe07783a819c0bf05381fbd01d80e80728310149e20e805c02a414c0a4043ff83f41f60e605a82b414a08794838019c0cc03000c004000e0040017c41a00af0500230110087e005702a00e2068030013c08203801b80225c0e005701c40c004f02080dc0535607f03580fc07602f016008c016a8034014009e03801b80c005e0290100030011c08afa0e0051018008403a0110073c019c08003881a00bc04f02300bffc1dc0bb05782b411c02e,0x1b1c1a851a08196419011877183b17a4174116b7164615c9155614b21469142013d7134d12c3126d1217117310e9108510220ff30faa0f540ef00e990e0f0d780d150c630bff0b8e0b380ae20a7109e7099e092e08ca0874082b07ef07a6071c0692063b05b10568051204c9047304100392033c02b2024101d0013900c600560000)) else (if page < 30 then (0x6a832416a0a9046022010bc00d7064823811008703000d80520279903c8166e00f003c81c40d80680280107f016808003e81d00d805c01c00d405a02400a7802000e2068028013c05e0200060022e815f414409e04e008ae00f003e81e40e206802680a6e00f003e81e40e206802680c3f81f80f004081e7841b80d806b833c140060bf03f810007f03d01d809e03e9602b00fa04d02080c005a024a603300d805b028013408802d0065c01f80f007002000e20680300134061c20de06c035419a0a00305a02b00e806c02680f007003501680a4048014ed05a02b00fa07401c00d405a02900a0033c419a0ad05002381112c054829410a07102680f006002de106f83741ae0d406482801320870420062000c105f02ec15a0a00204a01920c605782a012c08703400e00600290047483941780ad05500b3341920c105782b4140088043dc01e008003e81c40d004d014d0018008003e810407603801bff02d815c04101feee2be84a419c0a202f013c09a04602101040740300110038018008fe077030016c0b0057829813c08e02080dc05d680a803a01a007803801a80c0052014002d3019807d02d814009e04d0220032500e005b02b815006803000a4033920c6057825810e0279403801680a805102100d006002080e3601800a004c822010807901c80a7f01e00e906603241780b005682a414808c03e8134059f80c105e82e81680ac04e01f71016a0a904c82301100858083f81f00e106082c00d00600280120081fc0f807803381980c10340180090040a804301a008c03801b80c0052016007001efa08602300fc06e03300b0038010007ae05401b80d003e01c00c005e029003ec02d41520a004c822010a0188003c41dc0d005801f40e006d026fe03c010007d03a01c40d005502680f0061680a803e81d00d003801a80b40520140047e03c00fa07903881a00b805001a80b6a010c06802300e0060029013005801c007ec05d82bc15a0a404600b3f01e008003e81d00e206802e014008202de006702140c000ffc06002000fa074036017008203e01e00e2bc0de03f01800be056025807ae00fe07803800f2071034018009e030cc05702b005c00da804301a008c04101b80a402c00e003d3019805b02a814009e04d0220033f81c00b604301d80c004602080e006e02600b0038010007ff07b03a01ce0c6057829bc015808003881a00a004d02080d405a024fd07002ec1600af05202300c002cddc57d0a0030014408002d010808203c01d00e0060022,0x1c931c3d1bc01b9e1b3a1aa31a2619da1976191218d61880181c17b8174716c9167315dc155215091498140e13b7131f12d61273120f11ab116f10940ffd0f730f020e910e480dca0d5a0ca90c460bf00b650ae80a5e09e009630900088f0805077b06fe0674061e0594055804ce046a03ec03b0033302c2020401ae012400b40000) else (if page < 31 then (0x3c41b00d5064830015005900c7c836016e0a004c822010e018f907883841b00d506483001680a805002641100870300120070018a603300fa05c028013408802d8003c41d00d005801f40da04dfc06601f40f206c02e014009a04402080d4019700b0054829811002d01280165a0c803401400920460220022540bb05681a807402c015808b5419a0b5052022010b4104e01f409a041010007402800ca0832418c0af054026010e06801c00c005202000c8016800fd078830015a0a8052023010006802080e006a02901000233815c09e047821bc81740b605980cba81740ac05580aa9410a035012ff03dc0f2077d4062811400bba0cd03e8177a4190071034f001e40b20499704380dc02f4e08701b809efc08203ff907a81f40eb0007c83a01b00c105b82c014e0a003c01030015008002080f006e03001780a4048008e806a83401920b805802a410e0480147403601a00c905c02c015208702400a2000fd07a03b01780ab04f027012407cbf05b82d41660b00548254110028b801fc0fa07103701a009a030a403200d006102a813409200880030416a0ad0548280081fe0f906082f81520a00207c83c41dc0e105802a40e11604b015806c01e00b801a2809402a00d003801500264831815e0a604b021f541920a404a023010bfa0e106082f81700adf107703a01c20c103867832414c096044021fc41920a90530290051c20c904c8258128018ed05a029410802d0127202b01500a50420093901680a80528210049c80b40560294108024e605b02b81500a70137302d81500a7043009b9816c0ae053821804d8c0a604b0238110087d405a027013009500a6b0278130097043005b341920a404a0217a81b40ce065812bc81b40d6069814bc81b40d4069814b841aa0b50568274119fa0ea07303701b00d50690310144054e0068832416c0ae03881800a00410180098040008002f403801a20c9054829010e07103001400820300140080010005,0x165e15fb159814c0145c13f8136112fe129a123611ed117c10ca0ffe0fc20f860f4a0f1b0eec0ebd0e8e0e5f0e300e010dd20db00d810cf60c6c0bef0b720af40a840a2009bc0965090f08b90862080b07c20779073006e7069e0655060c05c3057a053104e8049f0456040d03c4037b033202f602ba027e024201f9017c00cb0000) else (0xe806082d41520850147a02f01700b504a0214068025fd07c838419a0990304001a00c105c02c013e08c0440103e41e20e106f0280132060fd06682d414009d042dc02c01520a604400a004a0058c031814c098047022010e05801c0064029c00c105c82a40c0034e806082dc1600a9044021c051d00d7068032411004d0228017a01820b505682a4110028a804201a008803801a80c0052019006002000b2807883a419203801800a4048008b2457d06a83241700a00428062680b403e815407803801a809000b0007883b81a00b003e81b405b5406a01f40f205802a8134088014be03f010007d03c815409a041016fe836817a0b504f0217c419e0af0500230111700b605002781320940440214031740ae0510278138085017001b1016a0ad04a022010b8a0850248117c41c20c905a82a41440990140062580f107703a01a00b005601f4082030016809001990086034016009e049023009802c00e003d0018008003e81e408203501800838010c0600037f83981820bf053821804db00b8050026411003700b801ee20a803c812408202901200235019808403a01b00b805802a8134048014002c6016a09504280e004001900b00223205502680d40520140040017a01b00d006482200aa045002d3408c026010805800f0007883a019a0ad0386a03241680a803e81700aa04901c00d405a02900a00229006802b815409e04d024802000f2805401a006e03501800a400bf80ec06002d015a0a904e02140fa0350166a01d00d005c02c015c0aa0500268124028008003fc03c00fa07903881a00ae04d01c00d40615006802200e00600290120084028005b405401e40d005501e00e006a0300148090028008b803c0100071034013c05fa808403a01700b005502200b4052014002dc01e007d03c81c40d0050016d301ba0cc036016c0a004f0268032f00f803c81d80e205501c00d4033600a9053029011007903881a6e00f004001c40dc05002480a6300a804c01c40ae04901c00a404c01900b001e5011806202a013008c04402140d005801c00d406002900c802000fe20e106e03601a00c10307e83ec1cc0e406d828bc018007f03881a009e04101c00dc0419a0c905782b4140088043f802dc15e0a704001c40d806802800e00600290046382d81500a7043009a5207102680c005a0200070023f41e80f1070833417807c,0x1af01aa71a4419fb198a193418eb188817fd17b4175116ee169816011590152a14b9145513e41373132a12e11271120e11c51196112610810ff70f860f570f010e9e0e3a0da30d320cce0c6b0c210bd70b260ab50a5109c709230899081c077807210697063305c2055104ee048a03f2031902c3027a01fd01a7010300ba00560000)))) else (if page < 34 then (if page < 33 then (0x30417e03fa082a013006802c00e00600290100064010007fd07c83d81d00d805c01e2000fd07c83a01b00b504c81e3e41aa0d105a8264031f20d505a828013208800c78032010007103401600a004d02480b4040008003dc01e007f03e81c40d804f0187c83a01c20d706082dc0f1e00a803881b80d806802800c00520260120023f41f20e106c034019a0a00306602100d805c028013408802400a002000b4c07e83c41da0e106e814009a0440067883841b80d706082800c19c0c803701840b0057027812408800e0045c01e008003881b80a004d016f0032010006102c015c09e04902200800115808403601100780300168090028008002c001c20d806682800fa05d02ac001820be05e02e00819407203501980c805a027012c084022e0066032010806102a814009e04d0248090032008002d2019005802b813c0920440047c83a016a0ad0548220051fa0f907403741b00bd05c01e2e00f007681f40f20710340140061d00b004c01e4082039d404201d00b805702a8110048014006002000bf20c90608264128018fd07c83a01aa0c105c02640f11804c01e40b005701b8064029fa0f803f01e40b004901a805400b3008403c8160088035012008003200c00400163009803c816008201900a0022000e106c034014007d02e8137e41b80d806a831016a09402a4001c40d8068028013c06002f0100030011ee0f507783b41d40a2a603f41da0e106e82b40a004d0220032900c803401840ae050024801ef80fc04001f40e805502680f005b7807c01f40f207103401600aa037bc03e010007d03c81a00b003701ae402100d005802a8140092035016805000b5406a01d00b805702a8110029d20e506e033419404cff07c83a01ae0c104c81e2c00e004001840ae0550278083e41d20c905b029c10c026fd07c83841b00b805a81c40d20298003e41e20e806c03401700b705802880f0070fd07c83841aa0d004c8182e00f003c81c40dc0680280107e41ae0be05c02dc14c09901b7883841920c40548264110048d7064828013208804381e4072029d806b828013209404400dc02e007f106482a4148037013801e500ac05401a007002c0120036c915f40f205902beee05600b3701b00d506202500fa07903af603841aa0cd0428133841aa0c904281e40e2069,0x1a2e1a0c1974191e18ba1871181b1777171316bd162615c3153914bb146513db137712ed126311ff11b51138108710230fcd0f6a0ef90eb00e190dd00d6d0d090c990c020b9e0b3a0ad70a4d0a040986092208b1084007cf074506e10698064205de058805180480042a03c6036303000290022001ca016601270102009f00560000) else (0x7403601a00c90630310144092ad012805401a007003001780b405200a8003841b00d706a834017409e04e02480c1fa0da05e82b413c092ff07e83841ae0c104c82480c0040ff07e83d01d80d506082f413c09203e5680a403200d0058028013c09a0490057f028810c07e0037503381980cb02781375419a0b5054828810bd00b805b82d41600a90510248110028e805c02d41600a90510214051d00b805782a414409204380a33817e0ae047821801d5a01920c7027811c015bb8afa0da051027813809202d008803c01c009002ba01ae0d50668324144092043fc82c015e0ad054828813209203480a3a01700b005782b41520a204900a2000df06e83041700b005002480815a02500a803400e005e02d0148084015fe0fd07d8278138092ad011804c016007003701a80c403200ae106f833c17409c0494001c20d806803041700b005002480c00408003681820b705a82c01400920204001fa0e106e830416e0b50490103a81b40ce065816c09f0007083601ae0d005e82e81400920304001ba0da06082e015e0a00490102000da06082f015e0a004e02480815a001400600256802480280135a005200a004d6800c8028013c20d8068030417a0b9056824811e060da067030417e09c049023c10dfa0da06082f413c092fd070837417409e0496d03041700b705a82c014009e04e0248081c20df06b830417a0b50496d030417e0af04e024b681820bf05b8270125920a20490227841ba0d506082fc15e092ad00840050012b40218014006af8092009002ba01700b005482981480a20496d030417a0b504f024ba81740ae05580aa881240860426d02e813c09c0494d016807402080ec07003701a8053601aa0b7054828814009904900629c0ce03f815c0a004f02300bf841aa0b705a826412c088a4811006a02d00a002000b2c05601f40e203c016809004341028013406002000e80380114806401840aa04d02481180112c05a82a414a07d02680f006002d98043016008c038013006402c014007002000f2e077830417e06e01800bc04c00e,0x178b172816a8161d15d4156414e71467142b13e21399131c12b91256120d11c1111a10b7103a0fca0f590ed90e900e100dc70d3c0ccb0c5a0c110b930b220ab10a7f0a4d0a1b09e9096c090908c0087707ed0797074e070506d60680064e061c05ea0587053e050204d30497042603b6035202fc02a5024101dd0179010800710000)) else (if page < 35 then (0x23009801b80d404001900a002000ffe0fd068830417c0ad0207e83041680b0054829c132096044021008003500c5c02d01600ac05482981100840140093f41820b80570280080031014fc02a00fa079038816006a029002fe83e41820ad04c8103e41aa0c104c822006a015002c001c20d7064831014009904b82200c00489a02d00fa07402080e006a03200a7403041700b705a82a414409204400a3e41c20c105a82c015a040ec06082d415a0a404600b3e41920b805802a414808801453019807102e013408802dae04280b800dfe0fd06c035418c0c105e82b8132096043815805dfa0f806482b81320870177e83e019209904381e6800fd05e82b410004101c00c00415a02500b505682940d003801b80c005200aa4035819c0c805701a00c202ea482d015c0a904001e40c204901700a402b4905a02b80f206102480b805a029013806002c015a482b815208103c818409202e014c001820bc05802a41320408003841b80d506482800c17905402600f206802c015c06e02900c802000b7905402600f206802c00dc052019004001eb404a015006801b80b40520190055680a482a013006802c00e006002901000640151804c016008203500c80500114806401a00ae050024806400f64c15c02ee0051018008402200300129c0ce03f81c40c204f023003a5c0bf05701c409e037017801ec2086027812404c016004001fa01700b505802a414c0a20490216f80fc06002d01600ad052027011808003e81d00aa04d01e00b3a01b00c906202e01520a204c82541240870140062a80d403e81600aa0520220053ac15e0ad05302380de02ec804c01a00b005002480e004a02000c802000bfe0fd07c83b81d00e406c035c1600af056829014009e04c823010a07e03c00b3f41ea0b0056829014009d04c823010a02cf906803241880a904c8220091fa0f907a83a81cc0a2ad012805401a007002f0148034015c20c905b82d41440990490062a00d004601a80a404c02100b002000f5006802200dc06a0290108050010005a603b419805c028013408802df107403601ae0d0064831811007102bec035414009904b022006a015002d201e00c803c81c00b004f014801eb403d817c0b805b82c806c029013802a500a803400dc0600290120022b400b4052025005001b5817e09804b80dc02df20e106483041520920300103b01ba0da05802b414809e0490230059b40c105e82b413c092e806b83541a00c90510248110048,0x1c121ba11b4b1aa71a2a19c71957190e18ab182017af173216dc1686162315cc159d14f914a3145a13e9135c12f8126d11c81157110010a910110f860f130e790e150db10d8c0d360cd20c6e0c0a0b9a0ace0a2a09c6097008d907da075006ed06a4063105ce055104d4047003f3038303120292022e01e20199013600b900700000) else (if page < 36 then (0x7f02b80fc029013801ff81a20c904c81f8043fa0f907403041600a9052826412a09203c0100029fc0c904c81f80d2021e805c02dc1600a904401a404fd00d0064831011006902b811c00ffc0ac03f00d4052025fe07403601aa0d006482640fc048010ff03a014c08803f00d404a005fe07c83a01b00d4064826412a08703f01040500218083f81c207e03481240530107f03601ac0d4066032414009904a02180fc06000c4001fc0e8064831414009904281f80c004800c7f03601a00c903f01a408e007aa05301a80cc03a016c0b005502681100435406a01d00b805b02c0154096044fe04c825c0fc017003d301fc0cc06082c014808503f01c40b8044010f403601a00c9051025c12a09202452828812a0920437f032413207e0108067a01b00d00668324110069022ff03041620a803f01f40d003801a80a4043fc0d8068032418808803f012008e007fe07883601a00cd05a02a011007e03a01a00c004001c00a40420149483f81e00dd06c033019208e03f01a00aa04801780b405202100cca41fc0f906a83240fc07d0300124088029010dc02980fe07c83841b00cc06481f80fa06802200a40437007f03c010007e03e81a009a029a604001fc0e807083601a00cc03f01f4088021fe07403601920c603f012408a005b2457d07c83541920c10428063e41d00c10548290110028fe07c83c01920a903f01f409204101680a7e41e20e106482e01600af0548288092029fe07c832415207e0300102c915f41d00e106c03401920b80510248090018c7051025c124084fe05b82b411008503f01e40e2069fe078832416a07e03c80e40335009803401600a004601c00c005202000c8030010007a80340140070030014808002e00c004001e000fe07083601aa0d006202dc16a0b003f0150081c20dd06a82b011a0870067403841ae0d0064828810e048bc03f81f00e104c821410007e03c81a008203801a80623009802c010406a0190040016920e006601840b8058028013c09a044010003c01949028013408202d00c80380115a019808403601700aa05002680d405a0140050022b402a00d005702780e006e03001480280094d07803441800af05301f40e204f026810406e035b803c01600af0530238100071036014009e04101f80c2c015e0a604701c40de04f02080ffa01b00d106483181700a504c821009001800af402e01600a905202200e2069024eee2be85001800a2040016808404101d00e006e0350180088041ec0de06c035c18c09902b005e300ff07e83e01d00d105481e00e005801880669a08402200d4052019006002000b6007002000c20570278066300d7068832414c08701c00800320140047c03a40f00710348122000d106082e008003f,0x1f0b1ec21e791dd51d8c1d291cb91c701bf31b901aec1a9519e3194b18e8185d17ec17a3170b169b165f161615b3152914ac13d412fb126311b1114010a810380fd20f7c0ef20e680e120d780d3c0ccc0c690bb80b2e0a890a3309d0091e08ba081507b1070a067d05d8052604b6041f03af02e1027e01e60175011e0093004a0000) else (0x1fc0fc064830016e0a804c823c10a08003f01f408203c01c00d4052021fe07883301920b605802a013208c04282000fc07d03800d4043fc0c9054026411e08504081f80fa038010ff03f019209904702140fc021fe07e033419209904281f8043fc0fc07083241880a904c822010007e03e81d00d00550268120078030fe07e03e01a80c004c82140fc06801b80d404201800a7f032418209903f0086e00fe076833415a07e03e81e40d0021fe07e03e01920b8054829810807e03b01a00b004401b80b404802100a4001fc0d7067832414007e03078033010007d03881a00aa050026811006000cb883300fa07102a814009a0440067f03341920c1050023811007e0167c83401920c40548264110079014de01fc0f806b02d80fc07903a01a00b0029,0x9190834076906df067c061905340483043a03bc02d7027301dc016b00fb008b0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2320 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (8726+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 8726 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 8726 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 8726 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 8726 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 8726 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 8726 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 8726 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 8726 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 8726 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 8726 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 8726 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 8726 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 8726 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 8726 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 8726 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 8726 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 8726 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 8726 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 8726 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 8726 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 8726 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 8726 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 8726 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 8726 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 8726 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 8726 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 8726 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 8726 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 8726 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 8726 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 8726 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 8726 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 8726 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 8726 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 8726 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 8726 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 16, refAt (2304+i.val) < 8726 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2320) : refAt (i) < 8726 ∧ rawSeed (i) = rootMask (refAt (i)) := by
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
    · by_cases hp27_32 : i < 2048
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
          · by_cases hp30_31 : i < 1984
            · have h := seedPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := seedPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
      · by_cases hp32_34 : i < 2176
        · by_cases hp32_33 : i < 2112
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · have h := seedPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
        · by_cases hp34_35 : i < 2240
          · have h := seedPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases hp35_36 : i < 2304
            · have h := seedPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := seedPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8726, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2320) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8726, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2320
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x120903ac4026e0e4a074d038f81d1401ca07a703cf81e940ea6099b060081dec132e099504c9831bc0e32073d07648284400b20e5f00a08027c05be02e707658026c16a60a0107b782682060f00e7038f803a419b20709038d842640eee121103a681f240ee2052908fe847e423ae07a703d5842a4060e074106fe838ac223a080104038201406d60745007280d140b0a042d07fb818dc20ea0b7b07188284c18320355043c82ecc1f4a0549001f83b6c0e49034583a681c7c0e8a00e503b581ea40f4e07a503d081eac13360c0103bd81c240e0e06f9085081c6c0ea6071903ba83bec068a0de1047f82ebc1bb6030b018781cf40f0e003f07658383c109e0ec5039283764102a05af03ac83b040ebd0307807381c7c01d20cd903bb848440e9a11f903d3803cc008a08c5018080d340c860775077d80c1a0c870709038d8426423ae10a9090881d340f920771029481eac1bfa0807066c847f40f4a07a102c2841d4097e0c9f03b240d3601d20cd90073847e40f4e071f090881d3401e608c5005d80c04008a0777008f81c240e36109903e481dc40a5211d703d5842a41fc2076507bf80c1c17d2075907bd8053c23950307869c81dd201cf00e9066c81c240e36109903bb848440e9a07c903b8814a423fa11f908eb81ea40f4e079f03d081eac13360c0103bd81c1c0df210a103a981c64156a074501a6823cc0eea0efb0073824540c86058904a981c9412d60741002780af41af202f506ec80c2c06060307018882f741f960d330764816cc0b5e0765051f81d7c23e2076b011b82f5a12d7095303928190c0b1208f303ba83bec23ae07ab090881d340f920771029481c240e3600e9084c82ad40e8a0cd908fe847e421520de70214837f41c560fcd03b2838c4100a0de1001f83edc1832120c84a9c190c0b120709038d803a42132121103a681f240ee2052908eb81eac2152095303a0810a41bfa038504028385212a7064308eb81eac2422074d03e481dc40a520709038d803a421320ab503a2823cc0eea00e7077d81ddc069a11f903d481e7c2152099b060081dec0e0e06f9085081d4c0e3202bd017a80c2c06220ecb05ee837641e9e0ec90095828fc073e081707c482dc4198a076b03ac81d7c0b66018b069f4190e0f5211f9090881ddc23ae07ab03a681f240ee20529038481c6c01d21099055a80d340e8a08f303ba8039c122a0efb08fe842a40ee6064305c98246c10f20bb304a981c9412d60741008f80af405ea030b019882f7414ae0ec907c481d6212d7052906f3810a41bfa0e310400820dc11e2054884a9c48440e9a07c903b881ddc0f5608f30294847f4069a0b9305d981dcc0eea11f908eb81ea41d3e0e9903a080aec1bce0764848ac1d3410a20859042581c940ee60ec90091c048c12d60a888479c48440e9a07c903b881ddc069a00e9066c81c240e3610990294847f423f211d703d481e842152043902c5838c4186611db0402823cc10a20859039281dcc237a0af10029c014c078908f3838481c6c2422074d03e481dc40a5211d7021c838c4186611fd02c58476c01d20cd9084c8201c238608050400830640f560ab503a281ddc23f207a703d281e8421520d2f084f8039400ae09c104e5826f41a4a11c9002c823cc0e7a072508dd846f2069b0529038d80d34068a034903ba81dcc0872058b042c83cdc12a60b7f02fb820d6114a10348074c1ddc2422074d03e481dc40a5211fd08eb81eac0e0e0709038c81d4c0e36099b060081dec18ea09b3037c81dfc21821219040d803a4106a034d01a280d241236077503b9821040872058b061e830cc20360d5c841ac475c0f56121103a681f240ee20529038d81c24215200e9075381d0424320819040d8485c0eb2077708fc81ea40f42099b060081dec0e0e06f9085081d4c0e320ee703a2820d401b60d8303ba8469406160331018782f741d960ec906ec82b9c0ebe0fa9015e808941d820915059881c921f530709038381be42142099b060081dec0ea6071b038c848440e9a077708eb81eac0f9207710294842a401d20ea703a083b9c0e8a00db090c8206c106a0d8308fc81dd4234a030b076583764061e0313019883bec023e121703ac81d940596121301ae840bc0e4a11e3024882caa1b07043902c58360c1c610ee783bb848440e9a11d703d581f240ee20529038d81c24215200e9075381d04023e121703ac81c1c0e32075304cd830040ef60c7504d981be40efe10c108fc81ea40f4e07a506c7822f4186e076503fe80d740ed602290165848541753021307d4420d623ae07ab090881d340f920771029481c6c0e1210a9007483a9c0e8200f3090c820641036121703ac81c1c0e32075304cd830040ef60c7504d981be40efe10c103bb847e40f4e07a5085081d1400ba083505e2802040e4a0391055981d9405960ba9059580dfc1e4a0491021c8477c0eea0d69077d846941bb2031301878478a175311d703d5848440e9a07c903b8814a40e3607090854803a41d4e074103bb8486410320ab303b280b2c242e0759011481c94023e081b08fc81ea40f42035d01a98484c1f5611310738809bc1751083583a281d040eb2077703a681ea40f4207ab038d81c242152099b060081dec0e0e06f9085081d4c0e32014100d782f741d960ec906ec82b9c044a075f00c583b04034604910136809bc0e4a0fab0669820d4165500e9890c82064242e0759038381c240e320753038d8266c1802077b063a826cc0df2077f086081ddc2422074d03e481dc40a5211f908eb81e9c0f4a07ab085481c7c243a074101ac8447406fe07450074810b41872005d090d81dd4011e0efb049180aec0eca0a1f054580e641dce0724890ec1c7c24320819040d8485c0eb20707038481c640ea6071b04cd830040ef60c7504d981be40efe10c103bb848440e9a11f903d481e840f5610a908508047c01e6121b090f81d141872014100d7824c41d960ec906ec82b9c044a075f00c58068c04c6121d03b94487e0eee1219038f848440e9a00f3090d8047c243d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10a907be81d1401ca0cd903df81f0c23fa11f903d381c1c0df210a104cd81d4c0e320dfd0715810b420ea0a09040380dac0ed60e3103b28306406aa09a504d3826a40ef20991002583e9417fe0f5b02614012e2422074d03bb80c1c0ee60349007381c7c01d20cd9038481c6c213211f903d481e9c0f4207ab085481e1c007e004b03928026c1f12) (ReplayFast.packedGroup 0 0x12e0a52))))
def a0 : List (Nat × Nat) := [(37,0x1fc0fc07c83841920b50540288140099049021c10807e02080a4042018), (41,0xe805c02a414c08801680a004a005), (115,0x3f81f80c905482640fc021), (116,0x3f81f80c904c82140fc021), (145,0x3c018008003e81c40d005002080f807002d), (387,0x3f81f80f106482640fc021), (1050,0xf707a83bc1da0a2), (1492,0x6a01d00d005c02b81540a004d0248050010007), (1729,0x1f20e106482c01520990440214050018)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b090881d340f9207710294847f423ae07ab038c81d4c0e36099b060081dec18ea0709038381be4214200e9084c8336403d6043903148162c20320e310509846dc0eca0837000a823dc0daa0b4a80f5c456c0ee900e980f58039c0096121103a681f240ee2052908fe8475c0f56071b0384842a40e0e071903a98266c1802077b063a826cc0df2077f0753843040e8200e903fe81fe406fe0f25021c80eec077e11df03ba820a41df60b5d0684835d41cf100e988eb8039c0f56121103a681f240ee20529038d81c2421520ea703a08012c23fa00e903b5839e405be0775077d834241aea04c301df8142c186502df8294810e40c52058b0901830d4186500e980f581d140e0e0709038c81d4c0e36099b060081dec18ea09b3037c81dfc2182005d08eb8039c0f56121103a681f240ee20529085483a9c0e8207f500728012c23fa11f903d481e9c0f3e07a500128368c13c209d304ed82f140102072501c88203415660765007480b7c1ff60e71061381d6205bf0725040681dc40e12077501788469203d700e70025848440e9a07c903b8814a423fa11d703d581c6c0e1210a9038381c640ea6099b060081dec18ea09b3037c82ad4117a111d061b8424c11761099085181ff40e82076b03b28368c01d201eb03ba8342420260d590261839d40afe03bd073e82c1c174d01eb83d581c6c23ae121103a681f240ee2052903848039c21260765061b81dac156a10990854822f406ba07fd038381c640ea6099b060081dec18ea09b3037c8428c0836004b08fe847e40f5207a507fd818a40b160e71090181d64142605f502a181b44175100e9838d81c2421520efb01098448c0ee900e78025848440e9a07c903b8814a40f7e07c308fe847e423ae07a503d081eac0e360709085481c1c0e32075304cd830040ef60c7504d981be42142071f007383fec0c52101903ac8246c1426076502a0821e401d207410079807ac0efe10c1016f822f4083e07f703fe830cc06f2036d01bb843840ed6023906d1815a42236005b039e835841fae0725064d8099c0ee502df838381c240e320753038d8266c1802077b063a826cc0df210a908eb847e42422074d03e481dc40a5200e7002583fec0eb211fd080c81d9401d2074100f581dfc2182071f007981eac0c52091b0509821e40a86054103df81f0c0f5207a703cf81e940f4210a103a2830e400ba01af006a80b7c0f66034d0905815640ebe0ec700b48062c19fa0da100d340d360e0e0709038c81d4c0e36099b060081dec18ea09b3037c81dfc218207f5038f814a42152076b0012836ac1b460e8c816fc1d1413360c0103bd81c240e0e06f9085081c6c0ea60719063f84384025200a102ab80344004a076a80f5c1c7c0f4a07ab038d81c2421320cd907be8055c0022111903a2403a60f5611fd090881d340f92077100258039c0c52091b0509821e40a860541080c81d941ff60759038f814a40f7e07c308fc8475c0f5207a703d281e840e36070908548266c1802077b038381be42142071906fe844740b92042d041f81d141c6210b308708039406b2036102238426419b20ed704038391402ae076b06a281c9422320fa500ed8084c181a040500f58218c03ee103305e84039e0e3e004b090881d340f9207710294847f423f211d703cf81eac0e360709085481c1c0e32075304cd830040ef60c7504d981be40eea115b077d8040c213210a301a681d141872005d00f880c04035e00d5016f837f41c960e8d007482e9c05ee00e7067e82b141bbd00e983a283bec0096121103a681f240ee2052903df81f0c23fa07ab038d81c242152099b060081dec0e0e06f9085081c640c660135073a8246c1bae0a1306718032c17a60cfd041f803a40eb102df838381c240e320753038d8266c1802077b063a826cc0df2004b03ba8456c2146121103a681c7c23f2034d03a2830e4060202df084c8040c0f92077102948475c0f4e07a503d5842a421420741022083284234a0fe301ae804dc1f46076481a6c1c1c0e12071903a981c6c13360c0103bd831d4136606f9002581dd422b610a3084c848440e9a071f008183bec0f9207710294847f423f211d703d381e940f5610a906c7822f4223a076503fb81fec0ffa035d01a981d0405860d81068481c941ab204c3044d80bc4174e0923002d81cf41ac20849063982e24068b05570183c153c212d02f18319839d412360a13042a8166c10f202e786d28441205bf0707038481c640ea6071b04cd830040ef60c7504d981be40096077508ad8428c2132121103a681c7c02060efb03e481dc40a5211fd08fc8475c0f3e07ab085481d1418720301016f81d0408820ca108d28342418660fc103fe818cc1d1a0da308b781daa05bf0707038481c640ea6071b04cd830040ef60c7504d981be40096077508ad8428c2422074d038f847e40e8a0c39006a806bc03e2005d084c8040c1df607c903b8814a40f7e07c308fe8475c0f3e07ab0854842841bfa0359072580e641d1a0f0f03ac8039c0c660135073a8246c14260ce3006582f4c19fa083f0074c21e40eca02f106ef8438422de049108f14039e0eb2121103a681e7c0e3e0707038481c640ea6071b04cd830040ef60c7504d981be40096077508ad8428c23f207c903b88392c1d1a11d70854814a40f560dfd061c806bc21320efb03df81f0c23fa07a903d08428419da0ba703b5833f4107e050b073b8153c0986075f07ec8124409160d8d03b283a2c21c1004b890881d340f9207710294847e423ae07a703d281eac0e360709085481ddc01d21099066c8039c0e3e030703b980d2400960775077d83ae422ea07410715844741bc2074505d7825841bb6073d018b800fc1d9a02de8025c48440e9a0777018381dcc069200e7038f803a419b20709038d842640f9207710294847e423ae07a903d381e940f5610a907be81d1400960741008f801141f5a0f49014e81cf41d9a0a89016fc1d6401370f8903924012e2422074d007381c7c0f560709038d803a4213211d703e48012c0ee1) (ReplayFast.packedGroup 2 0x2df88f383c940a9a08cb08f4403a601d200e70025848440e9a07c903b8814a423fa11d703d581c6c0e1210a9038381c640ea6099b060081dec18ea09b3037c8428408720ffb03148162c20320e31061981d6412360a1308db81d9423da054300a58426421460d8303fd8477c19fa0851042c8212c078a072503b981cf400ce0fb508b1403a601ce))
def a1 : List (Nat × Nat) := [(37,0x1fc0fc06482640fc021), (77,0xfe066832415e0a0044021c0fc02c), (115,0x1fc0c905402640fc021), (116,0x1fc0f906482640fc021), (245,0x3f81fa0f8064826410e07e), (367,0x7f03f41d00e106c03501a00cc064831c18a0a004c825010c08503f0180090018), (371,0x3b01c20df06e83681920b005682901320920460214058018), (376,0x1fc0fd07083401920ad052028013209204602141020790300104058018), (387,0x3841be0d705d0278138092), (418,0x1c20df06b82e8138092)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e703ac838e409220afb07318106e156e0724816fc012c0e1a0707038481c640ea6071b04cd830040ef60c7504d981be40efe10c103e381dc4047a051d03b58006c0a4e0775029581f140e9a087303d5829bc0eca063103de81f04215210a1042b80d84077a0741016f8001c05860b23063f807bc0f7601db06cd807a403ce0759055c8150c0fc20491040782a6c0b2a04dd02ba80f1609c20f0c81dec215c14bd02df838681c1c0e12071903a981c6c13360c0103bd831d4136606f903bf843040ed6001b03ba81d04164600b9017f80b7a06c3004b038681f1c0ee2052703e281d340f520bfb025d8162418ed02df83ba81d04058600fd000381d3410ae0631016f8294c14520725068b80e44007a0b78816fc1dd40e8202c3007e8001c0e8a0de105e683e640e4a0d9503b9408f60e0e0709038c81d4c0e36099b060081dec18ea09b3037c81dfc2182004b038681f140e9a07c703b8821cc0f560a6f03b2818c421520a99047281d64047a02df03ba8087406c20857086781084082a043503a081d14000e0019051d807bc1b7e03b982488052c09790361802581c340f8e0771043981f140e9a063103d5815cc047a036d053781d9405be0775010e815c410f20541054c81d640e0e0709038c81d4c0e36099b060081dec18ea09b3037c81dfc218207bd03e081ea40f3e071f01dc80d84218603bb085a8006c0aae076a81b0c1c7c0f56004b038681f1c0ee2087303e281d340c62057102b981e9c0f4a071b0384842a40e7a036107318216c1be60b6f05a38138c113a0c0481ddc1c34043a074d038482134215a10c305928113c08a607410392829f40586003d005c82a4207730707038481c640ea6071b04cd830040ef60c7504d981be40efe10c103fa81d340c62070d00428073401d2076b000d82b8414fa073d03a08112c2185036d838381c240e320753038d8266c1802077b063a826cc0df2077f086081fd410e610a9067e812fc092a049b024e831ca05bf023d002581c340f8e0771043981f140e9a063103d5815cc0ae2087902a082a640eb20707038481c640ea6071b04cd830040ef60c7504d981be40efe10c103fa829bc0eca07bd03e081ea40f4e079f03d28441c0e3e02df08f280db4039a00e903b58006c15c209db039e801740771036d838f821e40a820707038481c640ea6071b04cd830040ef60c7504d981be40efe10c103fa81d340e1a036d03a28006400ba00eb04e78276400fe00e903b58085414da0a3b03a08002c0896042502e483ff206db071f02a081d340c62070908558105c21960add0796811f40e82073d03928413c01fa0c52816fc012c0e1a07c703b881f140e12074d088381c7c0f5608730318815c40e0e071903a981c6c13360c0103bd831d4136606f903bf843040f4e07a5016f80d8415a6036c81dcc2b740e8902df802581c340f8e077103e281c240e9a1107038f808f40f5608730318815c40ae608e5054c81c1c0e320753038d8266c1802077b063a826cc0df2077f086081fd414de076503d381e7c21520085016f83134219e0741007d8105c0e8a0019053683ab40ed60cfd058540b7e035e0759002581c340f8a074d040d8216c10a6084d03b981c940e7a116300a584732047b004b038681f1c0ee207c503a6821cc1532075903d5818c40ae20573047281c1c0e12071903a981c6c13360c0103bd831d4136606f903bf843040f5207a703d282fec05be078f067e8039c0ffe049101dc81dcc18ee058b011e806bc23ba0aad042981c920773004b038681f1c0ee20707038481c640ea6071b04cd830040ef60c7504d981be40efe10c1043981f140e9a063103d5815cc05be00e703fc812440ffe078f05fd815c410f20541054c81d6411ca07f503d481e9c0f4a07a108548216c0b120829011e82104035e10b508ee8419c21860cd701dac13a41ec902df85fd8012c0e1a07c703b8821cc0f8a074d031881eac0ae60571043c8150415320759047281c1c0e12071903a981c6c13360c0103bd831d4136606f903bf8430414de076503de81f040f5207a703cf81e940f4210a1016f81dac0aae05550074842d421c2075f00ec807342186018b039e8069c02960361042b846e406f30589063840d860e3e005b011e40b7e17f60707038481c640ea6071b04cd830040ef60c7504d981be40efe10c1002581c340f8a074d03e381dc410e607ab053781d940f4a02df01b08162c0e3e005d002d80db60e8a0add039e40d860e1a0215000d81dc40e9a063102b881c240eea0361038f8017400b6010903a281cf42196084d03a08294c14fa0c49039240d860eea074d03b881c340e120857086781084082a034d83a0830940e8902df802581c340f8a074d03e381dc410e607ab053781d94042a0707038481c640ea6071b04cd830040ef60c7504d981be40efe10c1000d82fec153207590318815c40fea07a903d381e7c0f4a09e104ed808f410ae11b902c48309c18e1023d83a6818c40e12071f056982bfc0e8a10cb03a0403a613360c0103bd81c240e0e06f9085081c6c0e32055702ac8155421c20bd903af4039e10e6071b0384842a419fa11d08025c1ea40f4e079f03d581c6c0e1210a9038381c640ea6099b060081dec18ea09b3037c8428423ae11f908fe848440e9a07c903e181efc0ee2052900258039c01d2077500f583bec213210a3075381d0401ea0d09016f815fc0b120773073a82e9c234a030b018980c44062a0317014880d3406b607f703fe80d7406a60765026180b0c06c20b67045d80ee40e8a082905c0813941bb2075f011e8438c038e07e1058640d860e0e0709038c81d4c0e36099b060081dec18ea09b3037c8428c0a5210a908508477c107e050b03b5831cc1b46055d02a88081c03b610e081a6c16240ee60529038d81c242152037f0792822f4076a083f0787835740eb2054f06ee809a41aed02df807481dd41df6004b08eb8039c0f56121103a681f240ee20529038d81c24215201eb084c83a9c0e820d0908fe847c4097a04bf03fe8121405bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x99b060081dec18ea09b3037c81dfc2182051d03b58006c0f8a074d043981eac14de0765031881d641c720ff5073180eec19f10441802581c340f8a074d03e381dc410e607ab053781d94047a051d03b58076c05be071f038381c240e320753038d8266c1802077b063a826cc0df2077f08608006c0a4e077502958001c05860b230042807bc1b36) (ReplayFast.packedGroup 0 0x223c1c340f8e0771011e8149c0eea02df038f804240e0e0709038c81d4c0e36))))
def a2 : List (Nat × Nat) := [(37,0xfe06482640fc021), (115,0xfe070837c1b00c906201f808e007), (116,0x29c0fe070837c1b40d704e01f80a004d023007803800e), (286,0x3f81fa0d806482140fc021), (367,0x3f81fa0c905482140fc021), (422,0x3f81f00b605a02600fc079034015c0aa019), (432,0x3f81d20d906482a40fc021), (438,0xfe07403841be0d806482140fc047), (444,0x3f81f00e906482c01520680300140090040), (474,0x1de0df057027811e086), (476,0xe806c0340192088042815409a045), (477,0x2000fe07e836815e0a004e02600fc07902a8100052016), (478,0x1fa0e106082d4152040), (482,0x1d40df06d032c11e04a), (525,0x12807f02b015007e03400d4052019), (544,0x7f03f419208503f016c06a021), (547,0x4a01fc0fd06d032416a09804281f8098021)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a903d281e8413360c0103bd81c1c0df210a103a981c6402ae00af0027801540e4a044f0529823e408f60745083f8129c154601ef00fb82c8c2086019f04a381dac0b4a051d024c82f440ae60a2504308155c08dd04a7802581c340f8a074d01048215c0f8e0771031881eac077a07410102833640e320753038d81c240e0e06f908508266c1802077b03d081e940f8207bd0439829bc0eca000308dc81dd4043a00fd0161802bc009e07250227811ec20fe0a53084c842a4045a02230472815d418fe0361042181ee423de044781cf811ba015f015705948271c015e0c208162c012c0e1a07c503a681f1c0ee2087303d5829bc0eca020901de81d04237207750161803f4043a0205066c8000c0f7a07c103d281e8413360c0103bd81c240e0e06f9085081c6c0ea60719002280b1402ae0d0b05948271c015f0223005780eee0fae0c7e8162c012c0e1a07c503e381dc40e9a020901de81d04040a0cd90022846e40eea0857043981eac14de0765031881c6c0e120759029e830bc0aea051d01b081dac05be0251061281d1414a602c5039240b7e1c8e07728162c215c213203a3020a828a4121a0a31084f8114408c20b7d07918425c047b087f04b6408260096070d03e281d340f8e0771043981eac14de076501028336400060709038d842640c6207a903d38266c0ea606f9038381c640e3e02c503ac814f4142a077500848082410b60853024a8398c0e4a0bff001f83e920413071f002581c340f8e077103e281d340c6207ab016281d640a7a0a1503ba80424185e051d03b5814ac10e60575011e8112c14de076501028336400060709038d8426421520b250514841fc0e8a0de1000f8410c221200d30104830b41b760059079481cf40ebe0ebd01218127c1c1102c5816f8012c0e1a07c503a6808f40896071f03e381dc410e607ab053781d94040a0cd9000181c240e361099031881e9c0f4a07a108548055c0776077500848129c10b60b25051480b140a3a049906f983e941c8a004d022381c92058b0745083f8216c0e1a0775008481d94043a0cd900ab8000c0e12076b06f08007c20860bc10069807bc05fe09b90392830b41fba004d048c82cdc0b360059017c8204417a2073d01628118c1e8504a7838f8012c0e1a03bb03ba804240f8a074d03e381dc410e607ab053781d94043a0205066c8055c05be023d02258000c0e12071b084c818c40f5207a703d2812541cc60fa50722801340e4a0853056d82c940e8a107f022381474094e076b06f08007c208611090737802141da6073c8223c15cc0ae2084302a0842cc1206040384308217c17a20609020140eee047a071f002581c340f8a074d03e381dc410e607ab053781d94040a0cd90001818c40f4e0709029382854189a042508658216c10a6074503b981c9401d6101d072240b7e047a071f0102833640096070d03e281d340f8e0771043981eac14de076503d481e940f4202df0293841ac189a08e503ac8216c10a6015703b981c9423120aac816fc1c7c0096070d007b8081419b2004503e281d34047a044b03e381dc410e607ab053781d9400060709038d842640c6207a903d381e940f420775016f8216c11ba0a2901fd81d140776044707d683f9404b211a705f581dac0eb20fb905364111e040a0cd9002581c340f8a074d03e381dc410e607ab053781d940f4a0085069b829b40eb2076b0220c1474185d03bb838f83364008a06dd012883e0400f20d3703ac40b7e0e3e0cd9002280eec0ee5023d838f8081419b2004b038681f140e9a07c703b8821cc0f560a6f03b281ea40f4a07a103a08011401ee023d042d8214c0ee60725016f80eee092a0c9f04ba40b7e0096070d03e281d340f8e0771043981eac14de0765010283364000607a903d281c1c0e12071903a981c6c13360c0103bd831d4136606f90293841ac11ca0759013384672047b071f0102833640e820045002581c340f8a074d03e381dc410e607ab053781d940006063103de81f040f52079f03d281e840e3607090854808f40eea052705ed841ac142a10cf03ac8150410f2041700ab83ee40e8a111904df829b417f6076b06c9803a2047b071f002581c340e8200f7010283364008a07c503a681f1c0ee2087303d5829bc0eca0003031881e9c0f4a07a1010e80b0c047a045305798149c20d608e5068581d62047b0741016181c7c19b2004505cb83b0c02ae0bfb073180944041f0beb03ac408160096070d03e281d340f8e0771043981eac14de0765031881ef40f8207a903d381e7c0f4a0707038481c640ea6071b04cd830040ef60c7504d981be42142077f0860808f40a56051d029381dac0eea001b016f81c7c02120205063f8083c0e820007016182c8c010a00b901dd82bcc089e11f3068b40eee0e3e085b0429821341cc60d4e8107c1dd40e1a071f008481c1c0e12071903a981c6c13360c0103bd831d4136606f903bf843040ed6001b03fa81dc40e9a063102258083c0a660b1b03af805940776085b04268398c0e7a005b074e40eee0e9a0b250514841fc0e8a005d07194083e0e9a044b03dc81c7c0e1a0707038481c640ea6071b04cd830040ef60c7504d981be40efe10c103b58006c0eea07710318813a40a160e2f02a1820ac10b60e4101dd82c94093a073d083f8036417410205802581c340f8e0771011e8149c0eea02df038f804240e0e0709038c81d4c0e36099b060081dec18ea09b3037c81dfc2182051d03b58006c0a5607f503e281d3410e607ab053781d940c6207a903d381e7c0f4a10a903dd8076c088207410225813a41476000b02858150c10b60e410866812740e8a0de100da80354041e09d708a280814088e0b6d0630847d4116607dd0787815360922111682a1c1dd40e1a071f00848006c0ee60f93024a4142e0e9a0709002e8016c0e8a073d04268433209d3071f008481d34010a00d3024e8216c109a0e63067c412760212074d038482c94219a049b883f81d141bc20e3a824ac1dd40e9a0e63063b4111e0882074103dd8012c088d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x87303e281d340f56071b0384842a414de063103b28081421320209042b846e4077a077503a0803f4058a02c303ac830bc05be051d01b081dac1fda07450274c378414da04a7817f83e620587004b038681f140e9a07c703b8821cc0f560a6f03b280824077a074108dc81dd4058600fd010e8215c040a0cd9000181c240e361099031881ef40f82) (ReplayFast.packedGroup 1 0x58707190290814740ed60de105368007c017200d300f78298c18fe01170050802c4019a0209883f82c92040b004b038681f1c0ee2))))
def a3 : List (Nat × Nat) := [(87,0x6ee2be83501680a204201d00b00550268108070035012008803c01c00a0030010005), (258,0xfe07e83240fc021), (260,0x4001820b5058028008003f), (263,0xfe07e83c41d00e105801f80e004c), (286,0x3b01be0dc06d833418804c), (353,0x37715f42000fe07083641920c105b02c01440a004c01f80fa07903a01600aa04202000e006e03500f0070032014), (477,0xddc57d051016808403d019808803c01c), (513,0x3f41ba0bf05e02ec16a0ad052025006802c), (544,0x3f41c20d70668324182060), (547,0xfe05f82e816c0a9053827810e03e), (586,0xfe07c03c015007e0300140090040), (589,0x9b03f81ac0c105f82d80fc07901c00a4032007), (590,0x26c10007f03681ac0b505802800fc07902000a4032007), (595,0x11907c01e40ec07102a80e006a019), (628,0xfe07c035816c09803c81c40ae05501c00dc06a019), (645,0x2000fe06d02d414007e02000a404e007), (678,0x2980ed066032418a08502e014009a02d)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb783ac8120c0096070d03e381dc40a7200a503a0821cc0f8a074d03de81f040f56071b0384842a413360c0103bd81c1c0df210a1038c8214c102a08f10783832cc09ba084102708166421c210c903af402960eb2020503bb8012c0e1a07c703b8821cc0f8a074d03d481e9c0f5600a503b2814e40a42048308a583e3c0c72063f03b981dd401fa02bd005b831dc044202f5018b841341f3a04db040a81c92016f071b0384842a417f6024f0470402960eb2020503bb8012c0e1a07c703b8821cc0f8a074d03d381e940e36070908548001c0172071f005281dd40a4e00b705fd8475401ee085b042981dcc0e4a0255001e8049404ca04bd02428417419b100f7805b82fec0096070d03e381dc4040a077703d581f140e9a00a503ba818e40a4e105b057b828540e3e00f70003821cc0f4a071b03848433c084a03df012a83ec40ee604cf87d981c9207bf10a9025e812fc090a04cf067084262016f004b038681f1c0ee207c503a6802940eea063903d5828540a7e0527043982f6c10f2071f007b808140eee02cb000381e940e36070908548474c219e0425020b83a84239e0745039281dcc11e210b9023d8430c20fe073d056180164010a009f05368257c0ed6120b03af402960096070d038f803dc000e020503bb81f1c0ee2087303e281d340f4e07a503d081eac0e360709085481c1c0e32075304cd830040ef60c7504d981be4043a00a508e9802dc0a4e063908678105c0be60745058f843c4218207f507db839ca016f00a5002581c34043a071f007b808140eee02cb03d381e940e0e0709038c81d4c0e36099b060081dec18ea09b3037c802dc22ea0343058b84304024f0923017f81e2c164500b7802581c340e3e00f703e281d34040a077700528474c043a02cb000381f1c0ee2087303d381e940f560707038481c640ea6071b04cd830040ef60c7504d981be40ee6063d005b842642146080f054d82c7c0e8a0a29009381dac00360a3b004280a6c12e20079063481c941ebe073d0907807a6167603de8093c012c0e1a07c703b881f140e9a063d038f821cc0f56071b0384842a40a3a10c702218473a016f004b038681c7c01ee07c503a6808140eee00a508e9808740596000703e381dc410e607bd03e081e9c0f4a07a103d581c6c0e1210a9038381c640ea6099b060081dec18ea09b3037c81e040fea10c1002282b8c1ce603010047802ec193e0487005b848040a3a08da805bc1c7c008a074d04cd830040ef60709038381be42142071b03a981c64145201270761802dc089210cd039281eec18b200c183ec831fa014b004b0386808740e3e00f7010281ddc0596000703e381dc410e607c503a681e9c0f4a07a103d581c6c0e1210a9038381c640ea6099b060081dec18ea09b3037c82fec1cc60251042d818f40b7a059d05a38167c0b7e0725001e8049411820edd00468023c017a0b250591801fc016e078b00528030421e210c103a281fd4128e0dbb02088117c20ba0f29020683014113e0df6805cc1d640096070d03e381dc410e607c503a681c1c0e12071903a981c6c13360c0103bd831d4136606f908dc81dd401fa00b9031e81dcc03d2074502a082fec049e054308d3813a40ed50541802581c340f8e077103e281d340172063d03b9818fc2372077503ac808140eee07a903d581c6c0e1210a9053481504062e1099058a83e74182a120482aac1d140096070d03e381f1423720775000381dc410e6074d03d281e840e360709085481c1c0e32075304cd830040ef60c7504d981be417f60d7101278150c0f0207f504048469c21820df703b58015413720a6c82a1c03f4043a000708548426421460d65000c83784094e0a3a80f4c012c0e1a07c703b881f140e9a00b9031e81dcc0c7e11b903ba8215c0eb2020503bb821cc0f5207a503d081c6c0e1210a9020a807a42132048504078150417f60d710127846cc128a03ff06b280e3c097a07250451815bc04ca0c73066781374098b04c502d4415060eb2080f02428012c0e1a07c703b881f140e9a00b9031e81dcc0c7e11b903ba8215c000e020503bb81ea40f4e071b0384842a414d20317082683e74199e10030392814fc13160f13059540ffe17f601ef812880f0a03d3074d020a81dcc0eea0857038381c240e320753038d8266c1802077b063a826cc0df2078101d1843041a4e01e905fd809441fd901e983fa8001c14d20c7705ff826ea0173004b038681f1c0f8a11b903ba803f40e9a0857010281ddc0596000703ac81dc410e6079f03d281e840f56071b0384842a40e0e071903a98266c1802077b063a826cc0df201e9020a828a4158210cf023c8049c0e7a0521028e80d840ed600b900f783d640aea053d03c081fd4074610c106938427c07fe0b28829ec4264090a080f054d8137409c210e4805cc215c14520127020a803f4043a00070854830040ef60c7504d98121c0a7a109908518006c147600b902a08019c139e016b05ca4150607861133084f80e441279053d82438215c14520415085480e8c17fe109f026080ffc10060dcd0299c20a4058b081304c1407be0e1a021d000381c1c0e12071903a981c6c13360c0103bd831d4136606f906df807bc1646001b0878843040fea03a306938412203d3004b038681f1c0f8a11b903ba808740e9a0857010281ddc0596000703b8821cc0f7a07c103d481e7c0f4a07a103d581c6c0e1210a9038381c640ea6099b060081dec18ea09b3037c842840e8a02c302b9815c415ee105b043c814fc058a076b09058155c0ab2075f08708425c03d20b23000c843c4218207f5024c80b7c18420055002781c9422060815054783b5205bf048705ff8130a03d301cb00f78078c03d2048703f38071c21c60dc08162c012c0e1a0775010e808140eee02cb000381f1c0ee20873038d81c2421520a6d0612807bc17f611d500f140b0e0e8a004b038681f1c0f8a11b903ba803f4043a074d042b808140eee02cb000381dc40f7a07c103d58266c1802077b038481c1c0df210a1038d81d4c0585) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7710439808140eca053903d583b840f8a074d07c7802940e820483045f821f4016e077703928099409b6080f084c82064103e07a907ce80ab40536022101a181e7c111a05d5087f8437c09f2016d040481dac06d20e6b08218090c0e7a074505eb8117c1a3904db843e8120c196604dd0453816a4110e088d087f8137c0a0200b9878681b9c1e15) (ReplayFast.packedGroup 1 0x274c120c0e360709087f8437c02da080903b5839ac180d04df83af81c240e360759002581c340f8e))))
def a4 : List (Nat × Nat) := [(82,0x1fc0c903f013006a021), (91,0xfe06f83681aa0c905681f8098021), (92,0xf207503681ac0d3067032c192049), (96,0xddc57d0510168084033015808803c01c), (123,0xfe06683241600a803f015406a021), (147,0x17907c02a013008003c81d00d005802a80e006a0300148064010007), (244,0x4001e20ec05802bc15a0a404782300e002c), (247,0xe805c02c01520a604401e40e2069), (353,0x2000fe06c832416c0a903f015406a021), (354,0x8003f019a0c105c02d01600ac050023408003c), (367,0xed40d806803341920c6044021c0aa045021008802400a), (495,0x3a01ba0d806803341920b00510280124048), (511,0x1fc0b805802a414c08803f01e40e2069), (610,0xfc07803b41c80cf066832c15806c), (615,0x8003f81e20e806681f80e002c), (621,0xfc078037c1b80d806a834c1a00cd06482b014409204601b0098049), (623,0x1fc0ed072836019c0c903f01e40e206802a0130092021), (628,0xfe07803b81d00df06c03541a00ce06683241600aa047021c10007e03881a009e049), (665,0x2000fc06803341820b805a02c01580a0047022008003c), (670,0x1be0dc06803341920bf05802b81440a0049021809800e), (682,0xfe06683241700b6054829c0fc071034815406a021)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x215023e8076c08b60745000f828ec040e0003085284304090a0da2804bc02940e82020503bb8012c0e1a07c503a681f1c0ee207a9038d81c2421520775005b814840eca009701a18027418ee04cd025d80c5c150a0a8105328043c0e8a116b038f40276012e004b038681f1c0ee200b7029081d940a3a052b03ba802940e820759010281ddc10e607c503a681ef40f8207a703cf81e940f4207ab04cd830040ef60709038381be42142071b03a981c6410b6063d08d882c9407560a85083f815d41086041903dd82c6c0aa60c7f03af80b7c14520adb022f8308c0e4a073d004380c0a012f004b038681f1c0ee200b7028e81dac0a420765029581dd4014a074103ac808140eee087303e281d340f7a07c103d481e9c0f3e07a503d081eac0e0e0709038c81d4c0e36099b060081dec18ea09b3037c842840ee6085b031e846c4164a107f01d5815d41086041903dd82c6c0aa60c7f03af80b7c14520adb022f8308c0e4a073d029e8021c0f0210c1000180c0c12c2030501408025c013a01d1026dc25241475030583928012c0e1a07c703b881f140e9a0773031e8216c040a0777043981e9c0f420707038481c640ea6071b04cd830040ef60c7504d981be41e560fdf02c48022c0e3e008f086b40c0e0606030500458025c05020fde8241c377c062b0bc9082140b7e0ed60775038681c1c0e12071903a981c6c13360c0103bd831d4136606f903a28378412c202ff018a8410c154e02de820cc1dac0eea074d038681c1c0e12071903a981c6c13360c0103bd831d4136606f90866842740e8a0de1023b825840842071f08a384524218103ab83a682c9420fe076b03ba81c340e0e0709038c81d4c0e36099b060081dec18ea09b3037c814c40a7e10cd085681d141bc2073d04b080bfc06121043057580b7e000610c0805bc1dd4014a074103ac808140eee004b038681f1c0ee2087303e281d340f8207a703cf81e940f56071b0384842a413360999038381be421420753038c802dc0ee6085b031e83e3c12a20af7086782c940a62053f03b2810840822107f0421842b4043a02bb038f81d1408de073d002c82eb4175e07b9004f80a741bc202d906b58025416a6120b03af80a041e5605c102c0815e4241e059302cf813540e4a09af0414826b41eca0041024c80b7c13f900b783ba802940e820759010281ddc0096070d03e281d340f8e077103d481eac09b600b7063b818f423620af700c8c2a140ec900b783ba8136c040a077701a1802940e820759002581c340f8e0771043981f140e9a07a903d581c6c0e1210a9005b80eac15020a49053281d14083211b1038f8215c21d604b50241815dc0ab6055100c8842741282083304a58137609c204dc8241c1ddc17660531029f8120a09b700a503a081d640096070d03e381dc410e607c503a681e940f560709018080c5c099a085b031e83e3c219e0b250298814fc08420411085681c7c0e8a0bad039e41336014a074103ac808140eee004b038681f140e9a07a903d381eac0e360709085484134162a0f9d03928214c11e20449060a81332075700b7010281ddc0eea0343005281d040eb2004b038681f1c0ee2087303e281d340f5207a703d581c6c0e1210a903af80eac12a2057705d9814c40a7e0483018b832bc209a0f9d039e81c94109a044907c48133616ea10988241c1dd40eee02bb01a181d3415020a490532806440e8a0419038f8118410ae047f058e8308c0e4a026504b483e720757075f005b8012c0e1a07750110808140eee0343005281d040eb207c703b8821cc0f8a074d03d481e7c0f4a07ab038d81c242152048303b58090c02be03ab05408292414ca0a8303a2810642362071f07ae8380c10ae073d0511830c408be039d053a40eae0ebe076b00af81c3404420707038481c640ea6071b04cd830040ef60c7504d981be4061a0311018a805fc12520bff039e8426421460bed0407833bc0f160aa704a681d141e220f5d020880eac12f1048383af81dd4040a0777005b80aec0096070d011080d0c014a074103ac81f140e9a07c703b881ef40f8207a903cf81eac13360c0103bd81c240e0e06f9085081c6c0e32054f02ab81564215e048305d9815b40a72053f0861843840322073d018980c4404f2092900e1805bc23c10483805b8012c0e1a07750110808140eee0343005281d040eb207c703b8821cc0f8a074d03d581c6c0e1210a907c78120c062e0a810524829941506019103a2810640e3e0f5d05548250410660857084c820a408fe0801057c810361e82040c8241c08140eee034303ac8012c0e1a07c503a681ea40f4e07ab038d81c242152104d07ce832bc199e0725039e83b3c2131019183ba81d340e120a810524829940e8a0419038f8215c216100b7810281ddc0eea0343005281d040eb2004b038681f1c0ee2087303e281d340f7a07c103d481e7c0f56099b060081dec0e120707037c842840e36071903b2814e409060ee107c7822fc10fa00b70392809941f3a031701568136c103e080f040984264099a096d027481d7c0a86076b024c8155c0ab210df028184384032210c900e18221404f20a7b039e4150e0ebe0775053f8090c02be074505eb839ac0a83027b0280c386c0e7904e983ba81d340ee2070907758156c0ed60a7f03a28137e082210b08266c1c240e360759002581c340f8e07710439808140eca053903d583b840f8a074d07c7802940e820483045f821f4016e077703928099409b6080f084c8204c0f7a07c104cd830040ef60707037c842840e3204cd026f8124c1dd6055b087f81dac21c2102500ef816a411160f0a826fc1c240e360759002581c340f8e07710439808140eca053903d583b840f8a074d07c7802940e820483045f821f4016e077703928099409b6080f084c82064103e077503d483e740542031701a1842a40ebe04df02d482224114a08a902748163c09520421028081dac215e0503023f829ec1e2a107f039e8282c12bd050183af81dd414fe015f03a2839ac146a073c8274c13a40ebd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1650885402760096070d03e281d340e1207ab03e381dc4012e0527043982f6c014a07410212818e4142a10d9042981c9410b6077303ac814c4218a073d05f381d940a7e1107038f808140eee07bd03e081c6c21520707038c81d4c13360c0103bd831d4136606f908508435c010a020b014e82c5404f2075f09058156c0aba10d103b58427421c2) (ReplayFast.packedGroup 0 0x2de0ed6055f03af809e4052e02ad014f824a42116))))
def a5 : List (Nat × Nat) := [(75,0x3f81f00c903f01a0098021), (78,0x3f819207e0340130070021), (91,0xad00fe07803841be0d606702b013e07e03e81c40d806802800f006002f01680a404200a), (200,0x5e01fc0f806a01f80fa07903881a0070019), (385,0x17908003c41a00b005702b00fa04f01f00f006002f01680a801c00c), (394,0x7c02600fa07903b01a00b005701c00dc032014), (518,0xf605f82e016e0b505802a414c09604a822006c028), (524,0x10007f03e01b40d605a82c014009e04c01f80fa06802c0100070008), (577,0xfe07c035813007d03c81a00b005701c00dc032014), (621,0x29c11806702600ee06e02c015c0a004f01c006402800e), (622,0xdf06e034019e0cd062023c11804c), (623,0x1b40c105b82d41600a004f0270124040), (640,0x3f81dc0c105b821c0fc02e), (672,0xfe06082dc10e07e03881bc09e02e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70d038381c240e320753038d8266c1802077b063a826cc0df2028b013c81cf4215a10a7041c81d941c1e0a69010e8428c05fe00190591402de068602bd03d481e7c0f4207ab00e080cb403b202ad01908311c022e024f063f80f7c1f3500a5802581c340f8a074d038f81eac10ae07c7038481dc40c7a0873004b81dac0a3a10cf021081d04040a07770039840ec20ca120b02c483ddc0f5207a5038d842a40b7e05bd04528135c1c3203c704498169c070e0389066c83fac00021068804bc1c7c0b12004b038681f1c0ee207c503a6818f410ae0073010281ddc10e607a903cf81eac0e36070908548025c0a3a120b04a881d7c0ab2050d025f82dec222a06e900af816fc238a06ed06cb4025e0e120707037c842840e320753038d8266c1802077b063a8012c0e1a07c703e281c7c237207750804816240ee2074d031e8215c040a0777043981eac2152009700528426419b20fed03a2803bc09060001000181d040eca042102908433a014b0097038481c1c0df210a1038c81d4c0e36099b060081dec18ea004b038681f1c0f8a071f08dc81dd42012074d083f816240ee2063d010281ddc0f5609b303bf83ffc21820741000d803f4014a074506f08309412c2076501848452c15d610a7039e402960e3e0589002581c340f8a074d07ff81d040f8e0771031e846e40eea08570039808140eee087303d381eac0e36070908548103c16f20a2906af8433c07220c2303928148412fa0765004682c8a012f071f02c48012c0e1a07c703b881f140e9a063d042b801cc040a0777043981e9c0f3e07a503d581c6c0e1210a9038381c640ea6099b060081dec18ea09b3037c8025c0efe07f508608006c016e072500528103c16f20a290867829ac23ee0391056c847d413bd00a5810281ddc0e3e0589002581c340f8a074d004b83ffc0e8200b70392804940f8e11b903ba80af401fa0707038481c640ea6071b04cd830040ef60c7504d981be40efe10c1000d81fd421421009083f801cc0ee2087303de81f040f4e10a903a283784014a039103ff825f423ea00d70106833bc040600cd03f18337a014b107f02c480292016f004b038681f1c0f8a071f08dc81dd4040a077702c481d34012e0fff03a080af401fa0707038481c640ea6071b04cd830040ef60c7504d981be40efe10c103fa842842012107f03b8842a41abe038703a283784014b100d0793830b416d20309079580a3c05f50097838481c1c0df210a1038c81d4c0e36099b060081dec18ea004b038681f1c0f8a071f08dc81dd42012074d083f81dc40c7a087300398215c040a077702c483ddc0f7a07c103d481e8421521099066c83fb40e8a0de100778007c2212009703a080af4000210430069806b405fe0c2d006680bec1ea200a1012e83ca4078e0c7f02de81d7c1126018b01128320c0b3a01a2804bc012c0e1a07c703e281c7c23720775038d81c242152058903a68215c1fda0745007781dc40c7a0073010281ddc0f4e07ab021083cec08ee0b0306f681c9418460c2d006b8421200e7020503bb8012c0e1a07c703b8821cc0f8a074d03d381e840f56071b0384842a4014a0741004b82fec00e6085b031e82c9420fe020b08dc810841e7607750867811dc016e072508d88147418460b0304bf843ac21d20c5d03b580e34141a074500448035c1859020b805281d040f56004b038681f140e9a0073042d81f1c0ee2063d05928025c17f60759043981e7c0f4a07a1038d81c242152071903a98266c1802077b063a81c1c0df210a1038f802dc084a041103ba81d1404a2025902df83ecc0e4a01db084c83364234e003f03b58402404160dd5026081d94090e000304dc8410a0417004b038681f140e9a00a503a0802dc08220745038d81f1c0ee20873004b810940eea025905fd81c24215207ab03cf81d6400e6085b031e82c9404a205bf00ed84264234e076b000f81c1c0df210a1038c81d4c13360c0103bd831d420120de1045982d1c113a049f04018124c180a082903af8118c08ba05b3040981354212e0b1302a9815d203b707f5024282a6c098203eb027384392016f004b038681f1c0ee207c503a6801cc0c7a085b004b82fec0eb2087303d581c6c0e1210a9038381c640ea6099b060081dec18ea09b3037c8433c0a4e07750128809640b7e00b7085281fd4090a080f054d813041ff20b3f027383d92016f004b038681f140e9a0073042d81f1c0ee2063d004b82fec10e607ab03848433c0a4e07750128816fc040a0777005281d0408ee0449039283174168e051d03b5814840eca0c23029582c940f4e07a503d081c6c2152077d03bf800fc000610f1004484174011a0deb08218227409260745022f8301200e7009705fd802940e820759010281ddc0096070d03e381dc410e607c503a681e940f4207ab038d81c2421520773003981c7c1cc6025503ba8149c17b60639050a81094123e11d502fa812f4097e10cf02fb82ecc0eca02cd02428214c0a120cd9039281dac007e007780018412200e7007303b98025c17f600a503a081d64040a0777002581c340f8e0771043981f140e9a07a503d081c6c0e1210a9042b846e408420775077680944049e03ff06b8843ac21d2038d084c833641e8a11a7040483d1c0a560de1026081d94090e02bb000182e1200e7009705fd802940e82004b038681f140e9a07c7038d81c242152042700398215c2372007703ba843ac013b00ef03a2401ce014a0741002581c340f8a074d0213800bc0ee6009705fd81d64040a077703e381dc410e607a503d081eac0e360709085481c7c1cc602550075801cc0eea07450293818e4142a091f0620847540bea04bd05d981d940ed602cd02428412419b10097805281d040eb2020503bb8012c0e1a07c703b8821cc0f8a074d03d481e9c0f560707038481c640ea6071b04cd830040ef60c7504d981be4012e052705ed818e4220e0a15021281c7c0a62053f086c8431410b60853039e81dcc0e4a0265004e803ac0e8a10ab082c8308c088610af084e84344016d) (ReplayFast.packedGroup 2 0x12f077702c483ddc2372077503de81f040f5207a703d581c6c0e1210a9038381c640ea6099b060081dec18ea09b3037c84284012e076b028e8482c20ca103b04a88433c0ebe087902ac81084082a074103a280294068600d3005b8438c1b2604bf05bd80a640dd602ab08e24034e0eea))
def a6 : List (Nat × Nat) := [(57,0xfe06481f8098021), (59,0x6a02100e805c02b815408802400c8030010005), (75,0x4001fc0fc07883841a00c906082fc1600a904c01f80c004d02000a0042019), (78,0x1fc0b603f01e4072019), (237,0x7783a01a00cd06482fc1600a0044021409000e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x74d03d081c6c0e1210a90069828ec13960947001f8015c1e2a0725084f8206408920589075b4034e000a06c5002581c340f8e07c508dc81dd4044202590084801cc0d9a02ab018b808140eee0771043981d340f5207a103d581c240006069103c181d940a4210cf031f818f405ea0773015f8098c11f60be3018f8025e195a07248002c01cc040a0777002581c340f8e0771043981f140e9a07a903d381e7c0f4a071b0384842a40e0e071903a98266c1802077b063a826cc0df2071f042b846e40eea009703b983bb404c600d305fd80d8418e202910110812d4055e0317015580aa4041a07410210803bc000a076b053f81d14047202f5015f8082c02fe012506d180da42182100504a7814e41a05020b80a7805bc214a10c103fa80e2c0036020a811cc012c0e1a07c703e281c7c23720775004b81dcc00e6020503bb8098c0f5207a707768034c17f60291018b81d3410ae0c710157803bc000a076b053f81d140442020d03a0810840f3e07a5038d81c2421520707038c81d4c13360c0103bd831d4136606f90014800bc024a014f00b784294218207f501c58082e197609e28092c012c0e1a07c703e281c7c23720775004b81dcc00e6020503bb8098c0f5207a707768034c17f60291018b81d3410ae0c710157803bc000a076b053f81d140442020d03a081084055204b501b081dc410e607a503d081c6c0e1210a9038381c640ea6099b060081dec18ea09b3037c805fc1b4610f1086081fd407460ff304e5403be0eea022103b28052c150a002f07ee400160f4e07a9002581c34040a077703e381f140e3e11b903ba8025c0ee60eed00398098c01a60bfb03a68215c18e20221010681d040e360709085481dc410e603610148812d40952000501c581084062e07bd03d582954143e081904058049405ea00ef03a280766215609810858404960f4e07a9002581c34040a077703e381f140e3e11b903ba8025c0ee60eed00398098c01a60bfb03a68215c18e20221010681d040e360709085481dc410e603610148812d40952000501c58287c10320a8b039280d8c21da07ab052a8108407920707038c81d4c13360c0103bd831d4136606f903bf843040fea10cf015581ef40f3e02bf08028100414b60475084e805bc13020a6703a2400160f8a074d038f81d040842031703ba8088404c6085703e381dc40f56071b038484264000a03c901d1820140e8a00ef053f840b405ea096103b280afc1eba0a5505b9829dc0aae10af084b8255408fd0005866c8053c0556031703ba808840f8e077103d481e94071a0385065a81c94005e0003000280bd40eca1005029c8296a01a70073010281ddc012e077301318012c0e1a07c703e281c7c23720775077681d3410ae0771043981ef40f8207a903d381e840f56071b0384842a413360c0103bd81c1c0df210a103a981c6403b2051d0105804940e82042107ff83fa407860b05084c833640e4a00d301c68126415f20feb0148832b421fe04d3015580464042b0ee5063f4082e0096070d03e381dc410e6071b0384842a40442021d088081d92024b01d90039808140eee009703b98098c0096070d03e381f140e3e11b903ba83bb40ee2087303a681ea40f4e071b0384842a4041a024f0105844040e8a041500924083605220317058b4082e0096070d03e381dc403b2051d004b81dcc0f8a071f08dc81dd40e9a08570039808140eee087303cf81e940e360709085481c1c0e32075304cd830040ef60c7504d981be41b260de3012781264097a1101084c8428c090a049103b281ffc00320d6701148275423b901d9804b81dcc0096070d03e381f140e3e11b903ba81d3410ae0073010281ddc0ee2087303d381e940f42071b0384842a40e32075304cd830040ef60c75038381be42142076b0804807640a42020b03a0803f41f4e0de3012784004097a1099066c812341fda08090000847bc1372104303a24082e0096070d03e381dc403b20521038481c1c0df210a1038c81d4c0e36099b060081dec18ea07c5038f846e40eea076b0804801cc040a0777004b81dcc04c60eed03a68215c10e607a903d3842a4084210eb058281d141bc200d300778249412c101d983b58012c0e1a07c703e281c7c237207750039808140eee074d03d281e840e360709085481d94045202bb00ec81d0408420fff058283364071a0157003b407660096070d03e381f140e3e11b903ba808140eee0765015d81c240e0e06f9085081c640ea6071b04cd830040ef60c7503b584024012e0eed03b9801cc0e9a07a7007e83e9c024a041503a28378416320a6c8092c012c0e1a0765000381f1c0f8a071f08dc81dd401fa020503bb80aec00e60229004b81dcc04c60eed03a68215c0f7a07c103d281e840e360709085480f0c160a012507ff843ac071a0cd902aa83ef2024b077703b2808a413360c0103bd81c240e0e06f9085081c6c0ea6071900928336400aa00ae8092c1ddc070e0391077b81c9201a710a901278388c016f04bd0052c1ffc21310097802581c340f8e07c5038f846e40eea074d042b801cc040a077703b8821cc0f7a07c103d581c640ea6071b04cd830040ef60c75038481c1c0df210a1031e81624012e0b25023d811e40e820c23020a810d4057a00a503b583784201200d307c7802dc06860a57008bc0cc405f500b7843983e3c0c7a0f7702de8135c016d00d3802581c340f8e0771029080b0c0ec900b7841d818f410e605bf02de82294215210a104a8821e4016e110308708169c0472089102b48138c21fd00b784168210411920eb48052c08140eee004b038681f140e9a0c2303e381dc40c7a087300398215c0b120f7708dc81dd40f7a07c103d481e7c0f4207ab04cd830040ef60709038381be42142071b038c81474241610650863840ec12a2075f043c820ec105a044502ac84384031600a502df816f4114a04d7049983e6c180a01d902d98070a014b0343052b80cac034606eb01ef4025e0096070d03e381dc40f8a074d031e821cc00e6071f042b80814012d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x16300b0833f40f1e10a503b581d7c0102051d077580e4412a20bb308ee81dca04170005002581c340f4a07a1038381c240e320753038d8266c1802077b063a826cc0df210f1086081fd4074600ef00b6c1d04024b00010519403be0fea07a5002581c340f8e07c508dc81dd4044202a903d48001404b2017f00b68042400e606cd014d808140eee) (ReplayFast.packedGroup 0 0x4730707038481c640ea6071b04cd830040ef60c7504d981be40efa))))
def a7 : List (Nat × Nat) := [(2,0xfe06481f8050021), (75,0x7f03c015808003f01c40d806802800f004800c), (82,0xc50528288124086), (91,0x1d00d8068032414a0a2049022010c048), (105,0x17107f03241700b505802a40fc049022008402a005), (119,0x2e20fe06482e016a0b0054829810e07e0248110042005), (139,0xbe83e010007903b01d00b0038), (146,0x171042011006a02900c8030010005), (182,0x5c41fc0b404201f808802900c8030010005), (236,0x1c20da06b83041700b705a82c014009c049023808001e), (261,0xb883f81920b805b82c015207e0248110042006), (262,0xf807802000fa07903881b00d005802800d4060019), (266,0x37715f42980cc05101b00a004d022010807402d011007803800c), (284,0x5302500fe07083301920c105802a414007e03e81a00c004902381100700300148084010007)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x709038c81d4c0e36099b060081dec18ea09b3037c8053421820061015580abc040a0777002581c340f8e0771043981eac02a20bfb00ff8080c0ae203df08e24080e00e6020503bb8012c0e1a07c703b8814ac0a42052703b281dd400060fdc80ffc01cc0096070d03e381dc410e6071b0384842a402ba0157025e814840ec90151838381c240e320753038d8266c1802077b063a826cc0df2014d086080a74000a004b038681f1c0ee2087303e281d340f4e07ab00a881dd40a4e1107086782b8c084a074080a8c1c6c029a10f103fa81c1c0e12071903a98266c1802077b063a826cc0df210c1003080a7401920005002581c340f8e0771043981f140e9a07a703d281e840f5610a900a881d940a42114b0867807640e820c03009280efc166901d983a681c24164a041102108429c150e074480a8c1c6c029a10f103fa81c1c0e12071903a98266c1802077b063a826cc0df210c1003080c5c055e00050039808140eee004b038681f1c0ee2087303e281d340f4a07a103d5842a4045202bb010e8055c1546012502908452c09e6074108678130c084a0411024c84802029b02a1015280c5c053600c90002808140eee004b038681f140e9a07c703b881ef40f8207a703cf81eac13360c0103bd81c240e0e06f9085081c6c0ea6071900a6814ac0a42051d029381d940ed60775015d8006c1646074100a882c94093a107f03dd831fc03b21201020882b0415b6073d03928078600b60ba080ecc1d4c0096070d03e081ef40e120707037c842840e36099b060081dec0e3207ab03e2800140f8e077100a68149c0eea052b014d814840eca051d03b58006c16460741015281d3401920317010281ddc05760151024e81eec18fe0b25051d8002c00e60229063a826cc0efa10a5003080ac40556032f043981ea40f3e07a1085482fec04a2077302df83ddc03b6019f02488078423ea0fd1010181c9405e601190817405460eea063f031e8398405e9014d8030800140096070d03e281d340f8e077103d4805440eea014d031e805ce1b52077280a6c1be40e0e0709038c81d4c0e36099b060081dec18ea09b303be84294053a00c900028012c0e1a07c703b8821cc0f8a074d03d381e940f5610cf02b9815c410f2014d05fd80efc15a6007b03a28142c14520741055b81c9402df10b90550405360f56004b038681f1c0ee2087302b8801840556020503bb81c6c0e1210a900a6405460df20707038481c640ea6071b04cd830040ef60c7504d981df4214a0061014e80aac040a0777002581c340f8e0771043981f140e9a07ab0854818e4142a00d305fd80536097a03df02488471201930005002581c340f8e0771043981f140e9a07ab03848042c021207750293818e4219d0061814e8001400e6004b038681f1c0ee20707038481c640ea6071b04cd830040ef60c7504d981be40192014b00a7805d40eca10c102908034c0eea010900304034e000a004b038681f1c0ee2087303e281d340f4e07ab0384818e4220e10cf05698105c0e890061802581c340f8e077100398032402960765029081c1c0e12071903a981c6c13360c0103bd831d4136606f900a784304214a017300a8805bc02ea029d015680c5c05360005010281ddc10e607c503a681ef40f8207a903d381e7c0f4a07ab085481dd400c20741058b825dc057a0773031f83e3c12a210cf029d814bc01d21201020a82adc1a0e0f908030c1dd4040a07770064805d402e6031704b083d740df20707038481c640ea6071b04cd830040ef60c7504d9801cc029e10a503fa8012c0e1a07c703b88052c0eca0521086080544029a016f014f80a740556029b0002821cc0f8a074d03e081ea40f4e079f03d281e840f5610a9054580d8c0e4a026d05dc8034c14760a4304f183ccc0e7a0061002e81d14082211ab06188117c0c7e0c23088780bd4011603f501fb80acc1eda094f04ff805b60fe201a28069c1c6c0e1210a9054581c940096070d03e381dc40a420005043981f140e9a07bd03d281eac0032001b03c581d140ed60c61020882954143e0819040580762019302a9014e80c5c05360005010281ddc0096070d03e281d340f8e077103de81ea40f4e07a503d581c1c0e12071903a981c6c13360c0103bd831d4136606f90069805b4051602390878843040fea0ae303a080a6400f60079001f81e0c0e4a116903ba8088418be0a3b04a38032412c200c703a2403260eea074d056d818fc05ea02f7015983d740fde00c900ff80b0e1e6a02bf817780baa053307c503a681f1c0ee207a503d0800bc021209cb03ba800fc22d20724811cc0aa4053a0005002581c340f8e0771043981f140e9a07a903d381e9415a60745011c800c40212017f03ba833f4051f052705ed40a2e000a004b038681f1c0ee2087303e281d340f560709012c847ac0eea05270867408e60552029d03a6801ec18d2078f039e805fc15ba022103ba405b60552029d0002808140eee004b038681f140e9a07a903d381e7c0f4a07a10085805b404720745020b81dd404b2022100bf80a060f1e007a811cc1e04053a005d05268006402e209e28105c10940822077503a2809641499016d83868042c053a0317014d81c1c0e12071903a981c6c13360c0103bd831d4136606f90878843040fea012503a0810940822077503a2809640442007b088682584018e00ef83c1828ea01a70005002581c340f8a074d03d281e840e0e0709038c81d4c0e36099b060081dec18ea09b3037c808e421e210c103fa8034c0842016c8069c1c1c0e12071903a981c6c13360c0103bd831d4136606f9011c8430421e2020503bb800140096070d03e381f1423720775012c80884062e010904b0801cc0d9a02ab014d81dc410e6074d03d481e840f56020b03a2837840a3a10cf031f818f41162077303a0823ec01a600ef0118828ec00da039f0775803140e7a0cbd03af408e60f4a004b038681f1c0f8a11b903ba80884055207a900028096402fe0109003981b34053a02ab010281ddc0e9a077103d381eac0471) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x709085481c1c0e32075304cd830040ef60c7504d981be4219e057302b8812f4097e087901ef82244113a04e302d38301402e610a50608842e416710173844881d340e36070903be81dfc21e20d430707814ec02a303d90861405360c72063d073081dd200c30005002581c340f8a074d03e381dc40f52006100a6818e40c7a017303ba405360e0e) (ReplayFast.packedGroup 1 0x2e7070d03e381dc40f8a074d00028053410e60073010281ddc17f6025103b983ddc11660b4702df81eac0e36))))
def a8 : List (Nat × Nat) := [(48,0x2e20fe06482c00fc021), (100,0x1fc0c905801f8072021), (105,0x2500fe07c83601920b003f01a0042007), (119,0x8c02600b0038012806402c005), (166,0x4041fc0e106081f80d2029), (168,0x4001da0da06082bc15a0a004e024811a040), (182,0x14c06601b00d605c028013405600c), (183,0xe106c03401920c105e82e41600ad050024810a060), (185,0x1fc0d806482c013007e03c81a4090021), (236,0x9404001fc0e106e83541720b505802800fc06802000e0052008), (240,0x25c0ae01f00ec06002f01680a401c007), (255,0x7f03a019207e0240114042005), (257,0xaa03f81b20c903f0110042005), (261,0x9403f81820b905a82a00fc04901c00c0052007), (284,0x2e20fe06482a00fc0680248110042007), (320,0x12805401a008e03801800a4010007), (325,0x7f03241700b003f01a4092021), (327,0x3e41c20de0680324182060), (351,0x8b83d80fc07703901980ac036), (353,0x3d812c07e03b81c80cc05601b007802e006)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf7057b814ec035a07810860809ac0e4a11a9001f820a400f2084100d780b3421c1026b838381c240e320753038d8266c1802077b063a826cc0df201ad03c0843040fea07ab002581c340f8e07710439815c401ee053b02b9821e402b2000503e281d34219e03bf004c8032400e6020503bb81ef40f8207a903d381e7c0f4a07a10854809ac164a047b076a81d04184611030868823141fce0045000083b0c0abe075f00e6802ec02ba015b015e802d409860775024f8105c160201c700e081d140ee6018d00c5809cc1a31026b80d681eac0096070d03e381dc410e60571007b814ec15ee0573043c80564000a070903e281d34219e03bf010281ddc00e6103b004c803240f7a07c103d381e7c0f4a099b060081dec13320707037c842840e360753038c841fc08e6040f08538210c0e8a073d02378438400b2095703dc82184035e009f06b582d4c012a02cd076880acc04c6026f013581dcc0b8209ad02bc816ac04fe09ae8159c1c1c0e12071903a981c6c13360c0103bd831d4136606f903c08430400e6004b038681f1c0ee2087303d481e8421520f9b01598067a059b0707038481c640ea6071b04cd830040ef60c7504d981be40f0210c10039808140eee004b038681f1c0ee2087303d481e842152026d077283e6c0567015d055d40abe092604c280d6c03dc02b2000503d58012c0e1a07c7038481f140ee2087303a68433c077e0573004c8032400e6020503bb81e9c0f3e07a503d081c1c0e320753038d8266c1802077b063a826cc0df2109908518122c01ce01ad055081c9404da0203020780a960e8a0283800c83ab20407072503a682c9408f60741061183262035b004b038681f1c0ee20873038d81c24215200f7084c8122c098607ab02b981c1c0e32075304cd830040ef60c7504d981be4214600e702b8814ec10f20159000281f140e9a10cf01df8026400e607bd03e081ea40f3e084102728425c1aae10b7007482c941daa01cd020d81d0201ef004b038681f1c0ee2087303d5815cc0ae2087900ac800140e1207c503a68433c077e0099003981c6c2152076500b58136409a2053f007b820a409860741040181394216e0b2480b5c012c0e1a07c703b8821cc0f56057302b8821e4040a07770039840ec0192000503e281d340f5207a703cf81e840e360709085481c1c0e32075304cd830040ef60c7504d981be40a920839041d820a41452047b03a2841fc1b96081701f58426421460ad3002e80064035e0e9d007381ffc092211dd00cf83a940ee50159804c80324000a0073010281ddc0096070d03e381dc410e607c503a681e940f56071b0384842a402d61099066c807fc035a10cf02b9815c4207604bf043c80f7c1006015908e2820a40e8201af041c807640a9101ad80b58336403fe009900648001400e6020503bb8012c0e1a07c703b8821cc0f8a07a903d0814ac0a420527010181d940eea0c7100fb80c4c04520003015d83ddc033e0a8507cf8133a02d70099003080324000a0073010281ddc0096070d03e381dc410e607bd03e081f140f5207a703cf81e940f56071b0384842a40e0e071903a98266c1802077b063a826cc0df210a103bf81fd41b0e10c103b2808a4035a0485040783594097a04c103b5814ac0a4e016b03ba831c41eee02b3039e80a9415ce034305428311c055e075f018880a0c038e05c303788135c0ae902b3800d81fd400b60ae1063480204139e0391051d80a6600160f0e80d6c01cc040a0777038d81c242152004b038681f1c0ee20d8703b2808a40e0e071903a98266c1802077b063a826cc0df2077f086081fd4013200c90002821cc0f8a074d03de81f040f5207a703cf81e940f4207ab085080a640a56051d029381dac0eea0c71000d80aec1eee01ed02488130402d601ad00d180abc0b7e05bd015282274114a073d06028016c0b6209cf04ee8420414fa02b1859281d02055f02bb01a182a1406620325019081fa41bdd02a582df82e7c113a0c7280d6c1c340ed6001b03ba81f140e9a07ab00d680c3c1f6a0a7d09008016c0e82073d00fec1044158101ed83b281dd40576070d03b58006c045207c503a681ea40f4207ab00cf806b403ee030f053e807b42402096103a0807f4164a0fb5022f847fa05330073010281ddc0e36070908548012c0e1a07c703b88361c0eca0229038381c640ea6099b060081dec18ea09b3037c81dfc218200990064821cc0f8a074d03d481eac0ae60571025e812fc10f207f9024881524105211c50415820ec09ca030f00d78354408f600d301f581dd418e20a85079540266000a020503bb8012c0e1a07c703b8821cc0f8a074d03d581c6c0e1210a9038381c640ea6099b060081dec18ea09b3037c82fec029a009903ba8149c17b60a150867812f407be0425020b81d040e8a015903bf80db4092210c108e2805ce00ba001907da40566000a020503bb8012c0e1a07c703b8821cc0f4a07a1066c807fc231211c4804cc012c0e1a07c703b881f140e9a000500a682fec00e6020503bb821cc0f5207a1012881dcc1eee01730295814840eca0229015d802640efe01ff000182a8c1f3e01f7039283ecc033d0099802581c340f8e077100b9814840eca051d029581f140e9a000500a6821cc00e6020503bb82fec04a2077307bb822cc168e05bf006481ea40f4207ab038d81c2421520707038c81d4c13360c0103bd831d4136606f90852843040fea009902ba808740982048500ac40876113a04e30639402660096070d03e381dc402e6051d03b581c1c0e12071903a981c6c13360c0103bd831d4136606f908608006c214a07f50039808140eee052103b2808a40a5607c503a680014029a087305fd809440ee60f77045982d1c0b7e00c903de81f040f5207a703cf81e940f4207ab08548428409ae015908fa81304113a0c73027382e7c0b620829055081cf410160725002d8152413ba07bb06cf8026202b3070d03b58006c0eee022903a68224402b205a700cf806b4036a0b2303a082c9415b6049a80b9c012c02e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2bb011481dac0e9a070d038381c240e320753038d8266c1802077b063a826cc0df2078103fa8430402ae000307f383e7c09060741039282b6c0e8900f780ac8026401920005002581c340f8e0771043981f140e9a07bd03e081e9c0f4a07a103d581c6c0e1210a9038381c640ea6099b060081dec18ea09b3037c84284219e057302b880efc10f2) (ReplayFast.packedGroup 0 0xd6c1d940eea))))
def a9 : List (Nat × Nat) := [(76,0x3f81920b003f01a4090021), (123,0x8003f81b00c905801f8090021), (172,0x8003f81d00c905801f8090021), (181,0x4001fc0d806a03301920b005401f80d0021), (185,0x53408c0370148084032007), (214,0x8003f81f00d606a02a014009804381f80fa06802c013408003801800a4018008), (246,0x4001fc0f806b03501980b004c01f80fa06c034016009a04401c00a4042007), (254,0x4001820b705a82bc140040), (257,0x8003f817c0b005602a014007e03e81b00d004001c00a4018008), (270,0x3f81de0df06b031c10c07e), (321,0x2a010c06802300e006e030014806401c007), (332,0x3341920a40428154032015), (338,0xfe05b02a010c07e0340118070030014806401c007), (343,0x6c034019e0c9062022010e048), (344,0x10007f030417c0b005001f8080034), (345,0x14c07f03741b00cc064821c0fc06c02e016c090021)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f30064c281405d90061802d81e9c0f4a029d00308290a01170109077880a7421f90029838381c240e320753038d8266c1802077b063a826cc0df210a300058012c0e1a07c503a68001c10b60773042b8001400e6020503bb81f1c0f52002903ba831dc04720ef08014c00140096070d03e281d34000e084d039e81c1c0e12071903a981c6c13360c0103bd831d4136606f908518016c2132000b042981c9410b60773042b801cc040a077703e381dc410e607a703d281eac0a4e0bdb050a840ec10f200290073813440ffe07fd02458458c0eca054900fb806bc1076007b056982adc0062002f03a281d0403c605d10558400a610f20707038481c640ea6071b04cd830040ef60c7504d981be42146005b03b98098c0f8e077103d481e9c0f3e07a503d08022c11f601ab029c814fc09960765001483a74148609d10018800bc157a029708968078c04f2027503f380b24013302b5082b400a60f8e077103de81f040f5207a703cf81c1c0e12071903a981c6c13360c0103bd831d4136606f900148006c21fa076b00e6803a2011707a703d2806bc1f6a00618014801ea0017004b038681f140e9a0007042681cf410a60725042d81dcc10ae00050039808140eee07c703b8821cc0f52079f03d281eac0e360709085481c1c0e32075304cd830040ef60c7504d981be417f602550731812540a4e0bdb050a840ec097a04d10005842642146036d02488016c22c609d500b98006c0e8a106f03b54002e00e6004b038681f1c0ee207ab03d481f140e9a0007042b8216c0ee60005012a81254142a0bfb043981c6c0e1210a90293812f409a204bf010281ddc2076084d039e8214c0e4a0707038c81d4c13360c0103bd831d4136606f903c08469c0926049f086081dac0ebe01ff06de837fc22c500078002801cc040a0777002581c340f8e0771043981f140e9a07a503d081eac0e0e0709038c81d4c0e36099b060081dec18ea09b3037c8018401160099000382fec02ea0259012a805c40516077503b9816f4084a041702938285409ae074103a28471402e610f1086081fd423110007802581c340f8e077103e281d34040a077700398001400c2008b004c803240f5207a703cf81e940f4207ab038381c240e320753038d8266c1802077b063a826cc0df200d303ba8088402b20521028e81d940ed6022900a580aec001601ad08518058c1752001b0137805fc000e0e9d00c181d0400b6020b067d4002e01a60775010281ddc0096070d03e381dc402b2052103b280aec0116007300a5808a40966051d011081f140e9a0005003080264019207a503d081eac0e360709085481c1c0e32075304cd830040ef60c7504d981be40d9a000b03c081fd42182000307cf830840e4a0045079d81d020017077503b280aec0296022903b581c34044207a903d281c1c0e12071903a981c6c13360c0103bd831d4136606f9084c8428c175201ed0005809b41656072480acc012c0e1a008b006981dd4044207c703b881f140e9a020503bb801cc000a0061004c821cc0f7a07c103d481e7c0f4a07ab038381c240e320753038d8266c1802077b063a826cc0df210cf02b9815c410f201590851833f402d6014b03b2814ec03e20415021081d140e82005d000c80af413b209d300748480203e3008b002581c340f8e0771043981f140e9a020503bb801cc000a0061004c81eac0ae60707038481c640ea6071b04cd830040ef60c7504d981be402b210a3067e803240f4e079f00f8828a4054901f1838481c6c02b2109903d58012c0e1a07c703b881f140e9a020503bb801cc000a006100458026410e610cf006481e940f42047300ec81c9404da020280ecc21cc02dd016b80458012c0e1a07c703b8821cc0f8a074d010281ddc00e600050030802640f560573038381c240e320753038d8266c1802077b063a826cc0df201590851833f42132057108678034c0eea0221006481ea40f4e07a50854805fc030201b900c1805ac0d9a04d902688082c1f22074080b5c012c0e1a07c703b8808140eee0873003981eac0f8a074d00028018401160099081d81c24219e00c903d481e9c238a0f7901df81c9404160aa1085c82bca02b307ab002581c340f8e070903b881f140e9a020503bb801cc000a006100458026410e610cf03d281e840e0e071903a981c6c13360c0103bd831d4136606f903c081fd42182014f00ac81b34077e042108e2846240e8101598045801cc0e0e0709038c81d4c0e36099b060081dec18ea09b3037c81e042182014f03fa8012c0e1a07c703b8821cc0f8a074d010281ddc000a0061004c81eac0ae60571043c840ec219e00d303ba80884019207bd03e081ea40f4e07a503d0842a41fce074105928104410860745020c8482c0ebe015900ec82eb4228a016b004dc026c0e79015983b88266c1802077b038d81c240df20707038c807c4035e015903b280aec15450159885082bdc0a760ec108704034e0096070d03e381dc40f8a074d010281ddc00e6000500308022c013200c9043981e9c0f4a07a103d581c1c0e12071903a981c6c13360c0103bd831d4136606f902938441c219e042503a08034c0f0207f50860803de029e0fe68069c012c0e1a07c503a681eac0f8e070903b8808140eee00730002801840116009904398149c219e041703a282f6c0f3e07a5038381c640ea6071b04cd830040ef60c7504d981be4214600d3067e80174003209da804cc18fc0c7a11eb08e34022e0096070d03e281d340f8e077103d4802640116063907584022e013200c90002801cc040a0777002581c340f8a074d03e381dc40f7a07c103d381e940f4207ab038d81c2421520707038c81d4c13360c0103bd831d4136606f908508056401ee052b0290814740a4e0361025881d940eea02bb00d6842642146026f0514809ac1846072501368080c18ca045f0230800f40e7a0741063484274011e07bb06cf8022a04df0775038681d14228e12008135c20340eca074d0386828a415b60c23022681d04000e0bf907898303416bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x709038c81d4c0e36099b060081dec18ea09b303d3808140eee0073000281f140e9a0007042d8215c0ee608530392821340e7a000b004581dd40a4e087305ed8098c0f52079f03d281eac213210a3002d800a4092200e7003082af4052e0279013a81d7c2416055d03b58006c15c20e9d04f282b4c00fa00310103838240e8a004100acc178c01a7) (ReplayFast.packedGroup 0 0x5307c703b881be40e0e))))
def a10 : List (Nat × Nat) := [(3,0xfe06482c00fc021), (5,0x2000fe06481f80d2021), (20,0x4001fc0c904301f8042019), (48,0x2e20a804301a008c02f0148084032007), (69,0xad00f005401f40f2071034013406002f01680a403200a), (76,0x6501f40ea06a03301900b4055027012c084022), (77,0xfe066832414008804381f805c02c), (100,0x3d80fc07803b81c80d4066032010806c022), (105,0x3d80fc07803b81a80cc064029810806c022), (123,0xa804201a009a04901c00d406002900c8030010005), (172,0x7c82dc0fc07803b81a80cc064029810806c022), (236,0x7083601920c105e82e41600ad050024810a060)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x73702d68085c20c6017d03cf8468420be031d064540ad60f2e0c8f012a83dc2056706f3037d81bf4227a09b30852842f40e420727001e8208c104a115d043a8162c0a5a073905c78099c1dbe105d02e580574029e015702fa825640e6606ab012cc201c12550083837d81bf4227a09b30379842f408960727006e8113c0e42003d03cb8428408ce045302288188c0862082303d6820941fa60799002e8096410e60875039b81ce4191e008f04f5802040f8e0083012881cec123a052d039a8352c16cd0259802e81fd40df606fd089e826cc0de610bd022581c9c01ba044f0390800f408ce10b503dd81c3c0e5604530311810c4104e082303d6820940e5a0161012583f5406b607fb03998052c05160083012a80964213e0739039d83f0c1a0205d90152c17f40c160af48145c05ec04eb018300404092e02c2005d03cc80374007a0797000c827c413be09e104eb81f040f7a0033065b8329417fa00d103f68092c1a31026f841382094086208eb02278188c1856072103cb8058c0e6206fb037e844f41366044b039381bcc1462046708c082c3c08a60451011a83524179e082303d6809bc0e720875043b81cb40e6e10bf013a81fd41fa60cc903cc8006402c200df010f80a2c11aa03c901e1823640e76039105b1816ec02ee0fc900c080c34030e0b9d059781ccc21ea02c705d880be205170739043b81cdc0f8e087503968087c08960727006f81cc408ce045107e9805840032079903fa81bec0dfa113d04d981bcc217e0871022781c840f2e070f085083bcc131e09ab085a81eec0c460431041181eb400d20fc30680827c4164e09cf04eb83f241112057b057a82e74165a00d108778182c0e6607ff03fd8028412b60bab068981494231502758412810c40c460c2b037d81bf4227a09b30379809bc0e7208750396842fc10ee073704388058c0e62082704758112c0e4e044f039082f3c104607ad084c8429419b6014f002782024100a117b00008087c20aa108d03998414c0e6a051b08af409be104a04310311830ac0df606fd089e826cc104e08eb022581c9c0de6044f03908114c179e082306608099c04de10990852809d4009e072d08bc845741012058b029680f0416fa09588137c209c104a043104758113c0c460c2b03908099c1982079700b181cc40df606fd089e826cc089607270379828c408ce0b0f022981144046a0d4905e78208c0f5a07f507e9833240f3210bb0137821cc0e6e07c704f5833d41db2006907e1815fc0781026f8412810c40c460c2b037981bec0dfa113d04d98209c161e0bcf06a4828c408ce08eb022883f4c199210bb011a8006402c6073103cc81fd4089e0cc103908114c1046072d00b0809bc1eae03c101e183b6404ff006904ef409be104a04310311830ac02c60731039680584046a001903cc8209c11d6044f03908099c19820797037d81bf4227a09b3022581c9c0de60453041181eb402ee0737087b81cd40432113f07e48061400d20cf480bbc42ec0f8e021f04c3843ca02c7082502188188c185606fb037e844f4136608270475828c408ce10b5022581c9c0de6044f039084604161e04530228808d41a920bcf03d6821ac10ca0867043481ce40e5e0e8f039681cdc19820267085f809bc04ea0fd3066481f1c043e018900b18093c069e107280b1c1bec0dfa113d04d981bcc0e5a10bf031181cec02ee0f570485841140e6a073300b18421a02ef06fb037e844f4136606f30396842fc1e7a0177081881ccc1f9e073502e380d6c04fb053505f04062601be001900c080624030a0987001d82b1c0f120908813ac42fc08620bcf04138208c213210a500a78013c20ba117900008201422f5026f837d81bf4227a09b303798219c0e5a10bf043581ce40e42086503978099c19820869039b83a3c104607ad0647800f401ba025500478061401020cad079e80174069e07330860845840e76014f08b88417204db0ca703a3408d6086206230587830ac0e510227811a81c540ea2071705b281dec18ea0705038181bdc21420bbb048981f24044e074b03b1809ae08620fe2811cc1eb41df606f7038181c140e2a0751038b82d940ef60c7504d9842f402ee0823041082094213210a3088882e1c0eba0769043281d5c0296076301ad83344076e0cb88110c208c1042082508ad842641d6604ab07534082e101a07d1018580c04040f0aa507b34081622520b988101c18bc10ee051905e9843ea03ff05290423842a414a211b506f240686034207a300d4407c61c92032907ed407b613320d6e80d6c09ec0b72075e80d5c268c108a109280b8c42a415160b33084c405ae21520a210545804fe073e10988062c0424207a003703c180314018e013b0085c0504010100c381a382992012703670797402460fb6013f014d801ce22b20a9701484012e06e2108e8020c42f400f6007905698030c2182002f83c1800ea005307d303e881dcc0c7a074c8005c024c01220d408003c1f2c217a1037013c83644223d0005838381c240e320753038d8266c1802077b063a826cc0df207a7002581c340f8e07c503b881d34040a0777003980014000e085b042b8214c109a0773039281cf40016063900a68022c0ee9000b8039808140eee004b038681f140e9a0007042d81dcc04c6084d039e8214c0e4a0857000281f1c0ee2087303de81f040f4e07a503d081eac0e0e0709038c81d4c0e36099b060081dec18ea09b3037c842840016008b03ba8149c17b60a15081d821e40052078103fa84304007e0041015580a74053e007908a2825f418ae002f008581d1418460c7f065a84164056600e7829f842aa00830005002581c340f8a074d00038214c0e4a0707038481c640ea6071b04cd830040ef60c7504d981be4005207810860800fc0fea07c703b8808140eee0873003981eac0f4e085b042b81dcc109a073d00058022c0eea0527081d8285404c6081b03d481e9421520297013c809f40ebe049302758132c006211c90834806bc005e00788018c053c1a2100298025800a40e19) (ReplayFast.packedGroup 3 0x838229808d41a920bcf0411820740f5a026f08bb80374217a0083084c842940f0202b303968053c02fa03b3010b81ce4056a0c1306484085e0e5a025b00a781bec0dfa113d04d981bcc217a072703d6821dc0b0e0737039d83bec21e6108d08a78454a02fb06f3037d81bf4227a09b30852810c40c46044f02258114c213202b303968053c217a07210393800f40f2e0731022884354104e07ad00be82cf40d5a06a3000082ca4138a105d03548323c0d4e073905f2843d40e6e10550399405f60de606fb037e844f4136610a503968053c213210bd039081c9c007a079703988209c0f5a0373040281cd41922109f0791832c4056a073905f282bd410e2))
def a11 : List (Nat × Nat) := [(2,0x7f03240fc021), (3,0x56805402000e206c034014009e03801780a404000a), (5,0x6002000de05002080e006002f0138080018008), (20,0x2020fe07081f8062029), (23,0x11802c00e004a02000c8058010005), (24,0x6c03401920c6044013408a005), (32,0xad012808c02a00d005801f80e006e030014808003200a), (37,0x3841aa0b705a8264110087), (57,0x2e014007e83c01600ad0520230100071034014009a04101c00c0058020), (65,0x2b404001fe0fd06883381820bf05e82e016c0b405802b81580a90500278132092027813408003e01a80b805a00a), (72,0x8c83f41e00b0056829011808003881a009a04101c00c0058020), (73,0x1aa0c9052023010a015), (97,0x17808083e00fa0790340154052019), (98,0x8c030013008003c81dc0d005802080dc0600290100064010005), (115,0x7083741b40cd06082fc16e092), (133,0xa081a00700300148098048008), (159,0x15e0a90538288124084), (177,0xff07e834419e0c1054826408002e), (181,0x1aa0c906082d415e0ad0548288124028), (184,0x1aa0c905c02dc16a0ad0548288124028), (187,0x56806401a00c2050027813409203000c803801800a), (196,0x2920b605601c40b005002680f807803701a80c005a02000c8030010007), (208,0x53019806c02e0134094044), (213,0xb2457d07083601aa0b70548288124018), (214,0x1fc0ef05781f80e206f), (246,0xed471707501c80d4066), (248,0x3f018008003e81e40aa04d02080e005a020), (255,0xe1064831c1820b50510264124018), (257,0xfd07883841ae0d505d0278124060), (258,0x32016809803a01a00b005002480f00700350100064010005), (259,0x28012807e83c41800ad054023010a080034010407003501800a4040008), (261,0x5e41fa0f106002b415008504001a008203801a80a4040008), (272,0x3f41f00d106482d41520a204c82480f2018), (275,0xb003c01c00c9054828013208504001fc0e006102c013c09a018), (282,0xff07e83041520a004c810006c02e), (284,0x2900f006883201880a904c82180f20700340124052018), (293,0x6402d815809904301680a004f026812408403e01e00dc06a03001680a40440190090028010007), (300,0x6a831c1700a004c822010e018), (309,0xb2457d06a83241820a9050026410a018), (310,0xd10600138098040), (314,0xa481a00700300148098048008), (318,0x7e83d01b60d706a8310128054), (319,0x12d053821808c03700b0038010007), (325,0x6401a00a004902301100700300148098048008), (338,0x4001fa0f907b03c41dc0e805e82e00f0070), (346,0x1900ac038814009a049023011007803501800b4052008)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f5085f821b40eaa086703ad821d4104e081d03d682094052e0279013d81cdc11be0b2106158113c08a6100703cb80b241932071c8164c21cc0e6e0749037f81c040e22074f03898267418ea09b3037a842fc095e086703ad81054010603af01cf80e840e861099085183a5c16c20161000c800242105008784398219c0eb6073703ce8209410ea0e4f043681d540516029f015081d240dfe0701038881d3c0e26099d063a826cc0dea10bf03d681e5c04ce0d7b03e08021c22fa113706a9844ec029e0aae8043c1e5c0e0206ff037a842840e22074f03898325412220d2b00438381205770623059081194089e10b50803832ac0f2e026704878428c05670019051d40a2e0e92062307d0837740e6e0c9303914043e0e920701037f81bd42142071103a781c4c133a0c7504d1826cc104e082503e68434c0f9e0737017f81c8c089e0bf50713828740ee100c7843981c040dfe06f5085081c440e9e071304ce831d41346010f07278093c1eaa09b3043681d5410ce075b043a8209c103a07ad013182fcc04de0749006381cfc12ee020d017f80c5c0f9a10d303e9831140e6e0743038e809ec146900c785f981c040dfe06f5085081c440e9e071304ce831d41346010f012783d54136610bf0208810840e86071d03e983bc405360317014e80bdc00f6097505698031c01de113a8137c21cc10ea0bf30727821b40eaa0263038081bfc0dea10a1038881d3c0e26099d063a8268c049e0f5504d9842fc096e04af04338208c104207ad03ea81f141df2020d014d80c5c0556029d039f840f4150a02f503b08281c06d2094f068182d541d2e0a1f0545827b41af6038b01cc8402a04cb0e4f012a821cc1f8a04b703ea821b40eaa0875040e820940e160ab503a18039404ca03b1021c810a41ba2076d08ad81cfc0ece026b87d381dba04cb0873025b820941f8a070b055a81d0c01ca06c907278095410da0755038981c440e9e113b03c98053c1aa606ff03808267418ea09b3037a842fc097210a103ea8219c0eb6087504138208c0f5a0a4105b380dfc0ece080503488057c213e005704e48272c138e09bf00bf83bec0426076d03b0841dc0e7e0c89011a83e2c0ee2024703b78096e069208b68123c18841769023583cf839b41bb10105843983f14097204b7025781c4c0e0208230412804140e160439089780dfa020b0873043681d540e26071103a7844ec0f26014f07e281bfc0e02099d063a826cc0dea10bf025c812941c9e07d50411820740f5a07c50780808cc020a03af01cd810e41e2a073f04a38000400aa0bee8119c21cc0e26071103a7844ec1f8a0d53037f81c04133a0c7504d981bd4217e04b9072781f54104e082303d680f0c21ce0a0d010fc0e8c1e0502178439821b40eaa0713038881d3c2276079307e28354c0dfe070104ce831d4136606f5085f812e4096e10a1072781f5410ce075b04138208c0f5a0825036483fb40866074301e18439c141a0805039b82d9c030f079d009581f14030b09e904af405ee0d9204b9072781f5410e6086d03aa81c440dfe074f03898267410ea082303d681df416aa0fff039f80614053e017b03b6846fc0d6e038706e38401a030b07d506ee822dc0522072303b781b7c19c9017b8372821cc1eaa06c9025c81c4c0dfe071103a781df416aa0fff039f81c040dea10a104ce831d4104a0317050d81d8402f6026b0385405ee10e606c9025c81c4c0dfe071103a781df416aa0fff039f83d540dca0317050d81d840536086703ad81e640e02099d063a826cc0dea10bf072781f5410da0755043a820840f5a07c50358835ec207a072301c38024a02f30aef08c84058e0c020ba280a9c1f1c043e0bfd000c802360302003a8044c1e64130e0bfc8041c2f3c104e082303d682094086208eb0311835241462023502278112c08a204530587830ac08ce06fd039081bcc0df6113d0393842d413660163004181cbc10e2086f0436814dc0e72073703968054c02f6109908528013c0f221179040280e9422f60001006f8087c003e0089081481ccc12ba04ed028d81324098e0f048044c10c40309001f839b81f1c0e5a021f037d81bf4227a09b30379842fc19820731039081cd41922001f001d80234030202470044805e4051a118680bdc1bec0dfa113d04d981bcc0e5a10bf039b81ce40e62072702188209c104607f507e9833240f320161006f80064043e07c700bd81cd41a96018707e482ff416ae0d7300c080b6c0ff6003b039d82d240a4a0b5080c3c1cdc0e62023303e3800640df606fd089e826cc0de610bf02188209c104607ad05778093c0786073b003484114178e1135039980a242041017b839681ce40862017b00c2c2bbc049e0b4f039d405ee0ac207c703968087c00320727006f81cc402c2079903fa81bec0dfa113d04d981bcc217e073902188209c10460fc905fe801a41ae6018100eb80f0c0ff6038f001d8362c22720d4702c882d440a4a015582e38231a02a706fb037e844f4136606f3043681cb4217e044f043881ce41982086f039b81cc408a210d5085a8112c0e4e072102188208c0f5a0825001e8037404aa015303fa83f4c0f32005d00b080204030609db00bc845540a3e0fc080a9c21c40e72086d039680954089e0721022581c9c007a0cc1043781cdc0a6e06fb037e844f4136606f30229811440c460431041284264214a079100bd805540f0a015303998085c22aa018500c3829e41a2e05a301328174c0c210217829b80dcc12ba04ed06468146c098e06a504618396c09fe05e506cc405ee0de606fb037e844f4136610a503c881c9c007a072d085f8085c06e6017b059e801b400020bca810bc1bcc0df606fd089e826cc214a07910393800f40e5a10bf041181eb4104a0c9108aa80a2c211a0c17000082e3c0e660b3d02928282422a2073a80bdc1e041046081d03d680dcc18260b3d00bd805f60002108c8041c20940862062306158058c0e6206fb037e844f41366082704758112c0e4e06f3022781c841462046708c082c3c0105) (ReplayFast.packedGroup 2 0x99d063a826cc0dea10bf0252821b40eaa0827041182084103a082501348099c050e07230227845f411d60bf501ed841fc07f202eb01d7810c419a60389084c842941e2a014f03c984104128e0bbe8175c21cc0e6e07490413820940e3a0af3075480b7e22b60fc48166c03f410e6074907278093c1eaa06ff038081c440e9e071304ce831d41366))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x71103a781c4c1046081d083f844dc12be0fc5089d801941e2a10410176c251c147502eb843983d541c9e033f0684803f41c4e0749031a8093c0dfe0701038881d3c0e26) (ReplayFast.packedGroup 0 0xbbe01fa))))
def a12 : List (Nat × Nat) := [(15,0x70035819c0c805702b00e205001e00e006e02e012006402800c), (65,0x7f83f41a20c1054826408002e), (67,0x1fe0fd068832415c08003901a00cc064030012408003701a80c005a019), (68,0x3200d0058028013c0920300100030010007), (70,0xa4816007002000c8058028008), (99,0xf8068832417209803e81e40c0049), (130,0xf906883241520600248104050006), (135,0x3f41f00e006882600f207103401800b004001c00dc06a031), (169,0x3200d0061027812407003700c8050010007), (170,0x7e83e41b60d806b8354128054), (177,0x8003fc1fa0f606d835c15e07e), (188,0x5c02c01520a404401c40d2049), (189,0x1a20c906082a41000680300124082007), (190,0x5240880350168064010005), (194,0x5701c40a004f01f00c005e0260100038018008), (195,0x5701c40a004f02080dc06002f0130064018008), (267,0xf906883241820a90300124082006), (271,0x7003441920ae054829c10e07103001400820300130080010005), (281,0x1a20c905c02a40c004902080a0040006), (282,0x1bb8afa14e06702880ae050027813408c04202080e8044021), (291,0x7f83f41f20e806a8324170078), (301,0xb803c00fa0710340134082030), (306,0xd106482a40c004902080a4030006), (309,0xfc07c03c01c007903881a00c005702680e006a030), (311,0x1f00d106482600fa0790300124082038), (325,0x17007f83f41e00e005002000e2068030013c09a040), (345,0x8c02600b003801b8064028007), (349,0x37715a025811807f83f41b40d706082bc14009804901d40e2058026810007003701a80c003200a), (356,0x3fc1fa0d106482e41520a7030016009204001c00d405c019), (358,0x2e010007f83f41a20c903c81b00c004902000d4060019), (367,0x7e83e01c00c904c81e40c0006), (373,0x7e83e01a20c904081e40da060024810006a030), (374,0x8c026012e08702c00e0032014), (375,0x25c11807e83e01c00d1063030417e0ae04c01f80f2071030016009e04901b80d405e019)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6bb01ed804440d6e03af038e8249c181206e300428060c0c3a017b021181ac4058f0d09039f405ee075e10bf04d181f14006e017b085180584235a019d062f405ee075e03a901d68384c087d00f9802781b9410e6087504698393c049e0f55037f81c040e22074f03898267418ea09b3037a842fc095e10a104118208405360317014e803e40e3a0103060480bd40d6e017b05af84264214a115b0160c1e0c0219017b837283d540dfe0701038881d3c0e26099d063a826cc0dea10bf085081a4c021a115b049c84262021b103d04d1403e6009e06e50439821d411a60e4f012783d540dfe0701038881d3c0e26099d063a826cc0dea10bf085081b2402f60fc5089d8456c134607c508d183fbc0465004f87278093c10e606ff038081c440e9e071304ce831d4136606f5085f812e410ce075b04138208c104a07490027831340c56073f007c81cdc021a029d01508021c0daa043301e1846040d7a095e8086c393c10e600f9039b81f3410ce075b013c81e740e92082704128013c189a073f012781bfc0e02071103a781c4c133a0c7504d981bd4217e086d03aa821d4104207ad07d080a5c1c4e06ef01338313c0e460743056f8113c22fa03dd0219841fc0dae071d056882bf201f3087303a48209c104a004f062681cfc0c560e4f012781bfc0e02071103a781c4c133a0c7504d981bd4217e04b9043681d5410ce075b043a803e4021a071d004381f4c011e0b0903b882fd4089e02bb8229832a4200d010d843981d2410ce075b0727821d4104e08230412810cc18560ae90748403e610e60749041382094009e0c4d039f818ac1c9e024f037f81c040e22074f03898267418ea09b3037a842fc0972086d03aa8208c053a029f004381b54086611bf086d811dc15d206b908038114c158d008783a481c440e9e0713038e81f4c01f20c0304b8844ec0e460a4d056f80146082e07428027c21cc0e920e4f012783d5410ce075b043a8209c104a004f039f8112c00a2071d03e98021c17ea0e2703b880aec152900878439804340e460e4f002881c740fa60749002781cfc0896024f037f81c040e22074f03898267418ea09b3037a842fc10da0755043381d6c10ea0827041081eb4104a073703ce809e4010e0b09014b81dc404d20c4b08be80f740e86107f05d680164013e0c5a8043c393c10e6086703ad81cdc04f2079d008681c8c00a2071d03e98013c0e7e0749012783d540dfe0701038881d3c0e26099d063a826cc0dea10bf041280c5c055a029d015082eb40e860e29058e8389c0ee2107f05ef8021c0ecd010d8727821cc00a2071d03e98013c0e7e0749012783d540dfe0701038881d3c0e26099d063a826cc0dea10bf025b821b40eaa086703ad821d4104607ad04128099c05820737013c80a5c053a10fd05d680424021a0743038582944145a10988160c21cc0e92044b043681d541c9e087504138209417ea0e2703b8837740577031706fa81d0c08220c308028c21cc0e92004f039f8112c1c9e024f07aa821b40eaa071304ce81c0410ea082703d682094084208eb05188389c0ee2107f00288401c0f9e0a9d018b80ab4054202bb061881d0c143a0221038540aee10e6086703ad8393c04ee0421012783d540972087504138208c0f5a073703ce832f417be0767004380f0c021f0fff05064021e1c9e0873043381d6c0f5a0875039b832f404ee0823040e837d405910051843981d24104a08270210828c4089604b9038981c0410460821047780e140d8208b501ed8427c0d7e086102cb82b5c2135004f843981d241c9e024f07aa81294096e04af043681d5410ce075b043a8209c104a004f00288043c0c46028b058780a6c062e02a103a1829c401c20c1d016980b6c05ae02d9017a81d840ece0d090163828e4010e07230227845f417ea114d01774021e05820873041281d240c460b0f03a18038410ea0e4f043381d6c10da0755012780a2c053e029b07aa81bfc0e02071103a781c4c133a0c7504d981bd40f9e00870615810c40575010f80288013c10e6074907278093c1eaa04a5025b821b40eaa086703ad8267410ea0827041181eb4104a077100878401c0f9e0a9d03cb8099c05360317014f829c405ae0f5d016a81d0c0ece04150513828c401fa0461017a828bc121e0a5c8087c0144009e087303a48393c049e0f55025c81c4c10ce075b0380821d4104e07ad022780b3405d607430070837e40f9a010f039b810c421b502eb84138208c1fda02df86af84262059b0873043381d6c1c9e027700288013c0e92024f07aa821d4104e0823040e81eb4104a07d3007c83e541bf20e43015081d0c0ece04150518830c420fe0737065e80b2615ca0efd07e240146009e087303a48393c049e0f55037f81c040e22074f03898267418ea09b3037a842fc096e04af043681d5410ce075b043a8208c104207ad038e81f4c01f20ca30391801440ee20a9506fc8390c05360317014e81d0c0ece093b0462825d4144e076105aa844ec00920ab307c84014610e6074902278219c0eb60e4f043a8209c0f5a08250311845f417ea0a29083f81cdc1c3a07428027c21cc0e920e4f012783d540dfe0701038881d3c0e26099d063a826cc0dea10bf0257821d4104e0823041082094067e063507138342401fa004f038e8345405d602cd014d80a74156e08c504ba81c8c16aa113b00248113c16c20f9101be823aa009f087307aa8393c067e0d09007e8389c0e9206350127812e410da0755043381d6c133a0827041182094161e0743016f82c8408ca0c2b02278114c0862100700878099c059a029f0027832dc158e02c9002880f1a05bf087303a4818d41c9e0e27041282c3c0e860f55019f83424097204a5043681d5410ce075b039b81f3405d602cd014d80a84009e1137016f80bba009f029f03e681e74104a0749058781d0c0dfe0701038881d3c0e26099d063a826cc0dea10bf04138208c08f6117d02298401c196e0ac700288013c078e0b55089d8019c0fea0161000c8278a05df073707aa80bbc1a11) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17b83fd81f54049e082303d68209407260aa506508060c053a07c500bf83be40223019d0482403e610e6087500278234c1c9e07d5012783d540dfe0701038881d3c0e26099d063a826cc0dea10bf0850821b40eaa086703ad8209c1042081d03d6820940dca00f9080b83be41f420a9506ee81b840dbe073703b881c8c08ca0623046f8113c0902) (ReplayFast.packedGroup 1 0x21c3a5c01f2087500278234c1c9e024f07aa842fc096e086d03aa81c7402f6100706ee8010c1f7d))))
def a13 : List (Nat × Nat) := [(33,0xddc56807e83e01c00d106703241500a504c82140f2060024811807000a), (39,0x3f41a20c903c8180092040), (40,0x1f20e006082e40c0036), (67,0x12807e83e41c00a805001e40e2068030010006a008), (124,0x3f41a20c906081e40c0049), (134,0x5922be846013007902c0104028008), (135,0x3a01820b5054829c050027), (136,0x129036814009a045018008001c008), (349,0xddc12c07e830417a0ac038813406a029), (352,0xb2457d08c02600f20580208094010005), (355,0x1fa0f807002d00fc0790300160092018), (367,0xe805b82b41520a2049022010c028), (373,0xe8068830416e0ad0548288124028)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82501ac82d7c14560c09003c81d2402120a50801ac21cc0086076f07278093c1eaa06ff038081c440e9e071304ce831d4136606f5085f81294095e10a1043681d5410ce075b043a8208c104209a3001a81c740fa60ef1008480a6c053a02a9003c801ec009e0d5307c8838d40e7e076105158287a009f0823040e84264214a0dbb03c183fc2006b0873038081bfc0dea10a1038881d3c0e26099d063a8268c10ea004303b782fcc1c9e086d03aa8098c049e0f550411820840f5a0825001a81f4c0daa0ef1008480834062e02ab014f809bc0e7e0a65017a81d2417e20761002783bfc16a9004f84ce8401c0fa6075501318340c007e031f069e400d610e6004303b7812e41c9e082704118013c0e92003503e681cdc15d204330063400d610e6004f03a481c040dfe06f5085081c440e9e071304ce831d41346004303b78393c049e04b904d9821b40eaa086703ad821d4104e082303d683bbc0556029f001a81e840f8207bd007e81cfc08420fe907ff80f04200e10a508428053c02320ec1063f403f610e6004303b7821d410da075507278093c1dde029f05f98098c1eaa06ff038081c440e9e071304ce831d4136606f5085f812e4104607ad0106846fc0d7200f901c38429400020cb4807cc34c4200d003584398010c0ede0875043681d541c9e024f077780a6c009e0749038081bfc0dea10a1038881d3c0e26099d063a8268c17e6026307aa826cc217e04af04338208c0f5a00f9039f8083401fa0035034a8000416aa0e970595835ec200d00f98439821d40086076f05f98393c049e06ff038081c440e9e071304ce831d4136606f5085f812e410da0755043381d6c104e082303d6810841fd20fff01e18401c2132039f03cb803d61dea07368027c21cc0e0206ff037a842840e22074f03898267418ea09a3043a8010c0ede0bf30727821b40eaa0263012783d54136610bf025c8209c104607ad03ea83be4209607c5014d809bc006e06e50082800641cae0743039f8107421d50043843983d540dfe0701038881d3c0e26099d063a826cc0dea10bf025c8428410da0755072781eb4009e07d5007c8010c13460b6b00bd806fc01ea1099085281e04029e07930780808cc0736073f002a840fa01eb01bf00bd803d410e600f9002182dac0972082700278412c10ea08d3072781f54049e0f55037f81c040e22074f03898267418ea09b3037a842fc095e10a1043681d5410ce0823041081eb41d2e0d7b039180e1c16560091069680d94021901bf80bd821cc01f2004305b5812e4104e004f0825821d411a60e4f03ea8093c1eaa06ff038081c440e9e071304ce831d4136606f5085f812bc2142086d03aa8219c1046082103d6806fc1d2e0d7b039180e1c16560091034880432037f017b0439803e400860b6b025c8209c009e104b038081bfc0dea10a1038881d3c0e26099d063a8268c10ea08d3072781f54049e0f5504d9842fc094a086d03aa8219c0eb6082303d684264214a014f03c983bd40e6e0c85034b800dc0302029b04f3805fc032f01bf080b405ee10e600f9002182dac0972082700278412c0e0206ff037a842840e22074f03898267418ea09a3043a8234c1c9e07d5012783d54136610bf0252821b40eaa086703ad8208c0f5a071d08a1805ec213210a500a7839ec02fe073700af83da40ece013b056681d0c032e01bf080b80a6c053a004080cbc1d540f26071d037f81c040e22074f03898267418ea09b3037a8384413ce004080bdc21cc0dea0701037f842840e22074f03898267418ea004304d181c741c9e024f002781f54097208270825803e416d609b307aa8450c10ea08d3085f821b40eaa086703ad820740f5a0d53074b805841cfe107d06078317c235e0737009d81d0c033a019507a783e1c05220d1d0663403d610e600f9002182dac0972082700278412c0e0206ff037a842840e22074f03898267418ea09a3043a8234c1c9e07d5012783d54136610bf0257821b40eaa086703ad8208c104207ad036a804140efa079905aa835ec0e46105101c382cac0e7e0091034a845020087004f043981c4c0e0200430083842640f0200f5036a8041201eb087304128010c0d6604b7041181c040e26004f0083842641efa0743037a81bfc0e22074f04ce831d4136610a5007a821d411a60e4f03ea8093c1eaa10bf043681d5410ce075b0413820840f5a071d072e81c8c02f610750715811540ec2076706338060c05521157077c81bbc07b5017b843981c7410da0755037a81bfc0e02071103a781c4c133a0c7504d98041c214a079300a7842640d6600f5072781f54049e0f55085f8219c0eb6082303d6820941d76073f00c1801141a6e0e7300bf81d840d2a0cf08083c1acc01ea0e4f03ea8093c10e60f55037f81c040e22074f03898267418ea09b3037a842fc10da0755043381d6c104a077f03fa8354c1d2e0161008181c74020e041f03a1830e41d5a119b00138060c0ece0e35066181d82020f0873008181c7410ce075b06a9805841d2e07f50359803d410ea08d307278093c1eaa06ff038081c440e9e071304ce831d4136606f5085f812dc2142086d03aa8208c0f5a082501bf80e041fc60695049c81a6c0ec20e8d00a5838d40e8601f501868075c0552037700f38078c05fa0ef903b38065c03f601c68081c1acc097204b704138208c104a06d5021c8361201eb04b9025b812bc10e6071303808209c1046082500838040c06fe071d089784764078100438027812e410e6071303808209c22b6109900218041c020600f5038e843a40e7d0043843981bfc0e02071103a781c4c133a0c7504d981bd422b610a3084c821d4009e08d307278093c1eaa10bf0257821b40eaa086703ad8208c1042004305b082acc12720761017a80c341c690043843981c040e26115b084c821d4009e08d307278093c095e086d03aa826741046082103d681fec00860eb3059580e440e7e0e8508034010e10e6086703ad81bfc0e02071103a781c4c133a0c7504d981bd422b610a300b08010c2131) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x86d03aa8393c049e0875038e83bc40552029d015580c5c0fa6003505f98098c1eaa06ff038081c440e9e071304ce831d4136606f5085f812dc095e086703ad8208c0f5a0825002784264214a014f0681805fc0462022900af81d840ece035f0802840441c5606b3017a4013e0e3a06ff038081c440e9e071304ce831d4136606f5085f8208c1042) (ReplayFast.packedGroup 0 0x13e0ede))))
def a14 : List (Nat × Nat) := [(26,0x1a20c904c01e40c0049), (33,0x1fa0d106481e40c0049), (39,0xfc07003441920b505401e40c0049), (122,0x78038015c08003881a00c00500278080018008), (124,0x37704b015807d02680d4060024), (129,0x7c83441920a904c82140f2049), (131,0xf9068832413208503c8180092041), (203,0x2e00f003c81c40d0050027811c08200f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf3008d833341db1011583a481c4c133a0827041181eb4104a03c1087481fec070e073f080381e5c02360ed904f581f1406fe0b6a8019c21cc1c9e04b9001a81db4008606ff038081c440e9e071304ce831d4136606f5085f812dc2142086d03aa8219c0eb60827041181eb4104a003303648085c078603c103be81e040f320161035d82d541ffe0387039f8401c0f2e011b076c8277c13d60699004ac1f1416cd003384398393c0972003503b68010c10da0755043381d6c10ea08270411820740f5a08250083800cc0e6e0279008a80954052e02ad004a8016c00b20fc503a183bf4189e076703b8805ee02be1090804ac0454104e0873038981c040972017b084f8015c10ea0e4f043381d6c00660737013c800d40eda00430412821b40eaa010703d680954052e02a1015681e741046081d004a841fc1e7200df03b880e1c12c60bdf084c81d0c147a076680bdc21d41c9e0873043381d6c00660737013c812e4006a076d00218209410da0755008381eb4022a0255014b80a84055a032f03ce812dc0dfe0701038881d3c0e26099d063a826cc0dea082700368025420fe1181079c811fc1462063b03b881b1c0ede096305ef81d0c0ece03a302f08428c0bf20161036880704026303350191404561c9e0873043381d6c00660737013c81e74104a086d03aa800d40eda0107025c8010c0dfe0701038881d3c0e26099d063a826cc0dea10bf025b8428410ea0827041181eb4078603c100ba80454213210a507f682014029e079303a182d9c02f60625031d81dc40262092080bdc1bd40dfe0701038881d3c0e26099d063a826cc214a073703b68209c104a047708c0817d4012a03fd039f80154000209c2808ac21cc0dea06ff038081c440e9e071304ce831d413660033039b8209c104604b901e1805d407820e4f043381d6c04f20825043681d54006a076d00838010c096e087503d680e44070e00df083f804541242063b023b405d6074e006780338428a022b073703b68209c104a047502fa817dc1e9603fd044b822840e860f1d0032c0194020707f5078b4037e10e6086d03aa821d4104e07ad0412811fc1462047903b7818ec18460d3a8019c21cc1c9e04b9001a81db40086086d03aa81c4c10ce075b0380821d4104e082303d682094006606c3013c80f0c078210db01f481ad408fe0479036c818ec1a7500338412821cc1c9e086d03aa800d40eda0107025c8010c0dfe0701038881d3c0e26099d063a826cc0dea10bf025b8428410ce075b041382074006609a3008181fd41aa60e9700b08037c0ede0115012a803fc14b20743022f828d4073a0c3101f8822ac213e085d035f8046607a60f60808ac354c0fea071304ce81c04104e082301e180f0421b6097307ff80e8407220743039f8006413be00f8806fc1db4104e08230412841ec189a062b039f830ac23020ac103b881d0c05ca0019006f82c9c07420109802e80f0a020f0267013181c8c15be076e8081c21cc0dea06ff038081c440e9e071304ce831d4136610a5025c8426421ce082701cf8427c009a0e4f012a821b40eaa079300a7800d40eda0043085f812dc095e07ad007f80aac196a0125068181a440006073f0367840e40ec100ff8727821d410e607ad041280a44126e00fe8019c21cc1c9e04b9001a81db4008606ff038081c440e9e071304ce831d4136606f5085f821b40eaa086703ad821d4104e0825001984264214a10e701cf809540d42092d0823801340d2211fb065a81dbc1d9a02630081400ce10e60e4f025c800d40eda0043037f81c040e22074f03898267418ea09b3037a842fc096e04af0850821b40eaa086703ad8209c1046082103d6820940fea0d53074b83acc02c2073f00198095402f20175086e80f0c12e6039103fd8401c07420743082381e5c04ce0fc104f88277c13aa07c103de82b1c01c30ee50027c045418fd003384398219c0eb60d5300b083a5c1c9e04b9001a81db4008606ff038081c440e9e071304ce831d4136606f5085f821b40eaa087503d6803840ede1173004184114200e077103b081e5c04ce093700a5827b40552004f0019805fa01c308730727812e4006a076d0021821b40eaa086703ad821d4104a02630070822dc02071071007fc18ec01fb0c2b03b84038610e608210411812bc1d66073f043381d6c1aa60161074b8393c0972003503b68010c0dfe0701038881d3c0e26099d063a826cc0dea10bf043681d54104e029f002781a84078210db0063c0e4401f1004f83fa812e4096e082304128411c070207fb08df824b40d2e006d04f14010e104e082303ea81f340e920737021982ba2006b04b90727821cc104e0823001a8013c008607d503e681d240e6e043105744010e009e00350439821d40086076f05f98393c10da075501318093c1eaa06ff038081c440e9e071304ce831d4136606f5085f8428410ce075b03d6820941dde03170154803f40e7e02bd00638354c02060e35010680bd40ec200ff07f14031e10e6004303b7803f40e7e02bd006380aa4062e004f001a821d417e60e4f012783d540dfe0701038881d3c0e26099d063a826cc0dea10bf025c8129410da0755043381d6c104607ad041284264214a0db700a781d0c02fe00e100af80bd40ece06b3021c8290201fb00c701558013c006a0e4f0439821b40eaa004303b78098c097204af037f81c040e22074f03898267418ea09b3037a8209c1046082103d6820941d660429084c8429407860d030402808a41bd207608063c0aa4062e004f001a821cc10ea004303b782fcc1c9e024f07aa81bfc0e02071103a781c4c133a0c7504d981bd4217e04b702578219c0eb60823041081eb4104a06d50350822c40e7e0eb3021482f54213210a5052081d8418ce07668027c00d410e60875002181dbc17e60e4f012783d540dfe0701038881d3c0e26099d063a826cc0dea10bf0850821b40eaa086703ad81c740fa60ef1018b80a740552004f039f8300c11620b55089d81acc020e0e3503a4847040ec1004f84398010c009d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x823041081eb41d660a1f04d182dac0ec2010100a58086c183e017e80ebc21cc1c9e086d03aa81bfc0e02071103a781c4c133a0c7504d981bd4217e04b9001a81db40086025500df8219c1d2e04af085081d6c1046082103d68401c04ce01c1039f83acc143e09a303b08467c04360e3480e0c03cc007a0ccd04bd406fe133a038b01c381cfc200e) (ReplayFast.packedGroup 1 0x1e780c08450203c704af05b081a441c9e0255043981d240dfe0701038881d3c0e26099d063a826cc0dea10bf0850821b40eaa))))
def a15 : List (Nat × Nat) := [(25,0x3441920c105c02a40c0049), (26,0xd106481e40c0049), (33,0x7c83a01c00d105481c40c0031), (39,0x1bb8afa0a202d010807a035016808803c01c), (50,0x39816c0ae053821406e02f), (51,0xad00a704300bc04e00a), (74,0x5922be83601700a004b0220082021), (99,0xddc12c05602a414a08503e813406a030), (111,0x7c83441920c105f02e015806e0300100060024), (112,0x6ee2be85301980a2036014009a04402100f406a02d011007803800c), (126,0x10007003041700af05001f80c0040), (127,0xb803e41a20c906082e015e06c0340180080030), (129,0x1cc0b6057029c10a026), (131,0x1f20e006082e0140071036818009a040), (132,0xe805c02c01520a604400dc04e007), (138,0x3a01c00d806883001700a904281c40c004d01800a001c008), (140,0x1d40bd05d02ac14a02a), (152,0x2f80fc04001fc0fa074036017c07e03c), (186,0xad00a905380bc04e00a), (189,0xa703380fe057028013c09202f), (223,0xe0054829410a071034018009a04101800a404c008), (224,0x2b00d8068026810406a03001680a404c008), (235,0x3441920ac05482140c004902080a404c007), (241,0x3441920c005a82a4148085030012408c029), (243,0xa482600b004101a8064028008)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75b043a8208c1042007b003e810bc145605f7083d82d84143e076f01ac81d84069609a3010d822dc05520e34807dc21cc00de073f043381d6c0dfe0701038881d3c0e26099d063a826cc0dea10a300b0842641d2e0e4f000181c7404aa07d3001a81db4217e04af0850821b40eaa08230410803ec00fa0a2b05b08287c06b2076104d18086c15a60e3503a182784020b05e1000dc006c0ecd00fb8439801bc0e7e086703ad81bfc0e02071103a781c4c133a0c7504d981bd421460161084c83a5c1c9e0003038e809540fa6003503b6842fc10da0755043a8209c0f5a029d04ed803cc0ee20277049b82a741e7e0081813481c8c1c6e076e8037c21cc10ce075b037f81c040e22074f03898267418ea09b3037a8428c02c21099074b8393c0006071d012a81f4c006a076d085f821b40eaa087503d68209415fe01cd00c180a7413b6001d04828020404d20267013181c8c0ede006f007981dc4152608b900c980d0402fe0749001582b7c086e070a8037c393c10e60003038e809540fa6003503b6812e4096e086703ad841ec01f6006f008281d0c083e041705b54041610e6076703918219c0eb606ff038081c440e9e071304ce831d4136606f508518058421320e970252812dc1c9e08270411820840f5a0825000c8009c0e16038302888144c0ff60353043e8250c212e056502b3823d40ee10081843981bfc0e02071103a781c4c133a0c7504d981bd42146109907278000c0e3a025503e9800d40eda10bf025c812dc10ce075b043a8208c0f5a0825014880a5c126e0279013d81dc40e6e06270079817dc0bfe00fb01fd801bc0ece010503a180064004e070b004080e0c1986043701ae81d840e9202cf06c040416083e0bb705b5401be0e020713084c81dfc0dfe071103a78267418ea09b3037a8428c0e3a119b000d81d0c083e070a800ec21cc0dfe0701038881d3c0e26099d063a826cc0dea10bf043381d6c21460161084c83a5c13b6029d00c1807341c9e0003038e809540fa6003503b6812e4094a04b7043681d5410ea07ad03cb800740e16006f014880a5c126e0279013d81dc40e6e00810079c17740bb60743001281d9a0103076d03b88189c0e160723037f81c040e22074f03898267418ea09b3037a8428c21320827041182084104a05f702ff810dc083e074903a180d24004e002503b780e0c0ece05c503fd83934224d006f83ad81bfc0e02071103a781c4c133a0c7504d981bd421460161084c83a5c217e019d00cc805fc152601c703b8807e419d6076702ed84632003b06ff038081c440e9e071304ce831d4136606f5085f81d6c21460161084c83a5c13b6029d00c1807340eda0dad000c800740ece074302f08144400ae017f010d81d8400d2026300cc81dbc1526006d849f81dc200d3076d02f080a44126e077104978189c0ede0bb701a481d2200af029d00e681d6c033a0195049b8071c19d607708001c21cc006a076d037f81c040e22074f03898267418ea09b3037a842fc097204af0850821b40eaa086703ad8393c104607ad00218000c08660439021d810ac083a09a305b581cfc0e86005700348426421460e9700b080064139e09f1001c81e5c00120b2b0391401a600ae0873001a81db40006042b039f810cc08720b6b038081bfc0dea10a1038881d3c0e26099d063a8268c0e92043b0727812e4008609b3085f8129410da07550411820740f0201bf00344015e10e6003503b68000c0856073f0219810e416d60701037f81bd42142071103a781c4c133a0c7504d181d24087609b3085f8129410da075504118207400ae078101d3801a622760105078a8053c0f260001002281a5c17dd00578439800d40eda0003020e81d0c0856073f0219810e416d607490727812e4008606ff038081c440e9e071304ce831d4136606f5085f821b40eaa086704138208c0f5a1099085183a5c00ba006901e3800ce07220387080381e5c04ce0d0e8001c21cc1c9e04b9001a81db4008606ff038081c440e9e071304ce831d4136606f5085f812dc10da0755043a8219c104e07ad001981d2400ae0003084c8428c1d2e0115012a801b400de005d084f844cc0e860387039f8401c02360797013383b64195a029f01a0807d400e305dd03b84000e00ae0873001981d24006a076d037f81c040e22074f03898267418ea09b3037a842fc097204a5025b812bc10da07550727821d4104e0823040e81eb40f0203a7089d8041404ca109f078a8053c0f2602550038801bc0d4207c5034b82fbc0d220001000181cfc0ec20385047e8173c200e0351027c81b3c1b5d00578439800cc0e920e4f025c800d40eda0043037f81c040e22074f03898267418ea09b3037a842fc094a04b70257821b40eaa087504138208c103a00f303c0844ec020a026500a781e4c04aa06a103e280404037e109f078a8015c0d2e008105f780214053a069100008000c006e01f5039f81d84043205cf03b38072e0a0e04fa80dfc21cc0e26071103a781e0422760e4f03d680e7c043d00f38439800cc0e920e4f025c800d40eda0043037f81c040e22074f03898267418ea09b3037a842fc094a04b702578428410da0755043381d6c10ea0827041181eb4104a1099085183a5c02c20115012a806fc213e0b6100eb81b0403c6073f00798072c0e160fe301c081d840d2e09e304f0838d404260767048b81d0c03ea06d302ed83a2203eb076d02fb841ec06a20ecd03b74072e01e60691012a81d6c0dfe0701038881d3c0e26099d063a826cc0dea10a300b0842641d2e076d085f81a840f8a014b03b08072c0432076700fa800e422fe069703a181784042f05f900fdc13c40a2501f5837f81c040e22074f03898267418ea09b3037a8428c0eda029b04e7800640e86039d02f081cdc0bee035107d04072e0dfe0701038881d3c0e26099d063a826cc0dea10bf03ad8428c02c2014b03e2842641d2e077f03b684504030201cb014d8279c139e017f03ca8065419aa001b054980a440ece077101a8824720297014b010d8079c02fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d048281d6c2146016104ed80a740306006f039f80954006a076d025c812dc2142086d03aa821d4104a09a305b5836b40032002b03e2810940ece0743071a8041c00d20760807dc03ec10e6006f039f81bfc0e02071103a781c4c133a0c7504d981bd42146109907278000c0e3a025503e9800d40eda10bf025c812dc095e10a1043681d5410ce) (ReplayFast.packedGroup 0 0xcc1d3c133a0c7504d981bd4217e))))
def a16 : List (Nat × Nat) := [(1,0xd106482a40c0049), (12,0x4a41c00d1067032414409804902180e20600280124060029013008802400e), (13,0x1c00d6030006402e007), (14,0x948344192086030012404c00d), (25,0x6ee054829410a0710280134082035018008001c008), (43,0x4a41e00e006f83380e2068030014009a04602280c001c00d), (52,0x5c01e00e807003601ae0d505b81e00e206c03401800a0030), (54,0xfd07c83a01c00d706a81f80f0060), (55,0x344192086030012406a026), (56,0x1f20f707002dc0fc060), (64,0x1c00b505802140f8071036818009a02c), (121,0x3fc1f20f7070018002e007), (125,0x4a01a20c90430180092026), (130,0x7c83dc1c00b7030006402e007), (165,0x4c01a00aa050026812408c04101a8064028008), (223,0x3441920a9053821c0c00410180098040008), (229,0xf707a03601ae0d5062025c128054), (250,0x2e00f607803a01c00d805c01e00e20680300134082029), (253,0xf607a83601ae0d5063025812a056), (267,0x7c83d81d00d806b835418c0b804b02540f0056)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7504d981bd4217e04af05158104c16c2021f014d83eea00df001900008393c10e60003038e809540fa6003503b681bfc0e02071103a781c4c133a0c7504d981bd4217e04b90252812dc2142086d03aa8219c0eb60875061c8443400d60e0d002f8354c1f8a113b001f801340f060ebb075e8053c0f260f5300dc801bc06e6007b04d182dac1ed2040700eb83e2c230a05ff03b880a6c0c42023103b7401be000204a50001821cc10ce075b072781c7404aa006b037f81c040e22074f03898267418ea09b3037a842fc1c1a0ebd07a981eb40ece006f03e280864011a017e8037c21cc10ce075b03b38057c000204a500018393c0e3a0255003581bfc0e02071103a781c4c133a0c7504d981bd4217e0e0d075e83d4c006a076d025c812dc10da0755043a8208c104a070b083a801bc085a0761010880aa4042601f5011880ba40ede0201083c808fc0c42077080dcc21cc0e460e4f000181c7404aa07d3001a81db4097204b7037f81c040e22074f03898267418ea09b3043681d540dea086703ad821d4104e0823041081eb4104a0425054681b7c00f6076700af809140e161075003781d840372021101548084c034a01f5014b81b8c037a02008122c42fc0f8a06b1010c8450c02fd007b843981bfc0e02071103a781c4c133a0c7504d981bd4217e10a101b98087c1346029b03e284612003300010727821cc0006071d012a81f4c006a076d037f81c040e22074f03898267418ea09b3037a842fc097204a5025b8428410da0755043381d6c10ea0827041182084103a082503a48006400f60233056984514221a006b05618017c1f8a113b0391801340f060045039b83c540e7e0947062681094151a044903b78041c08ee08eb023f824d401fe063b03b8841fc107a1109044780cf405360a6108c2817e40f8202e5062a83ba20467087303a4800041c9e0003038e809540fa6003503b681bfc0e02071103a781c4c133a0c7504d981bd4217e086d03aa8219c0eb6087504138208c103a07ad041281d0c082e0c4f008381dc4126e02a9007281e041dfa113b0075c1d9c029e017e8072c393c10e60003038e8095410ea086d03aa800d40eda082503a48105c020e07d303d68209c189e0771049b80ab4065e086703ad809dc000204b9025b81bfc0e02071103a781c4c133a0c7504d981bd421421099085183a5c00b60abf05ef81cdc048a07670560830c40bc2062b031d817e40ede0f4d061180c8c0642022f062a401ee0032087303a4800041c9e0003038e809540fa6003503b6812940dfe0701038881d3c0e26099d063a826cc10da0755037a8219c0eb60875041381eb4104a069f021b8041c00f60743062781dc404ee09370156801f4213210a3074b8016c17be073703b38117c2029007d84118207406e20f14803dc21cc1c9e086d03aa800d40eda082503a4810dc020e0019000081a7c0006071d012a81f4c0dfe0701038881d3c0e26099d063a826cc0dea10bf043381d6c103a07ad056981abc1f8a113b075f83744029e00ff03b380aa402fd0019843981d2400020e4f000181c7404aa07d3001a81db410da0755038881d3c0e2608250385810dc020e001903a18017400b20fc5089d81cdc1f5a00ff039f80aa400dd0019825b8208c10e6070b041281d24006a076d021b80e041c9e086d03aa8041c0006071d012a81f4c0dfe0701038881d3c0e26099d063a826cc0dea086703ad821d4104e07ad06e980ddc189e109908518339c0ece0771074b808fc04ee08cf049b400061c9e0873000181c7404aa07d3001a81db40dfe0701038881d3c0e26099d063a826cc0dea10bf025c812dc10da0755043a8209c10420825000c81e0422760001057f801ec00fa0a45039f810bc14560723006581d2416b60a8d022481dbc172208eb023f80f84110e08830447821840bf20405020483d8c0e8606db00758179c1c56070a8065c208c104a0101007281c2c1efa07428000c21cc10da0755038981c440e9e001903c0844ec029e07f507278000c0e3a0255001a81db40dfe070104ce831d4136606f5085f812e4096e04af043381d6c10ea08270411820840f5a082500d780354053a00fb039f801141b8a0d3700008003400260761038583df4208e037f05a080e0c0e860749021e81d9c06ea036b0706808c40ede05c705fb82eac09f2054502a38425c155a00cb02ff818140e46060705554032e214208ad017483c2c019601df009684382046303490766403ee053a018300a0821cc10da0755038981c440e9e0781089d8053c1c9e0003038e809540fa6003503b681bfc0e02099d063a826cc0dea10bf025c812dc2142086703ad821d40f5a00fb04d1805fc0ece021f02178101c084a041303a482dac0e8601d705a6817fc0ee20351031083b8a043f0e4f04398000c0e3a025503e9800d40eda04b9025b821b40eaa086703ad821d40f5a082500f181d24020e01f9814b803fc1aa901e383e981db403ea05db03b88064e068208b880bfc057c0432017e807dc0a74030601410439821b40eaa0713038881d3c0f02113b00a78393c0006071d012a81f4c006a076d037f81c04133a0c7504d981bd4217e04b9025b8219c0eb6087503d682094085a006f007d805fc02be076700c9807d4020207c503588075e0bc205db00e3c1d0c169a077080c9c393c10e60003038e809540fa6003503b6812e410da0755043a81eb4104a074900838408c022b093703b84041e020e0748807dc08640436076706fd81d8200df0873001a81db4085a086d03aa81c4c0e22074f03c0844ec029e0e4f000181c7404aa06ff03808267418ea09b3037a842fc10ce075b041181eb4104a0a41083a81d9c0ec2002d80af800760426017e800cc393c10e60003038e81f4c006a076d037f81c040e22074f03898267418ea09b3037a842fc096e086703ad8208c0f5a0825084c8428c1d2e0161003781cfc01f609db000e824140032002d0015c10b4149d001983d68393c10e60003038e81f4c01f60867038081c4c21320e97037f81c440031) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x79003d81cfc156e004905b0800240296003b001c8086c1afd014b8004821cc0e4607c5000181c7402020e4f012a81f4c006a076d037f81c040e22074f03898267418ea09b3037a842fc0972086d03aa821d4104e082103d680a6c043e023101be81dbc0296009103b080d0400d9007b84398000c0e3a003503b681bfc0e02071103a781c4c133a) (ReplayFast.packedGroup 0 0x4c1d0c00320e4f012a81f4c217e04af0410804040f8a))))
def a17 : List (Nat × Nat) := [(0,0xd10648180092026), (4,0x56809403801ae0d106482a0110085030012408c036014806402c00a), (12,0x2500d10648180092040), (14,0x148034015c0aa0500248118088008), (21,0x7c836016a0a004c822010a018), (22,0x148034015c0aa0500278124088008), (55,0x2500d10648180092037), (62,0x1a20c605b8298132087), (101,0xf907003601a20870300104072029), (114,0x3441920b70430180092040), (117,0xa403801ac068030014009e04d0248064010005), (125,0x4a41a20c905a821c0c0049), (131,0xf907002e0140071036818009a040), (138,0x2e00fe07803800e206c03401800a0030), (191,0x148034015c0a004f0248110032008), (201,0xb803c00fe071034013c082030), (227,0x5001fc0e006002d80e206002080e0060020), (235,0xa003e41ee0e006b83000e206002080e0060020), (241,0x5c01e00e807003601ae0b803c01c40d00600278134082029), (252,0xb803e41e00e006883241820b803881b00d0060028013c080030), (271,0x5c01ae0d106482e00c0049), (280,0xb803c00fa0710340134082029), (281,0x344192060024810006c019)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x109702da825ba01d70e4f03ea821cc0e0206ff037a842840e22074f03898219c0eb6099d03d6803ac18fe0dd90096833da01d7087303b0821b40eaa086703ad81c041c9e0827041081eb40f76056b084b814141d0604ff013383e6a01cb0873038081bfc0dea10a103b081c2c0e86003501ab8269410ea0e4f043381d6c00de0771083b81cfc01b607d5038981c440e9e113b0009814b41f8a099d063a821b40eaa08270411820740f5a082506e881d9c00d60b67078a810e4093e071d068280114039a00bb0644808d41c22079b063f81eec046e018b00e4809ec1a3a00d5867f8021608d610968035c21cc0e16081d07e2837440ece087507278219c0eb6006f03b881f540ec20743001a80d5c20ee073f038981c440e9e113b0009814b410da075503c98354c0f5a036b050780dec0032006b056a401be0faa01928035c21cc0ede05c7039f81d0c01b6074f04ce8265c132a09930637821b40eaa0713043381d6c0e020e4f043a8209c103a0621086a801ac048e05fb02c58160c05d2071d0682831ec1cbe0045005d816d419120cff04d0401ae104e081d03d68405c1df20279013d809a419fe06110034c14d4212d0063843981dbc0e160761083b81cfc01b60e4f03ea800d406ae0713038881d3c22760013043681d540f260fc506a98219c0eb6087504138208c0f5a011d03e183e2c0ee2062100318050411d20b45068281cdc0872058b01cf82ed41a4e0ef900cd826d200c70873072781c2c0ec21077039f8036c10ea086703ad81f0c1f160771008e81dbc0b8e07d5001a80d5c0e26071103a7844ec0026052d043681d540f260fc506a981c040dfe06f508508267418ea082303d6820941432013d046983d3c02560737003182d9c0872071d068283b0c008a0e73005d827cc11ce015b00cd8028c05a202970138809cc11d9006383108171c0a5a0827040e8201406f603ed0123817ec0b6a003b82c1831ea006b0873038581d8420ee073f0296821b40eaa0713038881d3c2276079307e28354c10ce075b0727821d4104e0823040e81eb4104a104701bf82d0407060749021c810f40ece080701b58283c100a07d50706834140e3a014100d780354011e00bb0022808c40ede0009000c8000c0f6a011d03e18003411ce013d04f9827041e9e00bf00cd8347420d9001983df804b40f36024104fc4000e10e6076103b78171c0e7e052d043681d540e26071103a7844ec0f260d53000081c040dfe06f508508219c0eb6099d07278209c104207ad063f81eec0316000302468256409f2058302a283e6c192e1097013383a0a0013087303b08171c1c9e074903ea80dac0a5a086d03aa81c0410ea0821041281ee41702012900508044c068208d306dc834f40ee202e9072c824bc212e04ad05d54000e10e6076f038e81d240e7e0761043681d540e26071103a7844ec0f260fc5038081bfc0dea10a104ce8393c104e082103d682094034e01a502a3809a404ce04f9027e81c8c16860e5906e181eec11020c7f030880d4417010001843981bfc0e02071103a781c4c133a0c7504d981bd42142086d03aa8219c0eb60e4f043a8208c103a07ad0257812dc094a10bf001a81db40006071d03e9809540002000900d780a740032070b001d81d0c00d6005d002f8354c1f8a113b078a803ec029e079301b581cfc008a0e730006834dc00260761082381d240462076f02e382eac09f2054502a38425c034e07b900c58376418fe079b0708400ee10e60019038580024053a018307278000c0e3a0255001a81db40dfe0701038881d3c0e26099d063a826cc0dea10bf025b821b40eaa086703ad8208c104a0f7d045e8107c213210a301ad8087c0ec20faf03b3400660012029d00c18393c10e60003038e809540fa6003503b681bfc0e02071103a781c4c133a0c7504d981bd4217e04b9025b821b40eaa086703ad821d40f5a006303a1808cc0076001903e281e64083e0905010f807d40ece05dd00bf81dc4033a09368031c002400020e4f04398000c0e3a025503e981bfc0e02071103a781c4c133a0c7504d981bd4217e086d03aa801ac00ba0d5307e2844ec01f6014f03c98016e1fce073e800cc0024053a01cd0727821cc0006071d012a81f4c006a076d037f81c040e22074f03898267418ea09b3037a842fc097204b7043681d5410ce075b043a81eb40076078103cc80584003200e5010c8086c046207c503b381d840ede09050034824fc03320049854981dc20077000900c1800041c9e0873000181c7404aa06ff038081c440e9e071304ce831d4136606f5085f821b40eaa086703ad8208c103a07ad07e2844ec1b760a3d0075400de02fe0766800cc0024010a000104398000c0e3a06ff038081c440e9e071304ce831d4136606f5085f81e040f1600e5008082622001300010727821cc0006071d012a81f4c0dfe0701038881d3c0e26099d063a826cc0dea10bf043681d5410ce075b043a8209c103a07ad000c801bc0e86000903b38057c0076010103e2808640092114300bf8053c2276078b00318016c235e0037039b8067405360297049b801ee1a3a0079823481dc200930e4f04398000c0e3a025503e981bfc0e02071103a781c4c133a0c7504d981bd4217e0019001d8040400f2000903b3808640f8a006f03a180004094a04af043681d5410ce075b0411820840d3e007d034e8426421460b61055980d740ec20d9d00c0838d200770873000481d9c00de0743000c800041c9e0003038e80954006a076d037f81c040e22074f03898267418ea09b3037a842fc097204b70850821b40eaa086703ad821d4104e0823040e820940e160f7d020f842642146038107f18018c00b60761039b8084c1c6a02a900fa8102c0bba05df001cc29cc0ee100098439801bc0e86003503b6812dc0e0206ff037a842840e22074f03898267418ea08230412800240e160377020f82d9a00130001043981bfc0e02071103a781c4c133a0c7504d981bd4103a0823000181c7400de0efd085181e2c10ce075b00b0800242131) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x713038881d3c227600130296821b40eaa079307e28354c00020701037f81bd42142099d063a8209c1046082103d6820941012039f040280eb40e3a0d0505b3801141ce601af005d83224091a095902f58160c192e08d70075811ac0c3a027b01f380a5c04ce0e508075c21cc0ee2086703ad82e2c19d60761038981c0401d607670640828e418da) (ReplayFast.packedGroup 0 0x1d700db03ea800d406ae))))
def a18 : List (Nat × Nat) := [(0,0x6883240c0049), (1,0x29814007c83441920c606002d015e0a804f026412807c030015007403801b8078038006), (4,0xa004d82580fd07c83441920c004c825c128087030015c0a803b01c00dc06a024), (12,0x2780ae050027810406e03000f8058018008), (26,0xb803e41a20c904a01a00c005401b8060010006), (27,0x5201c00d603401800a004f0248110032008), (28,0xfe07803981c00ce05f02c015e0a604701c40c002e), (29,0x3fc1f20f707503a41920a2), (36,0x29c0fe07003380c0050027812808c00e), (45,0x1c00b405402100d006002200e006002900c8030010005), (49,0x5c01f20d106483000f8068030015008203700e8060010006), (52,0x3f41ba0d505d0278138092), (53,0x5a70b803e41a20c905b02bc14c09703e01a00c00540208060010006), (55,0x5c01e007f03881a009e041), (60,0x1c00bf05b82bc0fc060), (61,0x38016e0b0057829811c07e03881bc0c004f), (66,0x3fc1b40bf05d02bc138092), (106,0x3fc1dc0da05f82c015e0a604e024811c02e), (114,0x17007c83441920b605782980f8068030015008202e00e0060010006), (117,0xb804001fe0fd07c83d01e00e006a83441920b4057829c13207e03881a00c0054027810406e03500e0060010006)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d5089d81c74008a0fc503b78064c0a5a086d03aa8209c1042081d041281cdc0006033900d88093c0c42092f05c1831ec07a203cd04548425c200e0ac7022b83272049f0771013b80d041875005f84398354c0e26071103a7844ec10da075503c98393c0e9207d5000681cfc01b6071d002281c2c1f8a076f00c98219c0eb6081d03d682704136a09bd003f8302c00be073706e883cc40ece036b050780dec003200028122c21cc0e160fc500c9814b410da0755038981c440e9e113b03c98354c10ce075b07278208c104a0a41012382ed4171e076703b8818b4136e023f813b836d2027b08270411820940872038104028427a001b073f000681d240f86011d006d81c74008a09c104da8271c11ce013d003f408b610e6073f03a48036c1c9e07d503858064c0b8e058d0296821b40eaa0793000081c040dfe06f5085081c440e9e071304ce831d410ce075b041181eb4104a0959024f81264100e076705b38444c0872071d002282704136a09bd04e3826fc00fe0c89011a82d3413de077103cd824bc0bae022d01158151c09fe0233063f8047411ce013d805f804f2046707bb00efc077c1e15022b8111808ac18fd022d872781f5410e6086d03aa8209c104207ad05568067c0e46026901468087e22b203da8108c21cc1f8a0713038881d3c2276003503b7806e40e7e070b00c9816340a5a086d03aa81e4c1aa60743000081c040dfe06f508508267418ea086703ad821d4104607ad041281d840022021104ac8127c0932080703b382d9c07060439021b810f4131a071d03a482e6c0f6a004504de8271c137e0c89011a827bc0f36021b8745831fa04230873038981c440e9e113b07e2800d40ede01b9039f81d840022070b00c9814b410da075503c98354c0e860701037f81bd42142099d063a821d41046081d04128128418fa0883010882d9c1e2a0439021b810f41ea20f1b038e82e6c008a021984e08318a0423087303b081c4c0e22074f089d821b418fa08830443822541f8a003503b7806e40e16019302c6814b41aa60743032580dcc06d60a0f0402819cc0ece06490100810dc08720873039f81d241ac6066103288219c0eb6086d03aa81d8418fa08850877819a4112a06830448812840cca00110323819c40d0e0743054f8196c0b1a067d033a81dbc1836068b033181e4c000206670727821d40d02066b0336819ec104e081d03d68194c0e3a07d3006e801140cba09c104da826f400fe0059032c81cdc0422062105c181a3c0bfe02e903428084c0d1a0219032f8347407da067f0309818640d1206110307819e4045a083b02a58048410ba045901eb819dc10f603cf032b819bc0caa0644810cc11b40c2e06110307808b40242019f0146824c204270827040e82c4204230873039b81d24110a088303a18393c10ea08670413820740ee20a4707624080620f601f982fa80ba40bd205e680dcc21cc0e16019302c6814b40e8607130380821d410da08270411820941c560767083a810b41bfa018f03b08201418fa0899084f8221c11060e65083c841ec0c42096480c9c456c0ed9018f843981c2c00020e4f0411820941bfa080704ac83624174a118280a5c21cc0e1600010727821d410da0823041280e54070a071d07328095c0eda052d083a837f41a8600cb840382562006b0873043681d540e26071103a7844ec0f260fc506a981d0c0e16086703ad8393c10ea082303d682094006a031701558032c0a5a014b039f837f41c56107502168201c06d6080503b080dfc02ae001501aa8057c1396076f00c0808b4030601a500c7806e40e460397043981cfc0ede0723022a817240a5a019306f8406e6104e0823001f8066e1ee6071c80c9c21cc0ede0767000081c4c10ce075b0380821b4104e0821072880f6c10c608a902d08425c1a86095902be831b41f1a08af03068241c0c42024306e74060e104e082101348099c142e072280c0c21cc10da075507278209c104207ad05568067c0e460269050b4057e045208fa80a5c21cc0e160825043a8393c1f8a03170065814b4053a086d03aa81c4c0e22074f089d81e4c1aa6000104138208c0296038105c78201c100a015f02c58349c12b2016180ae8272a02bf071d00a7c1f4c1f59014b821c810dc087a0d0503a44032e0e16076d08ad83bec0ede0bf3081681d842056073f0715838940ece08ff03a4400d610e60fc503858000410da0755043381d6c1c9e08750413820740f5a003503b68456c0ede0263077783bc417e60ef903e681c74188a07490757801ae1a520736801ac21cc0e26071103a7844ec1f8a0d530385821b40eaa006b001a8032c0872042d021e81c740e7e0e53075d4032e10e60fc5003581c2c0a5a0713038881d3c227600010380821b4104e0823041280e0406fe080701b5820140196058b084f8256409ee0101844c831f201970873038981c440e9e113b000a821b40eaa0157043a8393c10ce075b003781dc40faa052d03c983f141aa6070103d681c74046200cb072281dbc1ce60723031081cfc06aa045502e4843540c1e026902cb816841df200eb863d817ea00d708730385814b41c9e08270411820940e92043701c08201400c607d3046881c7200c708730727821b40eaa0825008381d2410ce075b043a81eb403f100358439821b40eaa0e4f043a81f5404b60873043a8393c10ce075b003781dc40e160761083b81cfc0e8600db03ea814b41f8a070104368209c1046081d03d6820940ede05c70310801ac006a0063021b8119407020e1f01b582014089e10f5068e80396120202968035c01bc0ee207370706809e40872058b080b8091a006b0873038081bfc0dea10a103b081c2c0e86003501ab826940ede1077039f8036c1c9e07d5038981c440e9e113b0009814b410da075503c983f14133a0c75043381d6c1046081d03d68209401d60dd10035803940ece0b67078a810e4093e071d06828381c008a01cd005d803ee191202348075c21cc10ea0e4f043381d6c00de0771031081d840b8e070b083b803ac0e7d) (ReplayFast.packedGroup 2 0x70b07e28064c0b8e052d038081bfc0dea10a1043381d6c133a082303d68209400be0013088982d0406d60a0f040281d9c00320c7f011b8062c04aa000300db80cdc034a01a70127809a40a8e07df0310833cc09f9025583ce809e41c7a0c0a8001c21cc10ce075b03a781c040dfe06f5085081c4c133a0711063f808dc0f76073f03a48036c1c9e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x11027b826f41682038303b380dac141e0019010d4017e04560d208001c21cc0ede073f038981c440e9e113b038e801140e92024506a9821b40eaa0793072781f54001a) (ReplayFast.packedGroup 0 0xe0dea10a1043381d6c133a082303d6820940006))))
def a19 : List (Nat × Nat) := [(1,0x1d00e407003601aa0d1066032418c0c506002d01500a204c824810e08403e01e00c004d022010808203a01b80d40600240110070030012006002000c005), (6,0xe006002d0150084030011006e03000e8030010005), (26,0x68832416c0680300060010006), (47,0x37715f42980cc051016c0aa050027813408804201d008803c00c), (49,0x17007c83441920b80340180080030), (53,0x7f83801820b0054823810e071037818009e02e), (101,0x3a01b00c9062025c10e048), (114,0x2e00f0076833015807103701a00a0030), (117,0x2000ff07c83d01d40e406c02e0144078), (125,0x6ee2be85382680ce05a02880ae050027813408c04202080e006e0350120088042014), (128,0x1a80cc06282940aa005), (158,0x3e41d00d806882a41480a204c824810e018), (165,0x1a20c905a82b414a08704201a40c0018), (167,0x9402a00e206801b80d4052005), (175,0x14c06601f40e2055028013408800c), (176,0x171062821009a02400a0030010005), (192,0x2980fd068832416a06002e011004a00c), (193,0xfd070034416a071036818009a025), (199,0xd806883241880b504381a40c0018), (201,0x3f41f00e0064826410e060), (205,0x1c00b8058029811006001680a004a005), (220,0x1fa0d106482d816a0870348180030005), (239,0x1e40da06b034c0b6057), (252,0xf907b83d01e40e807303601ac0b805b01e00ae037), (256,0xfd07c83d01e40e807303601ac0b805b01e00ae037), (264,0xd203501a20c905b01f00f00600220060010006), (265,0x3fc1ee0d105782980fe02e), (268,0x15e0a7043821008803801b80c005202400a0030010005), (271,0x14007e83b01600ad052023010004101c00c0058020), (277,0xddc57d05101740aa04d02100e804401e), (278,0x1fa0d506883241880c005a029010e08403c01a40c004401b8060010005), (281,0xf206b034c0b6057), (287,0x17e07f02000fe07102b813c082037), (290,0x7e83a01aa0d106482e00f0060022010406e0350120060010006), (295,0x2fc0fe07001c40c005e02b813c082037), (298,0xce05401c40bc050027812808203701780a4048008)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x74f0389826741c9e08750413820740f5a001506b4808d413e2013b00ce8465a00470d1d014a400560f32016503c08009413ae09d9014482ef4038a0237012080634032a09f103e1804d41a3200d08001c21cc0e86070b000081c040dfe06f5085081c440e9e071304ce831d410da0755043381d6c1c9e087504138208c103a07ad041283f1422760793001a800340006078503c38056c02ae015d03b08148c031e0959039f8127c09320809040381d9c16ce0383007180d5c002a0439021b81c741cca074903e980924009a076f02e38008c0682035103b8817fc00b200d7039b82e0c01f6100705638050c039e008f005e801fc191200b5011a802fc18a100fb803a80f3407c603d30643831ea01af071d039f81c040dfe06f5085081d540e22074f038981d6c133a079d060580734017600fb07084016610e60e4f01a081dc406a2076f038e81f4c0e7e07130413820840f5a0137008d80484026607230565801d40e6e005906e4401d60b8e0821040e82094079a0c7b02d0832740c1e061505c64008e10e6076103d68219c10ea0e4f043681d54009a076f02e381c740fa60749039f81c040dfe06f5085081c440e9e071303ad82674104e0821040e8008c0226011b0090804740e460acb003a8035c130a01d5019b82d140f360737063f80f2c0f76023700c58425c049e01c902358347201af0749038081bfc0dea10a1038881d3c0e26099d041382074104a0b4d009d81dc40256012d07a7824bc0e6e0c7f01f680f2c0f7606190056c292c212d0075843981c740e0206ff037a8428410da0755038881d3c0e26086703ad826741c9e0827040e81eb4104a0dd9011a81eec046e018b019d8093c04aa092f039b80f2c212e0045823582e34007f061901f64008e007e00450644802d4014602d104768348c054e02ad0011401360e3a07d303a481cfc0e0206ff037a842840e22074f038981d6c133a0349008f800fc056e00450644802d4009a01d50153808d41a460f6b06be40136023e0bdd009c802fc1c5a02348022c051c03a60b810011400fe1af200ad00a38074c00470235009c400560e7e00e303b68456c04ba0e65077d80b6c0ede0431015e81d2405f60013808f83372001b0ba501298460a00070003001a821cc0e26071103a7844ec1f8a0d5303a181c2c10da07550727821d41046082104128008c0eda052d003a81c74009a000d0022800fc0e7e072300dc841d4085a018f03b0834340b9a089102fa817e422ce034b02f481902001b0e4f04398354c1f8a0713038881d3c22760023003a81c74049a0249038581db40a5a086d03aa8098c104607ad04128035c001a1075021681d8406fe0229000a841a2001b04a10727821cc0e3a07d3038581db40a5a086d03aa8098c0e26071103a7844ec0f260d53043381d6c10ea082303d6820940e7e000d021b8411c171e106904e5808a420e2076103b8813d40c4a05f48006c21cc0e3a073f006e8393c0fa6086d03aa81c4c0e22074f089d81e4c1f8a0d53038581c040dfe06f508508219c0eb6099d043a8209c103a07ad03a4800340692011f07a4834d40e6e001301b980dac141e080503b380064233208fb0760831fc1a3207b9009483b2c1af20e6700a180c6c04f600f904fd803c6079e03ee8009c03741046082501c183cc400260218806bc393c0fa608730385814b410da0755013181e4c00020701037f81bd42142071103a781c4c133a0c75041181eb4104a00f08026c393c10e6071d03e981c2c0a5a086d03aa8098c0f260001038081bfc0dea10a1038881d3c0e26099d063a8208c0f5a082500268035c113200f180c7825640e7e0807006e82d9c07060437000981d2420d209b5010d80d24023e022507404035e1e3e014b0790401d610e6070b03b6814b41c9e086d03aa8098c0f26000103898219c0eb60701043a8208c104a0011021c8010c027a007501c080dfc100e095908c98226413960d430838813d40ee2005582fa817a40bf100238727821cc10da0755013181c4c0e22074f089d81e4c1f8a0d53038581c040dfe06f508508219c0eb6099d043a8208c103a07ad04128094404ba0e6500088456c019a04290078810c40e7e0749015e81f54023e0f750117808a4044a076102918035c075e005506e8835e41652076706ec831fc22260fc703db804b40f3600230120827d201af0e4f03ea821cc10ea0e65012e809440e0206ff037a842840e22074f03898219c0eb6099d04138208c0f5a0f97078083d44073e0dd9039b804a4124100cd8727821cc10da0755013181c4c0e22074f089d81e4c1f8a070b043381d6c0e02087504138208c0f5a0825087380f0c0e6e0805013c81f3412560295090381d82002308270411820940a5a00108001c00d410e60fc503858393c10ea08270411820940ede01930296816340006025107328004608720e548001c21cc1f8a0713038881d3c2276003503b7806e40e7e070b00c9816340a5a086d03aa81e4c1aa60743000081c040dfe06f508508219c0eb6099d07278208c0f5a08250001801540c9a0211000481d240faa0245021c81c74001a0b4304ac8127c0932080703b38444c137a09bf010d808d413de079b063f808dc031601c901428069200070035043981c2c1f8a076f00c9816340c9e0211000180026086e10448001c21cc1f8a0713038881d3c2276003503b7806e40e7e070103858064c0a5a058d009e81c74008a064f0108821b40eaa079306a981d0c1046082503a4808b409120003010d800440026111305a08283c0ece087303a48044c0e8600a100948036c0ede019302c6814b41c9e086d03d68002401ae0b8100a48033405d202e3049781dc201af07d503b78171c0eaa0341014680d440ee2019f02ff8151c05d205d906dc8235c01ae0611030680f8c1a790009843981d2401b6019300db806c4036a0008810dc036c138e0c888001c21cc1aa60713038881d3c2276086d03aa81e4c1c9e074903ea80034091204a1039f81c74008a070b07e281dbc0326052d038081bfc0005) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2504e68274413b20749038081bfc0dea10a1043681d540e22074f0389826741c9e081d03d682094002a005901a080a2406a2034903b882ef40ede024305c6843541716089f02ed831aa00b30d69011a82864027600ab0096808ac204d001584398219c0eb6079903c0805940e86002504e68276413c60749038081bfc0dea10a1043681d540e22) (ReplayFast.packedGroup 1 0xab84118038c0fa609db003f83d7c156606f503808267418ea09b308cd80934049204a105b080d4c06f6087303b08219c0eb6079903c0805940e86))))
def a20 : List (Nat × Nat) := [(1,0x3441920b60300060010006), (4,0x3f41f20e806a8304132078), (6,0x7481c40d2048), (8,0xf907403441920a904c821c050018), (9,0x17905a01f40e804101c00d4048014), (10,0x1a20c906002d815e0a603481980c806002b81140700350180098010007), (17,0x17007802f81600af0530238100071036014009e030), (31,0xff07b837c17c0b0057829811c02e), (34,0x1fe0f705802bc14c0a004f825811c02e), (38,0x1e00e006703001680a804e01f40e206603201800ae05002681180700370120050018008), (42,0x3fc1f20f40740360170078), (44,0x6ee2be855029c14006a03381800b605102000ae055028013c09a046022010808203801b80d4060026012808802c014), (58,0x8003fc1fa0f907b83541a20bc05782b41560a204c825810e07c), (85,0x1f20e0068832418e0c005c82d815e0a8053028813208c04302140e206002b813c08c04201b80d40520260110058028012007002000e004), (86,0xde06d02f81740a004e025812408e), (102,0x7403441920b805482000fa06002200a0030006), (120,0x7702c015e0ad053023805c02b), (125,0x2000ff07e83e41ee0e806a83441880af05682ac14409904b021c0f8064), (269,0x5a021008804101d80dc06a02400a0030010005)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d301a880d240ee2076f02ed804a4025a0b6104ac80d4c174a00d9072683832025b087303858000c002a076703b88176c0872071d001e81c8c0e2606ff038881d3c0efa0b5507af81d0c00ba04370071814b410ce075b03cc8209c10460821041281ff4095a038302ff80dbc224a00d9843981dc4008e003d07af81d240e0210d500688035c212d00d18410821cc104e0e5103b88393c0fa60743038081bfc0dea10a1043681d540e22074f03898219c0eb6099d03d681ee41d06086106ec81cdc1c16061b04f4804ac01b201d1067581e5401a20d1f04fb83462025305db043981dbc1042070b041182acc0ec20723021b81d240872071d0296821b40eaa086703ad81c041c9e082703d6820940f76018b0111804a40ffa0491025680e0c0bfe036f087c80f6c04d2060900d48332c0366109707418382a0253087304108208c15660761043681d54044607bb03b7814b40002071305b08256406a6058302be817bc0a960121863c836ca02270873043381d6c0042016703c681bfc0e02071103a781c4c133a0c7504d981bd421c6082103be82d541046073f07af82acc0ec20439038e800f40e460047000a81d0c00ba0e4f03e9810dc0e9200e3029681e640f020001043681d5410ea07ad06b48033c0162049105b08256406a6037b05d2802d4017900cf83a181d241ad20701037f81bd42142071103a781c4c133a00a7005480524054e07af00968348c1ad60e6900684028e01460d2a8058c21cc0e0206ff037a842840e22074f038981ec401620e04805ec1f4c197e0a4c8058c21cc0ec2086d03aa8088c10ce075b00c581c8c0e7e0e4f043a8209c104207ad0013834ac014602b900ee8079403e601f70058806a402420a968013c097c1a4602ab00d44008610e60821038981bfc0e22074f03be82d541046073f07af82acc0ec20439038e800f40e460047000a81d9c0e86005d072781f4c086e07490071814b410ce075b03cc81e040e0206f50850821b40eaa099d03d68209400b2002700108403c0ffa0353005a802f4025200cf07058051403a20b8100e28062c015100cf843981d0c0042072303a48219c0eb60799043681d540e020e4f043a8209c104207ad0412804cc212e0e4d03b8804bc1cce076f072880f3c026a00a1008982e0413f6014900ea8033c06660c3e809ac1d240ee2012f038081bfc0dea10a1038881d3c0e26075b04ce802a40f62018b011d835ac038a08e304cf80ab405ba02e106b6404ce10e6072303a481c040dfe06f50850821b40eaa071103a781c4c10ce075b04ce8393c10ea082103d681ee41d3600a901348062c198e02948094c21cc0e46052d000081c041c9e087504338209c104207ad041280d0411a6035101a481dc40ede0e51009483934171210968094c1dc40bb6071d03e981c4c0eb607370706804ac001a0b5904ac817fc19d6049702e2831e4023b112104558187a017b087303b381d240e2606ff038881d3c0efa0b550727820c4105e00bd01a080d440692077103b78176c01af0d4d00b1802fe1e9e0470805ec1eec1062087303a1800840e460767038e801741c9e07d303a481cfc10ce075b03cc81c040dfe06f50850821b40eaa071103a781c4c133a08750413820840f5a00a900948028402260b81073380504028a014700a480754054e076f057f8382c212a00cf061f807141a460e51012480ae40ac603cf0501827ec06660e92805ac21cc0ece043703a4810e40e8600e30296821b40eaa0713043381d6c0e020e4f041382074104a0277013c809ec0ee2073702ed839341c02109702b0814440a2a04a307c28125c09de0881068e844ac18da0b8b02f6818841c2e076f0165811b406960269008f802ae04520e948054c3764014e1089063f4016610e60743021c81c7400ba0e4f03e9810dc0e9200e302968219c0eb6079903c0800040e0206ff037a8428410da0755038881d3c0e26099d03d683a3413b209dd04e682754001a0e0b002c80a1405120d69005382f6410e60743038e801741c9e07d303a481c4c0dfe071103a781df416aa07810000821b40eaa086703ad8209c103a07ad00de81f74035201a3024881e8412b2013b07c284652014f0dd908c74016610e60e4f043381d6c0e860439038e810dc0e92079903c08017413ba0e0b043a83a341cca000100068278c13b2003d038981bfc0e22074f03be82d541ebe001503b381f4c01c6052d038081bd42142086d03aa826740f5a0bbd00e281f94004a0d69014a83764033209f08012c1c8c0e0208270410820940682035101a481dc40ede05db0726833ac1712016302ff8425c21f20b8b03018332a002b087303a1810e40e3a005d072781f4c086e07490071814b40e2606ff038881d3c0efa0b55043381d6c0f320781000081c04133a0c7504d981bd42142086d03aa8209c1046082103d68466c02ca002500068276c13b209d104ee8273400fe0bc307af82acc0ec20e0b000a83e141e320959044182284092200a7002c80d040512035101a481dc4177a076f01218394407ca0d1a8053c1e640f02016500128273413ae09d900078029c015200d10096804a4046a0c7f050c808dc05120bbc800ac21cc1c9e086703ad81d0c0872071d021b81d240f32078100b280174004a09dd0705820840e2606ff038881d3c0efa0b5504118038c0fa609db003f83d7c1566076104eb81c040dea10a104ce8209c103a07ad000a8003c014e00d1009683d3c02520d1d063f808dc17790015843981d0c01c604370727810e40e3a07d3002e81bd40dfe0701038881d3c0e26099d063a826cc0efa086703ad8466c0492024d03a481e640f0201650012827741c160015041082d54104609db003f83d7c1566076105e181c8c139a09d104ec821d41cca00010006814b42142086d03aa8209c0f5a005901a080d440692077103b783944079a00ab04ac8123c18f605ff0743844820157087307278219c0eb60743021c81c74086e074903cc81e0402ca005d0012827741c160821038981bfc0e22074f03be802ac16a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d038981bfc0e22074f03be82d541ebe001503b3810dc0e9207430727821d4068208d301a880d240ee2076f0094804b2004308730385810e40e3a073f001e81c4c0dfe071103a78000c0efa0b5507af800540ece0743002e810dc0e9200e302968219c0eb60799000081c04133a0c7504d981bd41c9e087504128008421c6078d00b38044c0682) (ReplayFast.packedGroup 0 0x36600b201670250810e40e3a))))
def a21 : List (Nat × Nat) := [(10,0x3e41a20c905c82d813206002b80d4010007), (16,0x3e41a20c905c82d81680600128060028008), (18,0x1f20e807003601ae0d1057829013208504081e00e206002f813c08202c), (19,0x78033010007103581700a004f0268128088030), (44,0xf906883241720b604c818008c0350128058010007), (81,0x1c0c0d406603200dc06a033), (83,0x1bb8afa140060028810005a021010407403801b80d4060022), (84,0x1bb8afa0c005102000b4050026810808203a01c00dc06a030011007801c008), (85,0x7e030010007d03a01b00aa04d02080f8078038), (88,0x1a80d106482d014808003301900c005b022010407403801b80c0058014), (90,0x1f20d106483101720b6056829013809904b02180de06002b015406a026), (94,0x3c015008003881b80d005001c00dc052007), (95,0x30017e0ba05b02b813c041), (103,0x7803801800b604001c40cc06403001680a004f02680e006a030013005801c008), (104,0x8003f41f40f606883241760b605202780fc06603201800b404101c00d4058029013005801c008), (107,0x2000ff07e83d81b60d706002e816c09e04e02140fc041), (108,0xf907003441920c505c82d8132081030013c06a02500c0058010007), (137,0xf906883241720b605a02641000600128050010007), (142,0x8003fc1fa0fa07c83d81ea0e606f02ac14407e), (144,0x2000ff07e83d01cc0e406e02b414407c), (148,0x10007f83e41ae0d106483181720a404281f00f006002d80dc058018)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86703ad81e640f020001043a8209c0166000d07328256402d209db04f182f0c0e460adf03b7841c40ee20b4f0614836c40ecd00b3872781f4c15fe029d0031400f610e60743038981bfc0e22074f03be82d540ff60129002e81ff4104a0823029683f040e7e086703ad81e640f02000103808267418ea09b3037a8393c01b6003d07058277421c6095905d28162c1c19003d843981d0c0e2606ff038881d3c0efa0b5503fd804a400ba07fd04128208c0a5a0fc1039f8219c0eb6079903c0800040e020827001e81d9c1b62016504ed827740166058b084f8369c12b100b384398219c0eb6076700b281d0c01b60e4f03ea801740f32078100008209c103a0a4d05e1800340e46095907c2831ac1a3a089d01f680fcc02560c5a801ec21cc0e7e0743006d8393c0faa0713037f81c440e9e077d05aa81fec0252005d01a980d740ffa08250411814b41f82086703ad81e640f02000103808267418ea09b3043681d540dea0875040e81eb406de003d049c8234c0166077102ed8047c025e0a4d074e83604017a0e21014e8438c0e46027b0118825641c02076f02f8804ce02c610968097c234c0e8600db03ea801740e2606ff038881d3c0efa0b5503cc81e040e0206f50850826740b1606cb04ac835a402d209db04e68278c178a00a701188259c0e4607bb03b7809a41ab5012984398209c10461165038e4047e00020e4f043a821cc104e08230006839940237025101e0402ce10e6087504698393c0faa073f038081bfc0dea10a1043681d540e22074f03898219c0eb6099d041381eb404ee00b3080b8418416120e65086e81c8a007b036f043981cfc01b6052d0000821b40eaa086703ad8393c10ea07ad001e809dc0682007f007182e940b1600bd038e4038e12b200d98287841ea0167034100978036c0faa02a7015680a8c15da1095004f831fc1bb20a36804fc062c002d007f81a081f540ede0263008f808a4059609690838400f610e6073f006d8393c0faa08250411814b41f82086703ad81e640f020001043681d5410ea0771001e81dbc04c60349008f808a405960321075180c9c001a116d04ac8408c02d20eab074a400f610e6077102ed8393c0faa073f03808209c1042107b031082e940b1605fb00b181c740b96109706c083a0a001f0873039f81c2c0a5a0713037f81c440e9e000303be82d5410ce075b03cc81e040e86000103808267418ea09b3043681d540dea0e4f043a8208c0f5a08250071810e4086e071d03a481f4c00ba001503b38003c00fe009f0705800f4068208d301a880d240ee2076f02ed8393402c6002500c5802cc0ffe07fb08078276c21c601bb04ac82e940b06057d0564817bc20da0c79087c802ee04d2060e8059c21cc0ee205db00b1820941c9a00bb039f81c040dfe06f50850821b40eaa071103a781c4c133a0e4f04138208401660b6101ae80d4c1912109706ec83e0c1d0500b3843981dc40bb600bb039f814b40e0206ff037a8428410da0755038881d3c0e26099d07278123c095a05ff05678172c011e00b5008d83e0c014300b3005083762016b082503b883934104e0821089381c8a011f05b502db831b2004b08730727810dc0e92003d01a481dbc0682077101a8821d411a6086703ad81d0c0872071d039f8038c0fa6005d003f8027c1c16008f00e6806bc002a0767029681c4c0dfe071103a781df416aa0799043681d540f5a00d9005a8123c092204ad009681c8c004a012900e1404b60f2e026700d2404a6104a0e4d0413820840f5a027b014382ddc224d00b58439820840e2606ff038881d3c0efa0b55041182acc0ec2076703b88176c02c60825072681d0c0872071d002e810dc0e92086703ad81e640f02086d03aa81c041c9e082703d682d8406a6037b084b843541d060b8b0133833a419d600b500e14036610e60e4f043381d6c0e860439038e810dc0e92073f007181f4c00ba007f004f8382c002a0767001e80d040ee205db01a880d240ede01630412839340a5a0713037f81c440e9e077d05aa81e640f02000103808267418ea09b3037a8209c1046081d03d681ffc0ff6100f04ed8438c12b2101f02c1815f4159205ef063c843e41716060f067580f5404aa0b82801ec21cc1c9e086703ad81d0c0872071d021b81d240e7e00e303e98017400fe009f070580a74039a01af00a0800540ece052d038981bfc0e22074f03be82d540f320781000081c04133a0c7504d981bd42142086d03aa821d41046081d03d68209417020d23005381ec403160d6b04cf8005c0ee20e4d001e81ffc0ff6100f04ed8438c02ce095905d28407c0b06057d056480a4c1c420967002cc44ac04c209b0801ec21cc10ce075b043681d54133a071303a781c440e0206ff037a842840e8600e3021b81d241c9e0439038e81f4c170200a700c581df416aa0823041081eb4156607610111800f40f2e004781338068a007b087304ce81c4c0e9e0711038081bfc0dea10a103a18038c086e07490727810e40e3a07d305c08029c10da0755041081df416aa0823055981d840446086703ad8062c0f76005d03c0821d40f5a072300108124416c2035301bd802d4212e0295013483a6a004308730391821b40eaa0e4f0413820840f5a01a900d3809a404c607a101ed845640edd0017813b808ec0385000f843981c2c0006073f000a81d9c0e860439038e801741c9e07d3021b81d2401c6052d038981bfc0e22074f03be82d5410ce075b03cc81c040dea10a1043681d5410ea0823041081eb4104a0f5f001e8011c15660761001080d74001e001705af8403c092204a1002c8059c01b20d690067835ac0316022304cf8009c1a56012903b8809dc025e023b016e82332025307bb03f58208410e60713037f81c440e9e077d05aa81c2c10460ab303b0807741e12086d03aa8088c10ce075b00c581d9c0872071d02968393c0f5a05db028b833ac025a0129013180c6418850129843981dbc0c4201288096c1f4c0f320251077d80b4c1c7e02fc806cc000c10e6086703ad803640e15) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x701037a84284133a0c75043681d541c9e087504138208c104a073f000783f8c0702037f07e081d840ffa07fb009480174007a07d303a48041c0166058b084f8256411460169063583c5c13c600ff01288038c2046076f083881dc2016708730727821b40eaa0825008381d240e8600dd03e9801741046052d07e081c4c0dfe071103a781df416aa) (ReplayFast.packedGroup 1 0x7c14b4005608730385814b40e2606ff038881d3c0006077d05aa8219c0eb6079903c081d0c0002))))
def a22 : List (Nat × Nat) := [(7,0x3e41a20c905b02801320880428180030008), (11,0x14e06701fc0e205b028013c09400e), (16,0x2981400688324148080030017009404402080e006002c), (18,0x7c83441920b905b02d01320600250090010007), (35,0x14c06601c40b8050026812805a00c), (44,0xe060e607202bc15a0a604701c40de06d035019809a02e), (63,0x3f01e00e003f81c40c00550278134082035), (71,0x1fe0f2077839015e0a2), (79,0x14e06701fc0e205b028013c09a00e), (80,0x37715f42680b405101d00b404202080f007003701a8090044021), (90,0xfd07c83b81d00e407003601ae0d1057829013208503f01e00c002c), (93,0x10007e83e81e80bc03e01c40da04d), (108,0xfd07c83a01b00d706382e012e078), (113,0x3f41f20e806c035c1920c405c025c0f0048), (141,0xe805c02c01520a404401e40e2069), (143,0x3441920b805201e40d2060), (148,0x3e41a20c905c02900c0028), (150,0xa603300e2050026812808802d), (153,0x4001fe0fd07b035c1740af04f027012407e)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x1ec1c741cca07cf00768466a001f0873038981bfc0e22074f000181df416aa070b041182094001d
def a23 : List (Nat × Nat) := [(7,0x3e41a20c905b0180030008), (30,0x568078038015007903881800ae04f01b80b4014004)]
def s24 := carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits4 (runProg 6 (evenMask 34) (s23,get4 s23 0) p23).1 a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step23 {f : Nat → Bool} (h : Good4 f s23) : Good4 f s24 := splice4 h ok23

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s24 := by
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
  exact h24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2320 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2320 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2320 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2320 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 29, outRef (256+i.val) < 2320 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 285) : outRef (i) < 2320 ∧ newAt (outRef (i)) = (i) := by
  by_cases hp0_2 : i < 128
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
    · by_cases hp3_4 : i < 256
      · have h := routePg3 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 285 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 285 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 285 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 285 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 285 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 285 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 285 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 285 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 285 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 285 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 285 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 285 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 285 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 285 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 285 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 285 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 285 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 285 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 285 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 285 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 285 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 285 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 285 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 285 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 285 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 285 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 285 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 285 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 285 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 285 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 285 → wantedMask (newAt (1920+i.val)) = get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 285 → wantedMask (newAt (1984+i.val)) = get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 285 → wantedMask (newAt (2048+i.val)) = get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 285 → wantedMask (newAt (2112+i.val)) = get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 285 → wantedMask (newAt (2176+i.val)) = get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 285 → wantedMask (newAt (2240+i.val)) = get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 16, newAt (2304+i.val) < 285 → wantedMask (newAt (2304+i.val)) = get4 s24 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2320) : newAt (i) < 285 → wantedMask (newAt (i)) = get4 s24 (i) := by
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
    · by_cases hp27_32 : i < 2048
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
          · by_cases hp30_31 : i < 1984
            · have h := newPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := newPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
      · by_cases hp32_34 : i < 2176
        · by_cases hp32_33 : i < 2112
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · have h := newPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
        · by_cases hp34_35 : i < 2240
          · have h := newPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases hp35_36 : i < 2304
            · have h := newPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := newPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi
  by_cases he : i < 8726
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-8726 < 285 := by omega
    have rr := routeEq (i-8726) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 8726+(i-8726) by omega]
    change Replay.Sat f (wantedMask (i-8726))
    rw [ne]
    exact good _
