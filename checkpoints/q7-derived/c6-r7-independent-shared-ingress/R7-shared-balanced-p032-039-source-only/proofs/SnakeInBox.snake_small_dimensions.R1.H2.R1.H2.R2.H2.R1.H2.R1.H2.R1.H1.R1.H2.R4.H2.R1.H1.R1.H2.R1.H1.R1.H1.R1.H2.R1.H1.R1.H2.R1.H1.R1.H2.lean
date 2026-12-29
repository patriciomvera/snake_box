import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x4e4e2af1398886f493b89de94a27d93c49e65266fab5cdae0d6fc4d915492b89ac438f907d588617d8bf127630018b8c1d5609664df0d8937e1a20d389093769b511f26cc26412f4b1a58825895f16d866833819d2c7162cb0e53428e0174a640fd07e03e4a320f6 else 0x839e20437e1c00be85ea0fc1780ba85d20eb8adc4f62290ae85f42d3cadecc7f765b1fbdd547f164f3274fdaf1d74fbd88fe8cb23f73a99938f1b3d42fb4f72df36f89ef57d8beb6f5b7a8dfcac66f436ef1858acc4ee22533a5672af165cb2c5a42ca964daf259f) else (if page < 3 then 0x3ffc8ae5f47fb97c487e6618f93d51f08f871c13e2cace3731b88e04ac31e98a384d95ecaee5ac2da96cb1d98e6c516234a1250328395071a84bb93549a24bf25ec62e28612648723f12949458a0205102c8364128e142020ff15a83c8ec62af1561a9c4860f10a6 else (if page < 4 then 0xc77e37714b89069934d1a8ed3c69bcfde82f3eba0950bd9c723b666c8d99c123a66650b99bd2379ec48ca7af4065c33036396c168e3b0627dcb24583ac7a270b1b9e4ac727ab8ffc7de3d71dd8dcc67e31b1798b2c52623d15b24845722cd15e8e59a0cd7a44135d else 0xa3ce433211905c7c63831a58a89a63d49ea0f4f7a73d266c2f697b550c26bf3609a1bcce832f0f7904cd6927906c8264071fb8f7c7863ab1bd8d1c6462fb1698a6c48cc41decee47763ba67f73fca4dd2b1d8330575c52b9d813049edb939c78e44724b9232078f6))) else (if page < 7 then (if page < 6 then 0x639dcc6e9d7305ddaf29778bc65e0d90ec8b644b20acd166ab36ba6ad7ee935f753229c53c75d24f15746ba15ceae6a5412a69863f3d7bcd026823491a2cf0477c3bf9df8ef567cb4b96e6b895c3ae11434a8d682b3f59f48441d181840e276503d9dbd1e207f3b8 else 0x8a35f9afc90bfaecd762baf7e1848423efad08ebea5f4edcefef7fbbfd5fe6ff1823412a08f7ab824dea9eaf79f7c23de6dacf7dbb75b45f017a0b69ddaaed8f3bb635d7af2f796bd63be6d636b5b5bdad1d02e87742ba11d90e58729395dad978cb2931998cec7c) else (if page < 8 then 0xc19e04b077814c18ccea6938089a5db3301782bc0560ab0736bcb5d5aee5bd2df970cc2a54129a94c4af6d1b68cb45df72d1d7db93b49d703f81e901c816415240bf4dffec751ad8d0469a3471d0b245f662ed7fdafcc40620510a882c52a293148bf94512faf147 else (if page < 9 then 0xc16e0baef546aa37d1b28ff480a41520e90b85fa135096845423a19ddce869436bb950e6ef181cc0c5ddb035865bb0dd8a83f765c07e15b0c73e4a005d12e857f5ba1dfdaddb3a19d04ef6d9d3559a9cd4a6a3350b6d5b72db1813c0ae0cb02336fb6f5b6702d6db else 0x747de52f0b766646dd617b174759cdcf2e517133515a4acf3912c8bd56af9755cbe6613ef9d851c39551aa89543aa0d526a9554dbe1552eaa1849aa65f1309584cbdb542aa11507a835412a0b50ebde532e99b83ebda60ff0ef4a6a52d2cef454b4a5ade8e96f498)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x3739b98dc86e33711b80dbe6dc36d9b64db06d736a9b50d926c83629b0cd786bb35d1ae0d6c6b42a114e710187faa454330f94c7c3d61e6953878a4d51de85185e9f4613a75b8489abe102679313c1860a703b810c03dfee22909fbe7c1c2f95000be0dedddf779c else 0x4ed260d2f89794bc25dcef27763ba9dccee27703b79db8ed876b3b49d94ec47603ac9d60eac7553aa1d4cea47503a79d30e947453a21d0ce8073f39f1cf0e7673a39c1cdce6c7343991cc4e6072f3971cb0e547293931c70e2a70f3871c18e006f43799bb4dd46e9) else (if page < 13 then 0x89644a223111788ac21e08503c81dc0d206703281740b602b00c804c02200f0027b73db5c84e4171638adc54e29714389dc12e0566c3075838c1b60ab051800bff5ac2d596aab525a7ad29616b0a584ac1960ab04581ac055f8afa57cabe15eeaf557a2bc159a9dc else (if page < 14 then 0x834a4ad254928492a4912424d726a93509a44cf26693309924c62629312ce24da2610f2478e3c61e28f107863bf1de0ee87723b7b18d8b89b23b5a3e4eee76b3b49d9cec675d35897f4ada4df22f8e347163891c38b9c5ba2db1678a1450227f13e89a44ce265131 else 0x8c8c61a30317d8be45e60cf06382fc17a0b6fc37dbbecdf4cfa17ccbe59f12e74736b9b1cd4e67732b991cc4e61627b129886c4061e30e9862c2f616308d748b9e5ca2e4171eb8b5c22e016eeb66523a90546ea3351828a544ca1850727cd3da93749a24c125e92d))) else (if page < 17 then (if page < 16 then 0x3e393009a04c725f35991d6d6046ea3446da3612160d6493a4941ad109c95649b10a10f486442a07583a476635c06e03681b020911088401fc0ea06d8a4842c16e09103bc1bb946c9d64d325b928c93511e6f5374965cb1e58b28394049f24f11f08f6c7963c11d8 else 0x939ad522e34074efa77a1773d99ea25ee92893583224ce0c4932830a4c60c116b9364cbe2d126b997446636505c82bb5f1690f1c78d3c61aaeab1557af9d510c9a64caa657ba92046c1ab8d560003519fb0d487f62c9123cf8052099bbc890007c978f134c9944c1) else (if page < 18 then 0xbc6ddf2e8175bbad5da2ecf759b56dab2d4b6a9b6bda6ac7f685b4258f2c237afb1ad8ceceb673b6edb56c61670b65db16c5f66fb60d9d2ce566eb36d78aefb6efb26591ec8166ab3158eeb7f5bdaddd91ac7d63db1957eeba75c6ae2d6fab795baae65702b6d569 else (if page < 19 then 0x73b9a50c5550334c158ee8d46ba36850484c3f61c8894a73c024b5734b0648b221843d10ebb793c1461daf23826c3ae1d2ea7756c0360170cd862b9de172e73858b925f7efbb854c33dc3f0bb70ec2be1570a5803c12e0f3005824bfa5fcefe17f1ba95ebaea3750 else 0x9bf0fb09d0a45970461ca10a1e5e814194ad50951c875a50919448492049ff5eb8ee28454795ec7e22e9d43e88a62cd876c3d28166fbfc188a458af00f46212ffd1f9c7e52a9613877223186f33e47fc678d0ca0f1b7c42da76c754a39ee1ff0a3b69e8f49d06a4a))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x7e8c47635d0222a7bba93357faa30444c6596176928762bd0ce6454cfc69f81a8276be555a8d30620b900018387a2cdb85ea33a368e2fc917e4dc34880a997eeeb18aa0d2c484e34c4ce29d30ff958fcd095dc89944d0ff07b28e815058685c4423966314a8931f5 else 0x1c0171d1ae8e53f1f5123a91c48d2464f64f165ebc85a759547ca2650b27f93cc9de4e726f936c9ae4cf265931c9864bf25992bc95649f24191ec8ee46f232050aac22b1c7a7141f68a968d2cae37920de9f0a7c4a2335904aada7ee801dabe93fb770caa8c4910) else (if page < 23 then 0x76f4dde43a67533a3fb4d355c18841a654de71a63fbba1c3e0bdb11b50aa249b04f016e28409061cc0e4800400101900bc04e02522002205502a31510aa455629f04c824c122092048026812e09404b027013009d04ac929a993119ab256284f40ea540b5c7524bd else (if page < 24 then 0x2d3d51f7efcf174d12d8930ce650b309f5361b5dbcd95872ca564fb4a4e08479358c831814c1138b95bcc5ce693844f7e69c3f8629b182ac90ed0d186aa5915ac7383700e186de954bf41ff69220098704ced563ae3bd063c2c386699c843af2a1b5f1596842ff2 else 0x467274c3fc6d17d64e59de68cc49eab59faeaab6f01f22bc2a6c536c6be4131a2189ce1dfa76276753f39a5cc54adb8d5cd7a356a3a2299e0aca9087bd29e815b296900e550f1bf4ce250d8960150d7bfa698cca26891b38cf55e9652328c1c51e86021645f26110))) else (if page < 27 then (if page < 26 then 0x55902b51d848363b85cef6a89f9f651218dc5a6474a39d2ae670a7ec235c4d097574c4f164735c18d206024f475051d2e640d2453f938bebfc4252b72276be250e9ce2ba85c35f0590b426c28adf73c9391798bcd6312f0aa052977f2cd00e1a7193563fb1daecd1 else 0x94a3f9eb5d0da7b00654ad3099253be945bad40a330f699874706f1ca561fb70d7a3b24d907622631921672883b5e59fa85728460291c286234674508fea4843f9b88d87c616b1564bb2610037128884df5775285af3bb45a7e7285bd943185465ea2fb6fe8b0d64) else (if page < 28 then 0x2a8cbad844c5e1a332f0378786afe2634f9a2d851a27d1434a1b3c9bffedca47c7fe4f75fc271b80e09a5d323eb6dcce9cef0cd23613facd503ca80f64a70fc93a83543febdb42ba160711eecb3805d0c11fb2c4ea990731ac21449ad651e5f24aa59b9ac2dcc159 else (if page < 29 then 0x83a21bd9e76fe3369081bc441fa210435082b891788bd066a07da29c54e6b762594758ddc0c169b820ade3f8517a341e3eb6b6f4b81caaa8816f5b80be35226f8c828c1560acfc0b05c5462a566c92dc96ae0155eb158ac218a25696252ac5622c2966c372198305 else 0x5478121f7467d7dc8c9ccee3325193f685700d3a6bc4e9c3c6330582f4455c3260b20426bfa639a6d539edf00ae50c84d42d0fbc4a65bd8cfea86a1e53729bb5d5b51903e0a03415259e16accb9f0842b6e369565b7db6e8cbacf85db203aa7c8c08d50302040e18)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x3f0ff802003b01ec7e92229163138208100e3ea38d25c5a51885223855ab6b67693d944f4b22a569358c0995dc258a9e80309997448ced190fdca4aa836bbe4d88d646923ef20281522560422961a90a5052e4c3022afcd1714d845caf486a004733cb32028c106 else 0x1a10c8d84c10474a51cd950cc91734e94688fab7d68ce85e41656a1d72429cfaa03a53a416cfd80943f20042a124e68dd5f8e9ec2b60fdd520b68a2e8b9271ce2d06850f41d85cd9c9526495a41733601e869041d3c42888cb80672108b949bc7ab1a1d721f7a0d1) else (if page < 33 then 0x9da53cc8c06aa76054c68a1470a403b457e06e48943d96520621f9122083c0437e2d355108ac27daa05a21e1520a18ab41761491590b028b810a06284f40f2071030056e37a2c432484f82ad0f806583c81e0622082859c0e66167108db94131a53038d342b0c27 else (if page < 34 then 0x5499061923ef032b16916e64219ccffdaaaaae0702cfc14e10123a02fc270139094c20c1e663503c38090ec81570e85b4bc45eb4fda80d40edd46ff80f80d70f5309385cc2e611083858911a07208e8500294dc408100d5f7c0614ded0fc15009f09f85bd7e0157 else 0x6f2187a7db3c172611b8ba29387070e9dc21068091989114f0d20dc23d0fbe68032d066eb60a5587784509160cd542b84692c6182a3b84ea546144cc26542c07a208b84a8c203db5fa85c49152da2ed1834c1860e0650bb25a10f47dc53a17d24f645d8c8464410c))) else (if page < 37 then (if page < 36 then 0x15a1872ad15676f819c48dedc61871894be064e56597bcbe65ed06403315aaaac161901a1acab40a5c3cc80414f2feaa9108e1be845991cc0c62886da100c3e6295bab88d57280f556832540861da6fb945ca05d4b6fb9354a85c7081822e89406f0aa9e369de5f9 else 0x7598979d276769fabf350a275ba292315020d2f924b5650f0e042cc9c157881efb599acadd53f05dc38b903901b8edc90671b14f2ec095dc0ee1b4625794c06a8a668377140b44456f513ed50ac768a93dc4b4e2476a2b140809ba51eaa9ed207ba7fa3850c4c504) else (if page < 38 then 0xd95ecdb66bb43ce3e9fb391a94d3fe917473a47d1ae6b731ba21d0766233e1989cc5e537455a79cb2661b4279a7cdde81f40598ece366e7479a86d1de83f3b99eccdc661f332e6b43fa22d03a016b0250c5402794a282a31940328546be8267ee63a2f2079d5aeac else (if page < 39 then 0xdabeb5f7a9acadb86ae7759b13d6d6ea77b3ba6d84ef6f7b5b48d7a7017631be6debec2b617abbdc2eb5359dabdd67f08756faa9e186da376dc1dd66ef3f765c18e0d6c5b853bb8d99f05b6c3b3ad686c7f5a5bc6d996d7f859b62e076b235cdae7d556ba3685c1b else 0x3877bd0d4f6c136dbabed816f4757fc0ad536fa768bc32d546f4b5e5b01d9feb1f629aa0d50ec8784fabcd81ed67671b41d7f6f4f679abad9a6b4f6b1b4edbd6e4772db79dde6d9b6cfb25d936d73569b07d836d976a3bc9))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0x600690680ad0060f40e10ff01b02a04c0f70883030b412d0610562851b71841872791cd04604507c01326a03302408913005319d12501537d16c1112c20f81a406f1f72e12d136428628301901a2ad0e20fd10f0d10a40d003f238044043002 else 0x5d2da82319b0af08e0ab30216a0961922cb0fe3090a83060eb13d0b72a926c10c09904b2a80320a00bc1880573120a20782460792ce02e0e700a05f26f1221760f90ec3050470222280862670582682ba00e2bd01e0740e515430e09202d091) else (if page < 3 then 0x482fd0212911bd0203131572a30123ad13414417540b0ce0cd04d29303103425c11027c0bd0ef0270dd03011e1d70ae54601807b00903b13102508f09409a0de29e17903e0ba1be0840e300106a0ee0f00100161d206b049067129318295038 else (if page < 4 then 0x2771eb05b0372230b80d50e413310119104107f00d0a705218618a08b12c2d61c42d30df0cf17a16f2a116116b03506304e01703c1f905401d16007212b0a923c00b0d90640d304a0fb0e602b0c10aa1bf0082fa0001b80f21c30d706e2ab308 else 0x6504007107303929709e0970852581aa05507d2fe10e0620a506c01f0d22cc2d40590b60fa2d211630d12612708712e04203617301c30118e1000e010d03a06d2fc09b05c0661530c40fc2c70ed10707e09c09d)))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x224a70dd4dc3a66807e459c2ab1119958a39c16c8338668da713852ce132219c1417aba9291db5141b8301a9e6f2203738122da70899c125e5386a16538c99c0ee71389c0011ac7 else 0x79c0a56254ece0ba5f9c4e270469a3626b380a30a1b26432307c3d424266ed2704a05e3f2c4e0ff0a7ece2424c310ba58db0f3c271389c37d5c35343410abf2889c4c0200c5de936) else (if page < 3 then 0x9c4e14e649c24670fa36c8270319c4e271383da8079383cb2dac7178ce24e069c18270659c4c6010185a58d338981da70979c10881384c1ea713876ce040338c93a5e8f9c4e27138 else (if page < 4 then 0x1c1cc130667c7ca8161a4e2703a9c316708a5322e085337ce271382d3388af84702873107425549389c4e1a73861ce1f33868c900e0573ac15f389c4e271389c4e271079c4e19938 else 0x9c4e0dd389c4e271389c4e270b47bce1341f9c46060ec6bce107388d46c39389c15a71389c28a71389c4e271389c47671389c4e030a9044a61e6a9c4e2713881ce271389c4e1ed11))) else (if page < 7 then (if page < 6 then 0x9c4e271389c39927389c15565388ace2713872ce27019711de71389c4e271389c4e1c6d99c4e271389c4e271385c4e27044844e271389c4e271389c4e271389c4e270b39c4e27138 else 0x6524177389c4e270c6164e271389c4e271389c4e271389c4b671389c4e270159c4e271389c4e03b383e4e271389c4e271389c1d5eb389c44a71389c3ba7063153be702b9c4e27138) else (if page < 8 then 0x9c4e271389c4e1b93809ce271389c4e271389c4e271387f4e271389c4e271389c4e271389c4e271389c4e2713850ce271389c21e71389c4e051389c4e271389c4e270ea624e27138 else (if page < 9 then 0x9c4e270d59c4e270039c4e271389c4e271389c4e271389c4e2704f9c4e271387dce271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e270a89c4e053387fce271389c4e271382bce2706b9c08e704b26ce271389c4e271389c4e270aa9c4e2712e9c4e271389c4e271389c4e271389c4e271389c17a71389c4e27138)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x9c4e091389c12a71389c4e271389c4e271389c4e0173860ce0d8679c4e271385bce1c9389c25271389c4e27138994e1033856ce179389c4e271389c4e271389c03c5b38074e27138 else 0x9c4a97d0c9c32271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e025389c4e271389c1fa71389c3ae712274c7823389c17271233a4e2713882ce271389c05e7138) else (if page < 13 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e270829c4e271385c98671389c10e39389c4e0e4c09c1c0a538191e22738 else (if page < 14 then 0x9c4e035389c4e271389c4e271389c4e271389c4e271389c4e271389c4e270109c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e16b389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138))) else (if page < 17 then (if page < 16 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e2713858ce271389c4e271389c4e27138) else (if page < 18 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else (if page < 19 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c27e71389c4e27138) else (if page < 23 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else (if page < 24 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138))) else (if page < 27 then (if page < 26 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138) else (if page < 28 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else (if page < 29 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138) else (if page < 33 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271383ece271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else (if page < 34 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138))) else (if page < 37 then (if page < 36 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138) else (if page < 38 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else (if page < 39 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x3f01b80cc04f35096cd42533508cf903a80e406b3403a00f007003501900900293405a00f007003501900900293405a01d007803801a80c80493405a01d007803801a80c80293405a01d007003501900900293405a01d007803801a8090029d406a02500ada81d407a035ea03d01a80cf980dc06a033ec06e035019cbc2532e05701b807c030017809801d780ac04e00f9684a65a1199602b007803001680a804800c9602b00d803c01800b404800c9484665006801c00c00520260120022500a801c00c00520260120022500a803400e00600290130092500a803400e00520260120022500a803400e00600290130022500a803400e00600290120022a40d2031014d481a4052025a903480a404f4809c04a009a905380a404f26053019805c028013808800d26053019806c02e013808800d4e029013801e9c06e029013d380bc052027bc052027003ee02f014809e9406a025002ea02d01280169406a029012e501a80a404ba80a404a005d405a029012c600b0038010006402c01400445812c03600f006002e01200345812c05601b006002e01200345812c05601b007802e0120035701b807c02f5c06e01900bee01f00c805ed412a03500acc82540320158a02500a801c00c00540240049502a80d402b2a03500a8016a80d402a005d403a015002d501a806402ba806402a005,0xf7e0f510f3b0f250f0f0ee10e7d0e190db50d510ced0c890c5b0c2c0bfe0bd00ba30b8d0b290afc0ae60ad00a6c0a0809f2098e092a08c6086207fe079a076b073c070d06e006b1064d05e905ba058b055c052f050204d304a604770449041c03ef038b032702c3025f0231020301d601a70178011400e500b60088005b002d0000) else (0x64812408e045a384568c0c60330138090047021001a8c0c60330158090047021001b140aa045002e2813408a005c502a813408b5409a045002d5024811400b34092045002d5026812408b41096d042534108cd0010004101f00f007003001050018008002080f807003001050018008002080f007003001060810407e03dc105f810407f7e07f01f807efc0fe03f017ff01f80bc03f7e07f01f80dff80fc06e01fbf01f80dc05ffc07e037017fe037017807efc0fe03f01dff01f80ec06f7e07f02080fff810407e01ffe04101f80be080fc05e01ffe04101f80de080fc06e02ffe04101f80ee780bc03e010007a03a0160073e80f406a02df406a02d00ede810407a035fa04101e80d6080f406a01d8203d01a80b7d01d80d405b0407a03b01adc81e4072035f203901a8067c80e406a029f204101c80d7c80e406e0359b84d66e12d9b84a66e1199b02d80ec03e01c00dc0640269b02d80ec03e01c00dc0640169b02d80ec03e01c00dc04c016b701b809c02fdc06e02700bf701f80dc02ff80dc04e017dc06602700bf701f80dc067f80dc066017,0xcaf0c800c6a0c060ba20b730b440b150ae70ab90a8b0a5d0a470a310a1b09b7095308ef08c0089108620833080507d607a80779074b071e06ef06c1069206640636060805da05ac057e051a04ec04bf049004620434040603d903ab037c034e032002f202c402ae02980282026c020801a40140011100e300b50088005b002d0000)) else (if page < 3 then (0x7f030817c03ffc0c205f027ef81840be057c205f02b807ff81840be057c205f02b813ff81840be05bae854eb80dc03e01740b40540260072e815409a01dc205d0268077e81840ba04dc205d02a8077e81840ba055c205d02a8136e816c0aa04dc205d02d8137081740b6055ab853eae129ab03580ec05e02c015c0a4046ab03580ec05e02c015c0a4016ab03580ec05e02c015c08c016ee057023805fb817c0ae017ee057029805eaa14daa8526aa129aa8466a80d403a01700b00550290052a80d403a01600aa0520220052a80d403a01700b00550220053540ba05500ad4c27b5206901c80b40540298108025a607302b814f4c0b6057029f302b81540a76c0ae055029d3c26b4f094d3819c06e02f014009e04a02353819c06e02f014009e04a00753819c06e02f014009e0460076f02f813c01f7c09e04b007d342534c06601700a004d02501100194c06601b00a004d02501100194c06601b00b805002681280194c06601b00b805002681100199a06d02e8137340da04d022ed02e813408bb40ba04d025dd026812c08b4a06501a80b404c0258108015ac09e04d025db02781340974803401600a00490230110011920690288127240d2049022e481a4092047,0xe170de90dbb0d8c0d5e0d300d020cd40cbe0c5a0c2c0bfe0bd00ba20b740b460b180aea0abc0aa60a900a2c09c809640936090808da08c408ae08980882081e07ba07560727071106ad067e064f062105f305dd05c7056304ff049b046d043f042903c5036102fd0299026a023b020d01df01b1014d011f00f1008d005e002f0000) else (if page < 4 then (0x5c429b710a0dc42537108cdc010007103701b00d00500185c01e007103701b00d00500185c01e008003881b80d80500185c01e008003881b80d00500185c01e008003881b00d00500187882040e2069f104081c40dbe207103781a7c40e206f036f883bc0e206fef03f81bc05fde07f037813ff81bc09e02ffe06f035813fbc0e206f017f781c40de04fe206f02780bfbc0fe071037ff03881bc05ffc0e206f027f781c40de067e206f033813ff81c40de067fe07103781aed80ec03e01b40d406402600b3881b409a02dfa0710368137881b40ca02de206d0328137881b40d602d8103c81c40d3d207903480a7c81a4092029f207103480a7c81c40d2049f206903280a7c81c40d2065f206903380a7c81c40d2067b0855ec2155b0853ec214db08506c2137b084d6c212fb084b6c2129b08466c008003081780b80580280082c00e004001840bc05c02c0142c00e003081780b80580280082c00e004001840bc0580280082c00e004001840b8058028008384102061010f082040c205de106f81840bffc0be057027ef81fc0c205f,0xc7b0c650c4f0c390c230bbf0b5b0af70a930a2f0a0009d109a209730944091508e608b8088a085b082c07fe07cf07a107730744071606e806ba0656062805fa05cc059e05700541051204e404b60488045a042c03fe03d003ba03a4038e03780362034c03360320030a02f402de027a021601b2014e00ea00bb008c005d002f0000) else (0x2040fe079038dfc2f37f0b8dfc2c37f0a7dfc2837f09bdfc2537e07f02000fe07a03b01b80bd7e07f02000fe07a03b01b807d7e07f02000fe07a03b017807d7e07f02000fe07a037017807d7e07f02000fe076037017807d7e07f01fc0f4076037017807dfe07f037817ff81bc0be03ffe07702f80fffc0fe077037ff03b81bc0bf0207f037817ff40fa06d02efe82040fa03dfd03e81ec0db7a07d01f00f60720350168075f607f03d80efec0fe07b02dfd81fc0f6073bc85c6f2161bc855ef2155bc853ef214dbc8526f2141bc84def2135bc84bef212dbc84a6f2119bc03e010007903b01d00d0058bc03e010007903b01d00b0038bc03e00f207603a01a00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b00388103c81d40d30207903b81a6040f207703ac081fc0f2077f703c81dc06fee07903b815fc81dc0ae037f703f81e40effc0f207701bff03c81dc0affc0f2077033fa81e40ea035f207502a80d7c81d40ca035fa07903a80d7c81d40e6035b88586e214f,0xbf20bc30bad0b970b810b6b0b550b3f0b290ac50a6109fd0999093508d108a208740846081707e907ba078b075c072d06c9069a066b063c0626061005fa05e405ce05b805a2058c05760560054a0534051e050804a4044003dc0378031402e502b602870258022901fa01cc019d016f0141011300e400b60088005a002c00160000)))) else (if page < 7 then (if page < 6 then (0x1dc0be05802bc14c08e0177782fc15e0a7ef05f82bc157de0af055829ef01600ad055029011802cec05e02c015a0aa05200b3b01600ad055029011802cec05e02c015a0aa04600b3b01780b0056829011802ced056829411bda0ad0558236f415a0ab046d682ac14a08dea05702b01560a204500aba81740ac055828811402aea05d02b81560a204500abac1760af055dd82b415602beb05782b4157d00b805802a414c0a40445c02c01520a60520220051d00b805802a414c0880145b829c10e027e705b829c10f5e0a7043809f9c15e0a7043db82bc14e087b7054829c10f5e0a9053821ed01580a80528288108024e405a02b014a0a20420092b41520a5012ef02f814009f04b023803db00b8050026412c0940445c028013209604a0220031b00a004c825812808800c6c02e014009904b0220031b00b8050026412808800c6c82e4132019b904c8254033b209904b8066e413209700ccc825c12a019d904c825c12bae0b704c825e6412e08700beb826412e087b704c825c10f3e09904b821f5016809c04a8248108014d504c825402baa0b504c82575413a09904ada8274132095cc056027011a08a04200331814c096047022010e0068103c8184083020790388106040f2071030c081f40f20418103e81e40c30207d03c81c6040fe079020c081fc0f2061,0xf410eeb0ebc0e8d0e5e0e080db20d5c0d060cb00c810c520c230bf40b9e0b480af20ac30a940a650a0f09b909630934090508d608a708780849081a07c4076e073f06e90693063d05e70591053b050c04dd04ae047f0450042103f203c303940365033602e002b102820253022401ce01780149011a00eb00bc008d005e002f0000) else (0x3641920c7024f483641920c7e9068832418f920c7043811f9c1920c7043eb832418e087cf064831c10fae0cf064831f941920c5022ea832418a045e506a832418b9a0c906281179419a0c9062ea83341920c580030417c0bc05c02c0141820be05e02e01600a00204001820be05e02e014004080030417c0bc05802800810006082f81700b00500102000c105e02e01600a00206082f417204180830417e041c105f82e40830106082fc173820bf05e81070417e0bd05cff02fc1740b6057027807dfe0bf05d82dffc1820bf01fe082fc13e03fff06082fc13f820bf05780fffc1820bf057e082fc15e09fc105f82dc07ffe0c105f82df0417e0b704fe082fc16e0afc105f82ec15ffa0c105e80f7f41820bd04efe830417a0adfd06082f416bfa0bd05d82d7f41820bd05dfc03001720b605a02a0071820b90548267041720b504ce082e416e099b905b82d41337c0b805b82c814c09601b7b02f81700b7059025806dec0be05c02dc14c09601b7b02f816e0b2053025806dee0b705380dfd416a0a501ada829412a035bd05a829406be40ba05a02cc1440920197982ec16e0b3ee05f02c015e0aa053023af81600af055029811c02eee05802bc1540a604700bbb817c0b005782a811c02e,0xe5e0e2f0e000dd10da20d730d440d150ce60cb70c880c590c2a0bfb0bcc0b750b1f0ac80a710a1a09c3099409640935090508d608a70851082207f307c4079507660737070806d906aa067b064c061d05ee05bf059005610532050304ad047e044f042003f1039b034502ef0299026a023b020c01dd01870158010200ac00560000)) else (if page < 8 then (0xff070837c1afc20df06b833ffc1c20df06df0837c1b60cfe106f836c1afc00dd06d035019809c02e7e837419a05dfd06e835419bfa0e106e8177f41c20dd04efe83841ba0cdfd07083741abfa0dd06d8337f41ba0db06afe83841ba0dbe106c8324133b20d50648267641ae0c904cef03601ae0d206302580adec0d806b834818c09602b7b03781b00d706302580adbe0d7069815fd01b80d806a8348188054f406e03601aa0d204a0153d01b80d806a8310128054d506282540abea0d50628257741aa0c504aea834c18a095f506a834c18bba0d50698257741aa0d3062f983541a6053db06a834c0a7e60d706a834f6c1ae0d5069ef034019e0ca063023809ddc0d0067832818c08e0277703781a00cf063023809dde0df067813fbc1be0cf063f7837c19e0cbec06e034019a0ca0620233b01b80d0066832818804cec06803341940c40460133b01b80d0066832811804cec06e034019a0c404601333419608d026e6832c18a08ded066832c18bd60cd065812fac19e0cd065f403601a00c90630310111b00d006483181880880247403401920c60620220091d00d8068032418c0880247403601a00c90620220091d20d90648127a41a20c9024ec8344192049e906c8344193d20c90628127a41b20c9062f4832418e049,0xecc0e9d0e6e0e3f0e100de10d8b0d5c0d2d0cfe0ccf0ca00c710c420c130be40bb50b860b570b010aab0a550a2609d0097a092408f508c6089708680839080a07db07ac077d074e071f06c90673061d05ee05bf0590053a04e4048e043803e203b303840355032602f702a1024b01f5019f0149011a00eb00bc008d005e002f0000) else (if page < 9 then (0xfd07a83941abfa0f50798356000f107703b01d00d00587883b81d80e806802c00e10007883b81d80d005801c2000f107603a01a00b00387883a4162071f107682c40e3e20ed07481c7c41de0e9038f883bc1da071f107783b41d3fc0f007783a81cc0ce0377f03c01de0ea07302b80dde00ef075039819c0ae0377f03bc1d40e606702b80ddde0cf05781bffc1de0cf057f883bc15e06ff1077833c0dfe20ef06782bffc1e20ef037ff83c41de0afff07883bc19fe20ef073833fc41de0eb057f883bc1d60cfff07883bc1d7fa0ed06682b7f41da0e5056fe83c41da06dfd07883b415bfa0f10768337f41e20ed072fe83c41da0ebf807803a41cc0e405401a3a41920a9034f883a41920a9e90728324153e20e90728327a41ce0c9054f883a41ce0c98003841bc0dc06c03401410007083781b00d00500182000e106e03601a00a003070837c1ba061fe070037c1b40d6067027bf81c00df06d035819c05efe070037c1b40d604f017bf81c00df06d033813c05efe070037c1ac0ce04f017bf81be0da06b033813c05eff06f833c13ffe0df06b827f7c1ae0cf04fff837c1ae0cfff06f836c19ffe0df06d835f7c1b60d7067ff83841be05fff070837c13fc20df067827ffc1c20df067f0837c1ae09f,0xe840e550e260dcf0d790d220ccb0c9c0c6d0c3e0c0f0be00bb10b5b0b050aaf0a590a2a09fb09cc099d096e093f091008e108b208830854082507f607c707980769073a070b06dc06860657062805f905ca059b056c051504be0467043803e2038c033602e0028a0234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x6dc06db505a6cc165af0576bc05dad0566b4059ab0556ac055a905469c14da50526640319704b6541290007f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f03701b60da06c835c1ac0d506a034c1a40cc06583290007f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d206583290107e83041030107e83841830107e83c41030107e83c41830107e83c41c30107f83f41830107f83f41c30107f83f41e30007f83e81ec0ee06f01fa000ff07d03d81dc0be03f4001fe0fa07b037817c07e8003fc1ec0ee06f02f80fdfe0df05f81fffc1de0bf03fff83bc1be07fff077837c17ffe0f705f81fffc1ee0ef03fff83dc1de0dfff07d82fc0fffe0fb06f82fffc1f60ef06fff83ec1ee0df8003f41f40f407603701790007e83e81e80ec06e01f2000fd07d03d01d80bc03e4001fa0fa07a037017807c8003f41f40ec06e02f00f9fa0fa07a03b01b80bc03e4001fa0f4076037017807cfd07682f40fbfa0f507682f7f41f60db03dfe83ec1e607bfd07d83cc1b7fe0fd07d82effc1fa0fb06dff83f41f60f3fe07c03dc1e40e605b01dbf81f00f7073035816c076f706b82dc0efee0e706b82dffc1ee0b703bff83dc1ae077f7079835c16ffe0f707981dfe01ea0f20720350168074,0x100f0ff90fe30fcd0fb70fa10f8b0f750f5f0f490f330f1d0f070ef10edb0ec50ccd0ad50aa50a750a450a1509e509b50985095508fe08a7085007f907ca079b076c073d070e06df06b006810652062305f4059d054604ef0498044103eb039403650336030702d802a9027a024b021c01c601700141011200e300b4008500560000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x7082ac13206101580670415609902080ac033fa0a904c81f4052019f705482640ee02900cf882a413207101480678415209903080a4033be0a904c817c052019cf054826409e02900ce482a413204901480671415209902280a4033820a904c8104052019bf054826407e02900cdb82a41320370148066d415209901a80a4033e20a704c81c404e019e105382640c202700ce4829c1320490138066d414e09901a809c033fe0a504c81fc04a019f105282640e202500cf0829413206101280675c14a09902b80940339e0a504c813c04a019c1052826408202500cf8838412a071030805784192095030812402b008403fe0feff81fbfa07cfd83ebf607afc83e3ee0f6fb81dbea0f4fa81d3e2070f781bbd20e8f481a3c20e0f08183be0deef817bba0dcee8173b2058eb835baa0d4e9834b9e0cee68333960cae481238e046e283138a044e0830382040df82fb7a0bcdc80e36e0b6,0xaaf0a660a1d09d4098b094208f908b00867081e07d5078c074306fa06b10668061f05d6058d054404fb04b20469042003d7038e0345032e0318030202ec02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0xf1064829c0e2049013ff83f414a07f03e8097841920a5030812404bc20c10528184082025cd060829409a041012e4830414a0490208097fc1fa09903f81f4033fe0f104c81fc0e2019fd07882640fa07100cfb83c41320770388067fc1c209903f8184033fa0e104c81f40c2019fb07082640f606100cfb83841320770308067c41c20990388184033de0e104c81bc0c2019f106f82640e205f00cf0835c13206102b8067841aa0990308154033e20d304c81c40a6019e106782640c204f00cf08334132061026806784196099030812c033fe0c904c81fc092019fd06482640fa04900cfb83241320770248067c41920990388124033c20c904c8184092019df06482640be04900cea832413205502480673c1920990278124033fe0c504c81fc08a019f106282640e204500cf083141320610228067fc18209903f8104033fa0c104c81f4082019fb06082640f604100cfb83041320770208067c41820990388104033de0c104c81bc082019e106082640c204100cef830413205f02080677418209902e8104033ae0c104c815c082019d306082640a604100ce7830413204f0208067341820990268104033960c104c812c082019c9060826409204100ce2830413204502080678417e09903080fc033920bf04c812407e019c905e826409203d00cf082dc13206101b80672416e09902480dc033c20b504c818406a019dd05a82640ba03500ce482d413204901a80670416a09902080d4033920b304c8124066019c1059826408203300ce482bc13204901780672415a09902480b4033820ad04c810405a019,0x124011f711ae1165111c10d3108a10410ff80faf0f660f1d0ed40e8b0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)) else (if page < 13 then (0xf106b83240e2057024f0835419206102a8127c419a0c90388134093c20cd064818409a049f106583240e204b024f8838418a0710308117fc1fa0c103f81f4083fe0f106081fc0e2041fd07883040fa071020ff838418207f0308107f41c20c103e8184083f60e106081ec0c2041f107083040e2061020f7838418206f0308107c419a0c10388134083fe0c906081fc092041f106483040e2049020f7832418206f0248107841920c10308124083c20c7060818408e041fd07082fc0fa06101ff8838417e07103080fff41c20b503e818406be20e105a81c40c2035ff06082d40fe04101afe830416a07d02080d7c41820b5038810406bde0c105a81bc082035e106082d40c204101aef830416a05f02080d73c1820b5027810406b920c105a8124082035f107082bc0e2061017ff83f415a07f03e80b7fc1e20ad03f81c405bf60f105681ec0e202dfd07082b40fa061016f8838415a07103080b7c41820ad038810405b9a0c1056813408202dfd07082ac0fa061015f7838415606f03080af841aa0ab0308154057e20c905581c409202bcd06082ac09a041015e082d415604101a80affc1920a903f8124053fa0c905481f4092029f106482a40e2049014f0832415206102480a77c1920a902f8124053aa0c90548154092029d306482a40a6049014e6832415204d02480a7f41820a903e8104053e20c105481c4082029ef06082a40de041014f0830415206102080a77c1820a902f81040539e0c1054813c082029c906082a4092041014e482fc15204901f80a70416a0a902080d4053e20e105381c40c2027,0x124011f711ae1165111c10d3108a10410ff80faf0f660f1d0ed40e8b0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (if page < 14 then (0x51810e1808f00080023b601b008eb805c023ac016008ea0050023fe03f004fc00e0013e0030004f580ac013ce027004e1804f00080013b601b004eb805c013ac016004ea0050013a3049d1804e3009ff01f8017e0070005f00180017ac056005ea01500179c04e005e001000176c036005d700b80175802c005d400a00174608b93045c5804e600bff07e83c40fe07d038ff83f41c207f03e8187fc1e20e103f81c40c3fa0f107081f40e2061fb07883840f6071030fb83c41c20770388187f41de0e103e81bc0c3e20e106f81c40c205ffb070835c0f606102bfd83841aa07b0308157ec1c20d303d81840a7e20e106781c40c204ffd07083340fa061026fd838419a07b0308137c41c20cd038818409bde0e106681bc0c204dff078832c0fe071025fe838419607d030812fc41c20cb0388184097c20d506581840aa04bff07e83240fe07d024ff83c419207f0388127f41e20c903e81c4093f60f106481ec0e2049ff07083240fe061024fe838419207d0308127c41c20c90388184093de0e106481bc0c2049,0xc3b0c260c120bf00bce0bac0b8a0b680b460b240b020ae00abe0aaa0a880a660a440a220a0009eb09d609c309a1097f095d093b091908f708d508b30891086f084d08380823080e07fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x1fc0cc03f0133c01980700267003300c004cd60660158099a80cc02a01333819804e0267f01f8087e0070021f00180087ac056021e70138087fc0c003f0103c01800700207003000c0040d60600158081a80c002a01033818004e020660300098040c00218103f816c07e01b7802d80e0036e005b018006dac0b602b00db5016c05401b6702d809c036cc05b013006d6c04301b6002d8080036fe05701f805de00ae03800bb8015c0600176b02b80ac02ed4057015005d9c0ae02700bb3015c04c01757010c05d800ae02000bad815c0360177f02b00fc02cf005601c0059c00ac03000b3581580560166a02b00a802cce0560138059580430166002b008002cb605600d80595c0ac01700b3f815007e0147802a00e0028e00540180051ac0a802b00a3501500540146702a009c028cc0540130051500430145b02a006c028ae05400b8051580a801600a3f80fc023f0038008f800c0023d602b008f3809c023,0xafd0ace0a9f0a700a410a1209e309c1099f097d095b0939090a08db08ac087d084e081f07f007ce079f07700741071206e306b4068506630634060505d605a705780549051a04eb04c9049a046b043c040d03de03af03800351032f030002d102a202730244021501e601b7018801590137010800d900aa00880066004400220000)))) else (if page < 17 then (if page < 16 then (0x5b00ef40274c0279804ea013b1018d08086880c6880871010e2009840130803740138803e1007f8027c01b1e00f9e02f007cf007801e3401b3405a00d9a01d006cd0068016d006801740174806401324012005a4012005c802400b4802400f3805c00f3803c00f1402a0058a00d002c500480161c00f3003c3002c600598016c00bc08ddf938c77890c237e8bcf698b275f0ad3fc0f003f01c3f81c007e0307803800e0060fe06b01f80ade00d6038015b801ac06002b7f03500fc054f006a01c00a9c00d40300153581a805602a7f03380fc04ef006701c009dc00ce030013b5819c0560276a03380a804e,0x75b074707350721070e06fc06e706d206be06aa069706840671065e064d063a06270616060505f005cf05ae05990578055705360516050504e504c404a40485046504450425040403e303c203ad039b038703740362035103390321030902f102d902c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xf6073029eb02580afd81ac097ec0de06bee067013ef033809f7819c08fdc0de067de069033e50228097cc0e7cc047cc087ac047ac0879c0479c0879404794087ec0b604bbe05b029fb02e816ee816c097740b6053be05d02dd102781268813c09b4c08714087ec076033ec06602bf603f01dfb01e80eff01e80ef88104063c406202982031014f101880b7101680a7880c405f0406202fc405e029c405e02d9c04784082021c202100cc101080670808403b080740338404201f8403e019be03f00fdf00f805fe017007dd01e8076e807402bb605bbb01dcf807e7403b6c0776c027d804fe013,0x734071306f206d106b0068f066e064d062c060b05ea05d505c105ad059905850571055d05490535051404f304d204b10490046f044e042d0419040503e403c403a3038203620341032002ff02de02be029d027c025c023c0229020801e701c601a50185016401440123010200e300c200a1008c00770062004d0039002500120000)) else (if page < 18 then (0x5e82ec167e20c1058e082c4153e20b1056e082c415be20b1057e082c415f620af056f08284133820a104cd082741334209f04cef82fc13fbe09f04bee827411bba09d04ade827412b3a095046ed02e813c09c049022b6c177b608bbb045ed824eec127b609fbb04fcf822e7c127b609dbb04ece822e741273e09dd3049d9824e5c1272a093d0058028011c08c0446882c6c4143a208db1046d082374411f6208f8f046e7823c10f5e08f043cf823c10f9a0ad046e6827411b5a09d046d5822f24132089c7053821f1c12e087a704b821f1c11e087a7047821e5c11e087a3043c9821e2c10f0e085,0x73b071906f706d506b30691066f064d062b060905e705c505a30581055f053d051b04f904d7048e04790464044f043a0425041003fb03e603d103bc03a70392037d03680353033e0329031402cb02b602a1028c02770262024d02380223020101df01bd019b017901570142012000fe00dc00ba009800760054003f002a00150000) else (if page < 19 then (0x16c08604200db841920b804c8258110018b805a829414009904b022006a018fd07a03b01d60dc06d82f00f9b00d506082d41400990440063f816c08003f81d80bc04f01c00dc05e02900b7d02f81780bb05902abfc1e20ec0740340160070fd07883b81d00d005801c2500a803400e006a03001480169c0ce03f81780ba050027813405e00e006cb015806c01e00d406002d01480322e05a01d00780380120054a015006801c00c005e029003fe83c41c20d806a8340140060e406a0330190084022009002800c004e806082c01520a60520266e00f004001fc0e206802780c25006801c00dc06a03001780b40520088003c41d80d005801e40d2029a082a00d003801800a4048008bf03f810007f03c81b80c205701f5801c008003c81840bc05000cfd83cc167f60f3069fd83dc1e7ea0f3059fa83cc1a7f60f5079fb83d41e7d60cb055fd83ac157f60eb065f783ac197f60ef075f783b41d7ee0e7053fb83bc1cfd20e7053f783a41cfca0c5052fa839418bd20e5062fa83a41cbe60ebe7051f9839f94147e60e5eb072f38397ec1b60cbfb06d834fec1be0dbdf06d832f7c1b60d3f10688327841a20c9d106683274419e0c9fb05d82afec17e0bbbf05d82aef41760ab,0xe2d0dfe0da80d380cd50c720bdb0b920b3c0ae60a8209f70986092f08cb086807ec0796073206b4065005ec057b051704f504d304b1048f046d044b0429040703e503c303a1037f035d033b031902f702d502b30291026f024d02380223020e01f901e401cf01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x1c00860420182c20f005602000e206b02800c005a02400670035010006102d81600ae0550280110040014ff07a03b01b80c105e02a00f8028ff06c035c1a40c604b015bf41f00f106e03501a00cd06082f016808c03e01d00995406a01f40f206102c0154088014e806a83401920b805802a411008702400a3f419a0bc05802b414802cf806a02000f207603a01a00b805802a8110029ce0c905c02c015208804380a2000fd07d03d01e20d506681f3a41920a803c81a40519e0c905302581100870036a0218108054cc04302100995303901a80cc064021008a9c0ce03f81c40bc050027811801d5406a03000f205c02c011008003500a68033415a0a90500238111920c7043815809d820bf05401fc07e028ce05401fc0e206f0146683241600ad0500238111800860420102b010c0840167403601a00c905c02c01520880438120051f00e004001fc0f206803081600ae05001c0083b817c0b0057829810e02eff06d030417e09c049022bec1be0bf04e0248115e00e006a02040f2054fe06f034018c08e03881bc05ffe0c105e02e01600a00206702b80fe07103780bac20ae03700f806002f013003b401600a004582238010006102e01600a003c010007402800ce806a83401920c60440123f41c20c105c02d4160040a6033015006c02e01400880280067f83b81b60d0067832410e04efd07883b41680a50510210049fa0fb079836813c09c049022ba01b00d0064823c1100870247c038010007903b01a00c205e02c01400700208f043813805dfa0e106c034018206002ec5c0e406a0330190084022fd06e034019a0c40568230099c20c904c825812808800c5f81fc0a804001e40dc06102b80f8051f00e004001e40ec06803081700b0038004f403601aa0cd06482200916107802000e206e0340140061fe0ee06082c015e0a604700bbb41680a5051021005a024d906482a013205d0140077f41e20c105e02e0140040f105c02a414c08803480a2f20f004001c40dc06802800c2f209c030815407802000e8050019fe0b805b82c814c09601b540218108028,0x17c9179a170f1678160815b215011490140613b0131912b61252120911b31184115510fe108d100f0fb90f7d0f340eeb0e950e660e370dad0d160cc00c6a0c210bd80b750b1f0ad60a720a3609ac09560900088f082c07c907660703066c063d05e70590052d04d7045903cf0379031502b2025c020601b0015a00f60085002f0000)))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then (0x7f83f41b40c105c02c014009c04902280816007002000fe06102e015c0a0049ec06e03341940c40265c01e008003881b00d0050020f0035810007603081780b00570280118040016bc03e00fa07903b01a00b00389702b80e204f01f00bc04dfe0fd06d835c1aa0ca8003c41d80cf05802bc0e1d00d806483181880489402a00d003801b80bc052008da06082fc15e09c049022ae007f03e81c40dc0680280134061920c6057829812c0870036783341600a004e8238111d80ea05e02e81600ae056829014408c04500bec00e003f81c40c205802b8140041a00c9063031011007903881a6000fd07d03b01b80b503e49816e0af03300d805c027011001a680b403e81e40780350148090029d80dc062030016204c0205e01f008003c81a00b005501a80a6e00f004001c40d606802800c38017c0b0055029811c0600177203801680ac05282100c0035b404201d008803c01c009002800c004e406a03301900b404201d008803c01c009002bfc1fa0f107703401600ad0387e83841820be05c02b41417e07883bc1be0af04001fc0ec05e01f7f83c41c20d806b82800c17007802000fe071034017c0a003f0187202d01580a5051021006a02db003fc1be0cf04001840b00500104d016807703a00e006e035012005c029aa0b8050026412c08800c51c084022009002800c004a703380e205e028013c08c02f9483e010007903b01a00b0038f805402000f207403401600700300148098011e00e004001c40d806102c015c09e0300178083f41b40c105e827812408a8c01840b005701b80a40320149402a00d003701a80c005a0290134001c20de06803241400990305e01f008003c81a00c205701c00dffc1e20c105f02e01400408003f41e20d005681e40d2029fd06e81840bb4003c818408203e01e00a6c00e004001f40c20580268082c007f03c81840b8058028013c0412c05601b006a03001680a80192c05601d40d803501800b402a00cb7c59304f02700c20219481400600200070030011b40c105f82dc1380920455a02a00e806801e00e006a0300148090028008fd07883b415809c046822810800cd604302100ad5c08604200bbc010c08403867021810804e,0x1907187d180c17c3175f16c81664160d15c4156d152414c0146a13f913a3134d12b6124511e2118b111a10a910530fe20f7e0f1b0eb80e3c0da60d430ced0c6f0c190b9b0b380ac70a4909f3099c093808d4083d07a6075006ec067b061705a6055004ec04bd046604020391032d02bc0270021901c3012c00bc008d005e002f0000) else (0x1648114086042002800c004ad008a0420028009930c460b601b63a31282d806d798ba20a80145d02d2828813c02200f5ea2e082880457a0b7e0a20115e62de8288045740b4e0a20115a62be8270039930c460ba01d6122f482b0059a7c19c04edde0e003076b07f01fb771b1f631a7f4f19df3b193f38192726189724188723187f1d184f1117ef1017e70f17df0917af0817a6fc1746fb173ef41706d215f6020f77dc1daf6838dd88677880b56b402181080060024eb0800202c00e003f81e40c205702800835016809c04a82100aa035ab03580ec05e02c015c08c03700ccb01fa0c105e82b00d803001680900194102800c004000e0060022000ff07883b019e0b00387f033810007f03b01780a004f02300f805ff00c004001f40f206802c01040700350180066800c004001fc0820380178083fc1fa0f407882ec15a07cf106482e01520a60144b015807d02680f006002d0125f81fc08003f81e80ec05e017d0018008002080e006a02d0107202d01500a5051021006a029ff078830416e0990204b0158084036011007802e01200500180096007002000c205e02c01400632805401c40920380148092000ff07883841b80db06c0282500a803400e006a02d0148022000ff07883a01a00af0385ec0e406a0330190084022,0xedd0e840e450e130de10daf0d630d310cff0ccd0c9b0c690c370c050be00bbb0b960b7e0b660b4e0b360b1e0b060aee0ad60abe0aa60a8e0a760a5e0a460a2e0a1609fe09e609ce09b709a0098909720933090e08aa085407e30765070e06b7062d0596053204dc0493042f03cb0367030402bb023101cd0176011200ae00570000)) else (if page < 23 then (0x5e01f008003f81e40d005802b80e38016c07f03c81dc0c1fc0f607003601ae0ce063027812c07f02b013f601820b7050026411008700c6c02e016e0a004c822010e0188003041780b70580280081b00d706082dc13208800c64831815e0a904b021f601aa0cd0648318110048d7064830416e09904400630416a0ad0548298110028bc03e010007f03c81a00b003700cf703041760b005782b411c02eb883e010007903a01a00b0038bc03e010007903401600aa04101ad8410804d0220090028008002fe83841ba0ba04f02481157007e83c01da08003881a00a0030fe04302100fd4e084014009ea414e084013cc825c108017fd07681b68a07203501980c804201152c0b403a00f007002400a93816807401e00e00480151804c02100b004401c0090034014006002440120084028011006002400a00480180097b021008802400a0030012da042011004801400600249c084022009002800c0048b810804401200500180097904f017807c02000f805801d0805002200c004802000a0038018008002d5c0a003001000380180089a814006002000700300112f02800c004000e0060022c2050018008001c00c0045e40a003001000380180088c81400600200070030011570420110048014006002000b350420110048014006002000b2d0420110048014006002000b2f0420110048014006002000b290420110048014006002000b610420110048014006002000b4f0420110048014006002000b370420110048014006002000b4d0420110048014006002000b790420110048014006002000b550420110048014006002000b7f0420110048014006002000b410420110048014006002000b0b880a0d002871836305800c22c10bc1b005892c45906f017b3a188829004930092e0ee0374c024b83b00d93a89820f603b5a808e04400380115f012408a009002ac915a4124012,0x157f150e14c5142e13cb1368131112bb1272121c11c6117010ff109c10380fc70f630f0d0e9c0e6d0e3e0e0f0de00dbe0d670d100cb90c2f0ba50b4e0af70aa00a4909e5095b090408ad085607ff07a8075106ed0689062505c1055d04f90495043103cd0369030502a1023d020b01da01a801760145011300e100af007100320000) else (if page < 24 then (0x164812408a0420048014004fe05f82d815c0ab04f00fa000fd076037c1b80c105e02c014009c04902280f80408003681820b805b82c014009c04902280816c0a803f81d80d003801b80bc05201600478035016809c04a82100e1e00ee05f02c014c08e03800ba000fd07d03e01e00d806803241880bc05402200f80680245f81fc0df04001fc0ec04f01b80be9c0ce03f81780a004f02300be000fe07e837c1b40d606703301820b0050027011a08a0420178081c20df06782e81380920457602f01600ad04580b3841be07f02fc9823c09c02ebf03f81de08003f81d80bc037017df81fc08003f81d80bc04f01b80bee00f003f81e40e206802780c2a80d403c81d00b805502200d40334e06701fc0a004f025011801d3405a01e40e805501e00d4048019ee070835c19e0c9047013ae00f004001c40d005002680b6e00f004001f40e206802800b6f00f804001e40d005701b8066ac0d603f81d80b0057027811802dac0c105c815806c018d606082e413205601b5e01f007903b01a00aa03500cfc03c01d20e4064831815e09604381a3f81be0da06b023c10e05e9602b00e206c01e00d405a0290067703681820b0057827012e092047022810e02eee06d03041600af053027012408e04500bb3015809c0468228109b00d5066832411e08804381231814c06602b012008e04201b00a004e0220036301c80d40660320158090047021008800dfc0f807303781b00d706302d812c07602b6802c015e0a0046022010fac0b603f81e40ee036bc03e010007f03c81d00d003701ade01f008003c81a00aa03500cde01f008003f81e40d00570148066f00f804001fc0f2074034015c0ab0007e837c1b40c105c02c014009c0490228081fa0e106082dc1600ad0204a015006801c00c0052023a6033010806c02e013808802400a00300128c0d706481980ac048023810800dae0c905c028013208804380633c1960c105f82bc15809c0490234114084d706482bc152099043df81fc0e006702000ec071030015c07dfc0ee07003581a00cf063027811c07f02b813bac1a00cf06302c015e0a6047013805d7007802000fe071034014005f7807c02000fe079034015c070019d7063029813e088043801bf41e80db06c035c1aa0c402a5bc2c982781393605b01fc0ec03801b80bc052016fe07803bc1cc0ce05581bbf41820be05c02c0140040,0x1b051aac1a5619a41919188f183917d6171716a616421569151314ca149b146c13fb138a132612b5125111e0118a112610c2105e0fed0fa40f5b0ef70e7a0e240db30d1c0c920c490be60b4f0ac50a3b09e5099c092b08c7085607e5074d06f706a0061605a5054204b8046f03f1035a02dd0279020801b2014f011d00ac00560000) else (0x4b815c07f03880ec05e02d010d3821006e0279402a007003001780a4048008003de415006801b80bc0520198003841b00d006082e01600a004902280c0040ff070836019e0c10500182aa0f804001e40ec07402c00e2b815007f03700e006e02f01480900433405a01d007e03c01c00dc06a0270125e01f007f03e81e40d005801a80a6000c105b82bc1400990205c01e007f03c81c409e030014de01f008003c81cc0b005701c00d75019806102e80778419e0b004c8238118088e806082e01520a404400a3c41920b80548290110028fd07603ac1b60d00668310099dc0db068033c18c08e02776036c1a00cd06202300992805401a006a0300148098011fe0fd070837c1a00c105e82481140608003f41c20df06783041700b00490228081fe0fd070837c1ba0ba049022bf817e0ba05b02b813c02f8003681820bc05782801380920450102e00f004001fc0e206c02780c3b81a00be05802bc14008c04380bb401600a7050023010f5a011402900500278015008003c81a00c205e02800e00600290130066b4022803200a004c001e20ee07603a00e16007002000fa07903081540a0020b805802a414c08803881a4073f00f004001fc0f207603881a00b005001c00be500a803400d406002900c8016fc0fe03f81f40ec06e02f00fafc0fe04001fc0e206702f015c07dae0c905b82bc110087f606f03601ae0c905b821c0ad5a011400a0030012f01680b005682a81500a204a823006a02c014f140aa04d97035819c0ae038815807c02f0134b015807102680f006002d0127f03c01920c705f02c015e08e04381fc0e202ec90438158090047021009c04401200500180098c0b704b0238110087013801a000c105c02dc15e0a00207f03ec1ea0ea06d02e80f57e07f02000fe07102f015c06e02ff807802000f207403881b00d005702800e00612805401a006a02d01480676016e0a9050026410e018e106802c015a09d0470222fc0fe04001fc0f207102f00dc05f7e07f02000fe076038817806e02fb882100880350168064018005fe07803981bc0d0067833418c0ae04701b809d4c06601c40b8050026811005b4e06701b80a004f023007c02fd80dc06a83401920c004601300815406a01d00b805802a8134032005,0x19ab1947191818a7185017b8176216fe168116031592153b14d71466142a13d4137e132812c5126f121911b5113810ad104a0ff40f760f120ea20e590e1a0d760d370ced0c7c0c190b820b1e0aba0a490a00099d095e08c708a4083307cf073806a1063e05e7059105200489043203dc0386031502a4024001a9014500e100710000)))) else (if page < 27 then (if page < 26 then (0x2b8158031014da02100f205502200f00700350120030010005e803901c00d40690330190090042014008a9c0ce03f81b80c2050027811801dd60cb05802bc14c08e0177803a01b00d006482200e00480228016000fd07d03cc1d80dc06a82f2c00f007002000e005802b813c041e00e905481e40e0069fd07883a01a00cd05802040e1fe0f105b82c015e0a604700bb8419209904a02200ae03700bdbc2be836c0c2021b7857d04f02700c2021c505a02b014a0a201270835c132094044021c0310007e83d01d80dc05d81f3a01b00d00648318110045bc03e01ea08003c81a00b004101ad3819c06e035817809e04d0235e01f008003f81e40ce05801c00a7f41e20ee06802c00f2069024fe83c41dc0d005801e40d2029ee068033c18c08e03f81840bf2807883a419203801800a404c008f807001fc0f2071030815c0700290104d016807902a80f007003501200178183c00e11902200d4052014006002000b820be05c02c014008103f81e7781b60cf066831811c04eb003800fe07d03081700b00570285581ac07602c015c09e04601b807ea80d402e01600aa05202200d73017a0a5046822b3017a0a504682280195606b01d80b0057021805ac00e004001840b00570278083841920b804c8258128088dd06a02d012a0920420053fc1e20e106c033c140060bc03e00fe07903b01c40b0038014c600f205701c00dc04001900a0023601820b804c82581280888003c41d60d005801e40d2029a003000f206102080f8070030ff07e83ec13c09c049022b141680a8052828806a029f606082e016e0af04b021c06d1803c815c06e03100c8053c41de0e906082fc1720b005782b414802cef076030417e0b905802bc15a0a40167703b41600af056829811c08d0177e83c41820b0056829011802c8003f41f40ec06a82f00f9e60dc06c035418809402a7e83c41820b805682800810007e83d01d80bc03e01840bb7807c01f40f2068030816006a019b083e010007f03c81a00b003700ce601300420198003fc1820bc05782800817807c01fc0f2071034015c0920389483c010007f03881a00a002f,0x182e17ff176816de166d1617159a153614c5147c141913b61353131412c8127f122911d2117c110b10a710360fd30f700f0d0e9c0e1f0dae0d890d250cc20c6c0bfb0b8a0b260aea0aa10a4a09e60990093a08e40873080207ac074806e4068e063805d5057e04f40477040703a4034d02f702a1023d01cc015b012c00d500640000) else (0x3f41b00d50690310128054ff07e83041780b00578280081ae0d505c0280132094044021fc01d00d806303100e0048f0054829c10e07002080feb4031816e0af04c822811000a0034d816c07f03b00ec07003701a805bc01c00ce04001c40dc06803081780b0050027811bc01c008003881b80d006102f01600a000ff606f03601920c004c821c0ac040b0816007002000c8058028008b803f41da0cd04001c40d00500187e83c41d00e106682c00e17906b03300ec05e02e016c0b0057028013408801600653819c07f030814009e046017fe83c41d80e807082c00e17807c02000fe0790398160070035f406e035c1aa0c404a0152000fd07403841bc0d806803241460a004401237c1477e07f03ec1e20e104001fc0ec071030817807dfc0f004001fc0ec07103401780a004101800bff81e00be056828c05dfa0da05e82b413c0920457f82c014608d01753819c06e02f015c09e0490077e83c41c20d804e8182800fd060028c0fe03e01c00d4060020ec05e02b41540a4016595051807a5205002780c005e0200060022800f1060028c10003801a80c00416502500a8049022810c08401c00d405e02d01480480140080025e01f007f03c81a00aa03500cca015003801a80b40520260044001fa0f10740334160070b0038010007f030816009e0209602b00fa06c01a80b405200cb003800fe07d030815c0aa0509603f41820bd05601c40d803501680a40195a0147fe0fd07d837c1ae09c049022af20a803400e00600290120022f00f804001e40ec07402c00a6e007f03881b00d006102800c005f7007801fc0e206c030814006002fa0828c03fc0c147d00d70678324132048fe07e83e01c20de06c03401800a00400183f41600a304600b3f41c20dd04302100a99e0c906082bc14008c0447f03e010007f03c81d80dc06802f016007c038b803c01600a3043021010007f03881a00a0030fe07002000fe07903b01b80c204f01f0067b01600aa046021810804101e80b3741680950420154029700b605802b814009d04a810005d7e0b8053828013209404402100310007883a019e0b005781c2f00f803c81d80e806802c00dc06bfe0fd078833c1600ad0385702b0150031,0x191e18c81865180217ac175616e3167215ce154414d4147013ff13a912f71293123d11cc117610de10c910310f9a0f510efb0ebf0e5b0e120d940d4b0d260cc20c510b830b1f0abb0a640a00099c093808ad0895083207ce076a06f906880665064d0604057a053e04f5049f0408037002e60276022d01bd014d00f60085002f0000)) else (if page < 28 then (0x26c07601f00e006e02300b64d06b015aa414e08701b00bbb81820b705802bc10e02ea401e40b0050024811808802900453819c07f030814008602fd606782981320880438158090036003593056028813802c0110078039a00c1058028813209204702301152e05701fc0dc03b01780b404d69c1500a202d00e805002200f4600b00380100064026008ee06b834015008703f81840be028a7033815007f030814008c02f0147402a01320540260120051d00d505402640980480145401c80d4066032016807402800f0072000ff07e830416e0b50207f83f41820b705a82c01414e06701840b6050027813408c00efd07083041700ad0205c01e008003881b80d8068fd078830416a0a90500102f00f804001fc0f207402c00dc0336004001840bc05c02c01400832805401a0082037014801ef00f804001fc0f206802c00e006f4f05601b007803001680900197807c02000fe07902c015407003701afe83841b00cd0608183c41d00d0064831818809904401c40336107802000fe071034014005f3605b01e40ae03e01c00dc04c0198003fc1820b80578280081f00e004001f40f206803081600aa05001a80800330c084005d801c007903081700b0050020dce2d2fb41fb5a0047648087e20d8064831815208802478834019a0ad0500238111fc08f04381f80e206ffe06702b80fc071037eb829813208e044021c08e006fe06082fc16c07e01ff782fc1560a204500aa100a004401780b404802000a00380100059402a008203701780a40480088003041780b50580264081fc0ee05802a814c08e03f00bbf81de0ea073033815c07ef807003641a80cf05b829812c088043816000d6007002000c205c02c00c6500a803c81a006a0300148017f81920c704381f80c205fed4703d0067832818c08e030817c0affc0f107783ac0fc00fef05d02b81560a204500aad0150074034015407803501800a4048019ff07e83041780b805b82c01412807802a00e006802080e006a005,0x16b2165b163615fa15a4153314dc145f13f91389132512bf126811f81187113110db105e10070fb10f400ef70ea00e4a0dd90d750d1e0cad0c490bcb0b820b050aa10a3009d90935091308af089708810869085107fb07a5075c071306b00667061e0594053004d9047604200389033202ce0278026001fd01b4015e00d400710000) else (if page < 29 then (0x6a033010e04c0248117f41e20ed060021c10004c02080e006a0208003f41f40f8076035418007c03c81a00c2058028013408203801a80c3f41f60ea07303901b60a2d506802e01600a004c823011008700c4001fa0fa07a03541980ac046822810807c0065e01fe0fd07d03e01e20e406a83341600a203e01e40d006102c00e006b0007e83e81e20ed07303541980ac051023411408403e0033fc1fa0fa07883901aa0cd05802880f8070d006682e01600a5050026412c092047022010803500c00165210007e83e01d80dc06002000f8079034016008203801a80c0041fa0f10768130059800a804001a008203801a80b40520200045841f00c005402000f206802c010407003501480800112805b82a014e08703400d40600290046a021c0a8004ff07e83c81e20e806802c0144070ea06f833819608a0257f037c0fc06102fff83f41f60dd06a827812408aad20d40490153f41aa0bc050027413208cf807002000f206803081600aa050026810406bc80b4056029414408401a8017f41e40f10768398145c008003081600ae05002780c005e0200060023fc1dc0d7068033c10e04ed7060028011008702000d4030015ff07e83c41d00cf05801c37715f414405a02100e804401e00e74035c1aa0cd064828812408a043fe83d41d40e605a828bfc1e40f10778390145b40d606a034c12405702ac001fa0f107603901b80d005e02c014407c0387f83dc1d40e405b828bfc1fa0fb0730390145fc0f807803040d00600280120081bb8b260a2021008bf81f00f005801a00c0050024010338191c0859d8c9a042c9e042fd07303901c20d506483041780b0056828813809204501f0081fa0fb07303901960a204f027012408aea06d033019608a02575036819c0cb045012bc81b40d606a034c125e40da06b034c124052f206d03501a60920297903a81cc0e405151024811408604275036819c0cc065822a3205002780bc0520200060023a01ac0d0051021c0ac0540270122500a803400e005e029003ff03d81c00d806302dc15208804381800adfc0f706b81f80f2077bc814009e02f0148080018008ac05401b00d003c01c00b40520240060023d81bc0d706a831814e096043815bf81e20e806b835414408703f0123a01c00d5068033c1440870300122500af053821c07003701800a4048008,0x1a8b1a4219b818d2187c17ff1767168115c21538147a13a1136512db122911ab117c110c10c3108710240ff20f9c0f050ea20e590dc20d6c0cfc0ca60c330bc30b7a0b310adb0a4309fa09b1094109020892086d08480830076506e8069f0656060d05c4057b053f050304ba045603e6038f030502bc025801ce015e00ee007e0000) else (0x2580ac038813407803501680a6da0ac0160018009fe0fd07a03541820ad04c821c0f8040d506082dc13208700c7f83f41d80d506082c015a09904381f0081e00a804001c40d005002680e006a02d01480235c1920a004c825010e018ff07c03c01820b605802b015008704001e40d005802a814007003501800a4011fe0fd06a83241820be05e82a013208e04381580510007f830416e0b004c8103c0100071034014009e0300178080018008f804202000f206802c015409203801a80b40100058003fc1fa0ec06a82f015a0a004f026410e07cf005401e40d2049a083e010007903401600aa04101afc03601800b4054028013209404400e00312904201540920350120030010005fd06683041600ad05200b3c814009e04901c00dc06a03001780b40520200060022b0150071034013407803801a80b40520089403f815007e03c81a0082035002f4034017a0b805802b01520a004c821c108035014006000bfe0fd07d83541780a004f026412408c0457e83541a00cc06082f41600a004c822811008704201040310007f83f41e20ef07603541780a004c821c0f90007f83f41f60f4076035417809e04902280f9f60ea07303901a60a2b404201e40aa04901e00e006a024006002000bac0ce054012408e0288003f41d20cd06082c0150099042010006a02c0140017901680a80528288108035002ff83f41f40f106683041780b0050021c0f80409a02d00f207301e00e006e0350127f83f41f60f10748324145b00a004c824c1100188003c41d80e906803241820bf05c82d01600af05682a014408403800d4058029ff07e83c41d80d5068030417a0b0051026411808703e01c2000ff07e83c41da0e606a830417e0bc051021c0f90007f83f41e20ed07303701aa0bc051021c0f9fe0fd06e83541820bf043fe83541780ad05002741334c06601840b6053028013408800cc4a0da05d010be016c0ae05602a010007903401600aa03801a80a4011cc0b605702a014e0a204200a2be82a014409c02d00e805002200f0073401980c105e82c01580a204c824811c08a0426b02d815807903b80b39017e0b805a02c01580a90510280138099043821006a02800c0017f41e20ed05a029414408401a80a7a819c0cc065822809e04dcc05e82b011a08a0427e83d41e20ed07303541457807c02000f207302c00e006e035d505f82e014e0a004c822010e08400c4001fa0fa07c03b019a0c003e01e40d006102c014008203801a80c3b01600ad052022c059fa0f106002a0146080034018407003501800a40410007f83e81dc0d705f01fac00ff06f835c10006102c0140041fa0ec068033418809d0265e415008403c81a00880350148050010005b003f41ba0cd03c81840b0050020c001fa0fa07c03b019a0bc03e01e40d006102c0140082035,0x1fea1f861f491ecc1e831df91d621d0c1c0d1b691b121a8819e4194c1910189f181517a4174e169e161415a314e5145b139d1305126d1224118d11441092102f0f980f270ed10e880d880cca0c250b8d0b370ae10a700a3e098d092a08aa081307ca06f20682062c05e3058d051c049f03c6037d02d90282021101bb013000bf0000))))) else (if page < 35 then (if page < 32 then (if page < 31 then (0x3801440840300012980fd07883b40c2055028011005800cf8078030010007903881a00b0050021010406a030016808804001200500180099c05a027010807401e00e004800c004d604381980ac04e023804800c004ee06f035c19e0c9043813ac983681740a204f0270084022c9859305d028813c09c0115c02d014009c04c825811008402a80d4031fc08403f0013c01080700027203581680ac052828810805601afe83c41dc0ec07082c00e1f00f507903501680a503a6002000a004d02080e006a02d0100038011ac0cc05b01e40ee04cd605b02a00f20770144001fa0fa07c03c01aa0bc03e01e40e206803081600a004101af802b0082031c105880b80597007f83c01de08003881a00a004e0187f835c18209f04c823b700f807203501980c805d02d01500980420110072000ff07d03d81dc07e030817c09f2907c02000f206802c015406a029ae05601c40639c07203501980c804e0210018009fa0da068030417a0af0490230114088ad20ac0510270124061016008402564c1500a20147c03c015c08003c81c40d0058028013c08403701a80bc05a022009002800c004f005702000e2068028013c07c02f01359305d02d814409e04e00da500ae05602a00f206801c00dc06a0290045a705402880c205a01d00a0044021fd078830416a0990204001fa0fa07c03b01c80bc05a02cc0f80748003fc1820b00540264080036014708324160099045822218108013ec06e035419a0c90568133b01b80d5066832411804cee06f033c19208e043813bb81bc0cf064831811c04ebc03f81f00d605b02000fc07903401600836007f83f41e80ec06a830413208704001f00f206102c0140082020b003f41ba0d503c81840b0050020dc40a0030010002c0114803401600a00490218022820500180080016008bc81400600200058022680b403a00e006a024009f603901680ac052828810807c03681a80980350160018009ea0b4056029414408401a80b6c00ff07e83d01b80d506082b413208704001f00c20580280083fc1fa0ec06a830415a09e04c821c0f96007f83f41d80d506082b413208704001f00c20580280083f419a0c105e02b414802c9403581580a803401580700350045601c80d406603200b000c004d505b82a41400990438062e00f004001c40d005002780bfe016808003c81a00b005501e00e006a029002ff83f41820a904c821c10804001a80a0030005,0x1b8a1b4e1ad019d1195418e4188e182817cf1745171616e71677162115cb154114f814af13e313b41385130712be121a11a9113811091099101c0fa90f770e780dfb0da20d170ca40c5b0bd00b5f0b160af40a9e0a4809f2099c0911083807c7077d072606dc0692063b057d051a044e03d1031202bc024b01e80192012e00970000) else (0x4a01fa0f106082d81500a4047821c0d003801a80a40112808003fc1fa0ce06082d81500a0034013808003801600a40110007f83381820bc050013808002eff07e8380132084030010006a02800c0017e01c008003c81d00c205c02c015c09e03801bc001fe0fd07883ac1d0070f807802000f207403881a00b005002780e005f7907802000e2068028013c05f7908003f41c20d004c81d00d006002c01540a00490220050011fa0e106a832418206094030416c0b105401a00700350148023fc1fa0e106b83041320920450180081fe0fd07083601a00c1058028012408a03001025010007f83f41ac0c105402800d005602000e006e0350148022e20c005402000ea06802080e006a03001480800115407e83841ba0d404201e40b004c02480d400b7007f83c01de08003881a00a0030ff07e83841be0c105e826410f2c05601c409a03c01a80c005a0058003841920c105c02c01320920440180081800840200013fc1fa0fa07603681aa0c104f024811407cf804202000f206802c015408803501480300100058003fc1820bc05b8280132040ac05400d4050025002ff83f41c20da06a8304160099049023010e040ca035016809c04b021008802400a0030013f41c20d005402640c005402000a3d817c0b805b825810e036013d40210092009ff07e83841ba0c1058026412408a0438103f41d80c105802a014808c01600a2ac0d603c81780b005702300dc02d2c05601b008203501800b405200c9602b00d804d02080d405a029f105880b8059fe0fd07883b81a00ad0387f03f41e20ed04201f808804101a80500110007e83841aa0d004c81830017a0ba05a02b013804101afe83c41da0e005401a00c004101c00d4052008002c001fe0fd07883b01aa0cd0580280138099046821c0f8070ff07e83c41c00d505801f00e00600068017f41e20d50540180050018fd07883841aa0990307c03d41d60d405a01d2f415a413808f043808803c01c0095301fa0e106e81ac0a004d0220033841a00c90580280132094046022010e018cc04201300094807f83c41c20ac04c81a00c0058028012408802c0047e83c41d00e106603241880b0056026411408804382100c000cddc57d051016808403701a80cc04401e00e7f83f41e20b005401c009c04c0146802fc1700b0053828013a099044021c108018a804200a0009980ac04a82341140840065e42000fd07083501a009903a01a00c005802a814009204400a0022000e106a034019209904b024811008403000d40300148003fc1fa0ec06e030415a0a004f025012408a03e0072500b605702b015006801c00d4052008ff07e83841b40c105e826410f0007f83f41de0ec07083041780b0050021c0f8040f8054021010007903401600aa04901a80a4010005,0x1f871ed51e091d981d0e1c771c201b891b251a591a1019921915187e17b2170d1675160415a1153014a5147613ec134812e4129b1204117a110a10a710780fee0f7e0f0d0e9c0e380e090db30d290cd20c6f0bcb0b0c0a820a2c09e3099a092708b6082c07fd074b068005f3058304ec04bd0467038e02dc022a01ac014900a40000)) else (if page < 33 then (0x3e01a80cc05402000f206803081600700350140017a01a00c906302d01580a50510220090024ff07e83c41aa0cc06483041580a204c821c10807c0388120031fe0fd07c03c41c00c1056826411408704202000f807903401840b0050026810006a0300024001fa0fa07603701aa0c504a81f3e01c80d406803381980c905b02b815009904201e40e806e03401840b805802400f8070035002ea033816c0ae05401b80d005401f00e0052008ff07e83e01e20ea07203501980c906082b015009904382100f206c03401840b005002401000700350148017fc1fa0f107503501980c906082d815c0ac054028011408704201b00d0061028013408003801a80a400b980ac00680165210007e83c41d80e406803301820ac051026412408a04201f00e00500180080018008fd07c03c41de0ea07003381880c105f82e816c0ae05682a01480a204f026410e08403c81d00d006102e01600a004801c00d40099d8b260ba05102781380420116b83401920c404c821c091cc0b605702a014e0a204200a7fc1fa0f807883b01c80e006603041580a804c821c10807c03c81c00d006102c014009004001c00d4040004e406601d00d806803281700aa05002680900196106701b80bc050027812801d0007e83c41d80e406803301600ac051023411408403e01c0019f00d605b02b815007903a01c80d406803201600ac03801a80c005a0290030012000ff06803301820b005782b013208a04382100810007e83e81e80d506602b011a08a04201f3e01c008003c81a00c205802b813c0700370107c038016c0ae05602a010007903401840b00550280134070035014ff83f41e20ec06a83401980c1056026411408704201f00e0040f807002000f206803081600aa05002680d4052020e806a83341920990247f83f41f00f1074038019a0c9060026410807c03c81c00c205802801200820350180017fc1fa0f807883a01c00cd064830013208703e01e40e006102c014009004101a80c00520059604a01580a801e00e006002f01680a404800f00600230010005002080e006a030016808001c008002ff83f41e20e807003301920c0054026410808003801840b005002401040700350148017fc1fa0f107403801a00b004001c00c205802b814006002c0100030011c00d6067030015c0ac05402000c2058028013408203801a80b40520240060023fc1fa0f1074034015a070fd07883b41d00e006703301920b005702a014009904382100f206102c014009004101a80a4030005e004001840b0057028013c06002f0168080010005f107783801ac0ce06602b015008003f01b00c205802080d4050005e807203401980c60440210090004ff07e83e01e20ef07503a01c00cd06002b81580a804c823010e08403f01f00f206603201840b0050024010406a004ff07e83e01e20e8070030413208704201e40e006603201840b0050024010406a0300148060009f00cc04001e40ec06c03081600aa05002680e006a005e406a033018a08402a8137fc1fa0f807883a01a80c0044021010007903801840b0057028012008003801a8090018008e806a83401980c905802b014009904382100900188003f41f40f407403541a00cc05802b01500a0044021c10807c02400a000bfe0fd07c03c41c00d406082a013208404001e40e006903081600a004802000e006a005e806b834019209904381235010807403081600aa04d01a8090010005d404201d00b805802a813406a02900a00175010807402e01600aa04d0148090028005fd07c01f80f205802480d4031fa0f106082d01520a2050026410e08402000d4050018002ff03e015008003f01f40f2071034016006a005ba05b028813c09c04902281080360027c03c01c20c104201e40d2058024810406a018fd07c03c01c207d03c81a00c205802080d6800c00400104078038004de42000fd070834015009904201d00d006002c01400920350147e83b01aa0cd0648230099fa0a804201f80f204001c80d40312807f83f41e00c1054028010807903801a008003801a8022500e005401a00c004101c00d400b0007f83801820bc050018008002e,0x2eda2e362dac2ce12bbb2b4a2a172980282626d926aa259023f5238f233922d6217c20e520811fb51eb61e111d861cef1c171b4c1aa81a5f19461820176e16d715be14d913da1384124411a010c810580ee40db10d000caa0b840ae009ed08d4087e07f4076a06e0067d05bf052804ab0414038a03330267021101a100e200710000) else (if page < 34 then (0x12906b834019a0c9050026410e08402400d4048018006002000bec0d806b83541a00c9050026410e0560240063d81b00d706a83401920c604c825812a08702b0123c015808003881a00a004d01e00b404800cff077030416008703f01bc0d404e01b80a404e0220027f83b81820af053021c05d6008003fc1fa0f406e03541820bc050026411808704001f00c20580280083d81d00d706a83241400990438158090018f006602d81580a804001c40d005001c00d806a029004748324150079034ff83f41e00c10540280080031ff07e83c01820a002000c4053fe0f007003441820ac054028810808003801840bc058026811007003701800a404801e00e0050018005ff078034414c07001d80b40576107803a01b00d5064831816c0af05302100ec075038012007c03801a809003000c0040017fc1fa0f007403801920c1054026410808003e01e40ec07503081600a004802000d406002800c00169c0e806c035419c0c904381780ba05002781340900450077f83f41e00c105602a0140084040014009e04d022010006a0300140050010005bc83fc1fa0f807403801a80d0064830415009904202000f807903a01c40d206102c014009004001c00d4050005ff07e83e01c00d606a03401920c105802a013208804202000f207403881a40c205802801000700350140017f419a0c105802a006a0280128016ac0d6068033419208804381e40ec07103481780ba05802b815408b5406a01d00c205802a8134028005ff07e83a01ae0d50688324182099049022810e07c027813409004000c74032413208402a0130090004ff07e83e01e20e006002a013208403f01f40f206102c014009004101aea030015808404001b00a804101c00d4041fe0fd07883401800b004202000f2069026010406a0290104a01a80a804201e40d005402080d7f41e20ed07403901a00c60600220090040002ff83f41f00f107003541820a804c82100fa07903081600a004802000e006a03000c7f83f41f00f107203801aa0cc064830415009904201f40f206102c014009004001c00d40313408003f41d20d406683041680b0054026410807d03c81000700350147c03501980a804202000f206803081600700350147f83f41e20ed06a03301820a8050024811408403c81840b005002000d40512806602a010e06802600e006bfe0fd07c03c41aa0cd060026410e08403f01f00f206803081600a004802080d6b00b403a016008803c01c0030013fc1fa0f807883b41cc0e006b035419c0cc064830015008704201f00f206803081600a004802080d4060004ff07e83ec1e20d806a83241100870247f83f41f00f1070035419a0c104c821c10807c03c81a00c2058028012008203500c4a41fe0fd07c03b019a0c104c821c0f807903401840b005002080d7f41f00f106e035c1a80cd064830413208804382100f807402a813008203500c7f83f41f00f107003541980c104c821c10807c03c81a00c2058028012008203500c7883501920c1054826411008704200d4050018002ff83f41f00f107003501980c906082a013208703f01e40d006102c0140082035002de02c00ff07c035c19209904382000f2068030817c0b005001c0083e01c00d406602100f206803081600a004101a8012f00ff07e83e01e20ec06a03401800b005682a00fc07903401840b005702801000700350100017e015008003c81d00d005801c00d4060029002ff83f41f00f106b835019a0c906002c015a0a8051026410e08403f01e40d006102c015409003801a80a400bfe0fd07c03c41c00d406683001580a804c82100f206803081600a004802000e006bf00d406482d81680ac054028013809904382100f206802c00f0070035014006000bb40ba051027813808a04302100840220050018009fe0fd07883341920c105e028010e07c0207f83f41f00f1070035019a0c906082b0150099044021c10807c03c81a00c2058028010007003500c00135816c0ae02b00a404ffe0fd078835419a0c105e828813208703e01c2520d506803241700a004c821c10804801a809003000c0040016520d5064831410802400a0030010005a604b02000fd07d03c41da0e606c03541980c905802b01440a0045022010e08403e01840a004d02400d405a029002ec03401920c60440134090045002ff83f41e20d4066032418008403c81840b005002000d405b0007f83f41f00ec07003301920c105b02c015a0a804c821c0f807903881a00c205802000e006a005,0x32d13205316e30ca30402f8f2f392e462dbc2d0b2ccf2c6c2c092abc2a59293227f22733263424cc23722302222921b820d320701f8b1f011e431dd21d3b1c2f1b091a23197f188d1829172a16ba156014e313d712fe11ff10f3104f0f430e6a0dc60c920bfb0aa10995088907e5075b060e05c5052e046203e4026f01ff01410000) else (0xbc04001fa0fa07c037017808003c81d80b003801af403901c20d006603241820b0056026410e084030812006a018f007483240f2070034f0303901a80cc0648003f41f40dc05e01e40ea035b805381e00ce04001c40d605e028013c06000ee806082dc15208804380a00310c084011ff83f41f00f0070030015009904302100fc07903401840b0056028010406b6107c03c01800a804001e40e206802c014008404101a80a40400120057f83f41f00f0070030015009904302100fc07903401840b0057028010406b0c084021ca00d003801800a404c024002ff83f41f00e0054026410e08403f01e40c205802800d40316007f835c1920b704c821c10006102c01580a0020f807803601aa0cf06482a012c08804381a00912805b02a00f207203501a00cc06401b00d4060006ddc57d09483801800a204001e40c20580280108082035018008a8810c08402d010407a03500f6c02e0132093044006360144099047822010c08400c45810805600f006002e01200367832416e0a904c822010fd00b705802a413208804380a3a01aa0c9047822010e048a703380e406e03301900bc050027813408c03a00e00169c0ce03881ac0bc050027813401de00d404201e40e006102c013406a0240040017f41d00cd06482f01680b005682a0140088043812006a02c014ff83f41f00f007003581a80c1054826410e07903a81c40d006102c01400820358003fc1fa0f807a83b81d20de06a03241680a905101f80e9fe0fd07c03c01c00d40648304152099044021c10807903801a00c2058028010406a018f807803801ac0cc06082e016c08703c81c00d006102c014008203500c005a000ff07e83e01e00d505e028013c099046021c0f807903881a00c2058028010406b0007f83f41ec0e406f02f814e0a203f7f83f41f00f0070030413208704201e40d206102c014009004101a80638015c07903881840b0055028013c09a04101f00bc04d2e06702d815c07101f00d805e026f807003581a80c906082d81680b004c825411c08704202000f207403081600ae05002080d400bbb8afa0a2030817c0b405702100e804401cb004d01fe0fd07403801a00cd06483041500a2047022010e08003e01e40c205802b81540a004801c00d4050020002fe83341820a801a80a004a005ff07c03c01c00d5064830415009904382100f207003481840b0057028012008203500c6ee2be85301980a2030814c0a004d022010807402200f0070019d40ba05602ac14408a01d80b6ac0e806b034019208804381d80bc05d02c015c0aa04802280169c0ce03881b40d205e02e814009e04d0077f83601ae0d5063031412c09502b7f83f41f00f006082a413208704202000fa07903881600a004802000d4052018ff07e83e01e00e006082a413208704201f00f206102c014009004001a8063fc1fa0f807803541820a904c821c10807c03c81c40c2058028012008003500c7f83f41f00f0070030415209904382100f2070034016009004001a8063c01a808403c81c00c205802a813406a0240040017fc1fa0f8078035019a0c1054026411008704202000f207403401600a004001c00d405802900c0023fc1b60d806b8354192099043815ba01aa0cf064822010e048ff07e83d01aa0d106082f0132092045021c0f8040ff07e83d01d80d506082f413c09204501f3fc1fa0f007403581820a8050022010807c03c81d80e807003301900c205802a814009804802000e006e035016cd01fa0c105e81d00700350120052c00ff07e83d01d80e0060826410e08003e01840b00500105e41fe0fd07803541820b6054026410e08404001f00f2071034014008003801b80d40580290045e41fe0f006082d81580a8043821010007903881a00a003801b80d40580290047f83f41820b704c822010e08402000d4030005,0x2b502aab29e02997295828f4285c27f927d726e525ff250d24eb248723c92324228d21e8211a20b7206e200b1fa71f511eee1e981de61d751cde1c131b141a55193c184a173d16bf15da152914b8138512f81183112010070f390ed60e0a0d7f0d0f0c100b1e0a1f093a0896075606e6069005ec056203fb038a02cb019700970000)))) else (if page < 37 then (if page < 36 then (0x3380dc05e028013c08c03001780800180088003f41c20d4064826410e084030012006a018e906a033018a084e406a033018a0848003f41f40f107003540c004101e80d7a41b00a905382801320880438062520ec07203801680b0054021010207903001540a004101c00d401dfe0fd07883801a80a804c82100f206903001600a004802080e006b4409483f41e80e004c82100e206d03201800a80480168090011fe0fd07c030413208403f01e40b005001a8063fc1fa0f8078838018209904201e40c0058024010407003500c7403541a00c905c02801320870240062000fd07883801a00b004201e40d206002a810406a029ff07e83e01e00e0060826410807903001600a004802080e006a018ff07e83e01c00c906082a413208804202000f207103481800b004101c00d4031fe0fd07c030413208403f01e40b005002000e006a0189483fc1fa0f107003241820bc050021c10807c0300154080035012002000b29042015409a035012002000b7807c01f40f2071034016006a029ff07e83801600990300100062029ff07e83c41cc0dc06a83401980c105602a013208a04382100f8070034010007002d0148090018008a603fc1fa0fa07883981ba0d506603241820ac04c821c10807002801340900400064001fa0e1064830415009904b82481080790348122f017009703fc1fa0f807803801aa0d006082b413208703e01e40c0058028010007003701a80a6e012c07f83f41e00e006a83441920c104c821c0f8068030014008003501480179c1b00d006482a4110087024780330100071035814009e04d02200c00193405a01e40aa04101c00d405a005ff07e83e015008403f01e40c205802800e006a018ad012805882a010c08403400e006a030014ca42000fd07c03c01b80c004001f00f207103401600a004101a80c0041980c50600114080006f00660314108070022f883b41aa0d006603241580a004c821c1080710240063f41f00e106e83241800b4054026411008704200e006a018f807a83c81d20d806a028013208803c80d40310007f83f41f60e806e03601a00c905e022010e07c0244001fa0fa07c03c01b80c004001f00f207103401600a004101c00d4060020fd07083741b00d00648310132088043821009003500c7e83841ba0c904c825811008401a8062000fd07d03c41a80bc03e01e40ea0350165041f00d405402101000790340160082035ff07e83e81f00f107303841b00d006002a014008704201f80f207003401840b005002000e006a0299484001fe0fd07883681a00c005e827810e070028013c08003501800a4041fe0fd07883401800a803f01c0080031014fe83841ba0c004201e40c205802000d4048008002fe83e01c20dd054021010007903401840b003801a80a3c41da0e407083401980c906082c015809904382100e206102400d40310007f83f41d80e606e031417808703e7e83841ba0b404a821006ba80b404e0254108035ff07e83e01c20c906082a013208704201e40e006803081600a004802000e006a02900c4001fa0e106c034018a0a30504001fa0fa07603700f207501af402c015209904b82541100870147403841820a904c821c10806102400d4050018ff07e83e01e00e80708304150099043821010007903881780b00500240100070035014006000b08050027811006002f012008002800c0040017f41e20e807082c01580a004a823811408804201c3501800b405602a012a08704202000f206101c00d4009fe0fd07c03c41d00d406002b015008804202000f207003081600ae0500240100070035002eee2be82880ba05302100e804401e00e4001fe0fd07a03981c80dc05e02880f9fe0fd07c038418209904382100f207003481840b005002400e006a018,0x2a962a0c2974293828fc287e280e2735265d259124fa242f23b223002228212920781f851f211eb01e401d001bf31b4e1a1a191a18b7182d17bc1718168b15a5155c1513146213a4130d125b116810b7103a0faf0f240de40cf10c670bc30b120a2d09af0959091007f70793072f06bf062804f5045e03ba030901e3016300e50000) else (0x2fc0fe04001fc0f206e02f010406ff00ce05402000f207403701a00bc058028013c070030014801fe018007f03c81c40d006102c0104070037d7064830416e09904a6c032418c0c403c81c40d30007e83681820af05682801380920450103e018007f03c81d00b004101c00dc060020b003d81c00d806b835019209604001fc0f206102c01580a805000cc001fe0fd07903c41cc0e406802c0144070b003c01c00ce04001fc0e006102c0083c01c007f03c81c40c205802780c0052020b803fc1e008003f81c40d005f02800c2e20e004001840bc05c02c0143fc1fa0f106802a0082031a0030015c0ac04001fc08203801a8083f41f00c906082640fc07902c012408203597033816c0ae05601dc0dc03001600a402f5406a01e40c2055026812406a019fd07882f015a0a404600b30015008002c010407003501680a404001900a002000ffe0fd06082dc15a0999a02d00f205501e00d40480198003f41c20db06c035c1a00a0c906082e01520a404401e40e2069fd07782c015e0ad052023c11802cde810406bf00e006b033816c0ac04001e40e806102c015c07002c0105801c00ce06602000f206102c015c0aa050020e703300c205d02a813ac00e004001840b605802b81540a1fe0fd070835c1920990306d03381960ab045012bfc1fa0f8078032415009903f01e40b005001c00d4052018bc83fc1800b705401f80f2068030817c0b404101c00d806a030014801fe01c00d406703300f206803081600a004e02080d6c00f807003581a80ce06601e40d006102c0140082035b003801ac0d406702000c205802a00833c1920af0568280118088ff07e83e018209903f01e40b005001c00d40314009a04a01680a804001d00d004101c00dc06a02d014dc01e00e006702000e2068030014005f3707c02000f207602c0154070035f807003581a80ce06602d815008003c81840b003801a80a2000ff07e83c41dc0c905f02dc1600a203f01c3a41680ac0540294144035014ff83f41f60f106482c01440708003fc1c20dc068032414009f04ccb019c0cc05601b009c03c01a80a6000ff07d03e01b60cf05f02dc10007e03c81c40d005802800e00616107e830417a07401c00d40480149402b81580a803400e006a030014801ef00f807803581a80b604001e40d005802080d7fc1fa0fa07c03b81cc0d606082f81700b6058028013809204501f80f206803081600a004101c5e01f00d606a02d81000790340160070035014f702b80fc06f035013806e029013808800c004ff077030415e08e01b80a404ffe0d706082a013e09903881bc0512806b030416c0b105401a00ac03501800a7fc19e0be050027c12d7904e01840aa0350168077fc1fa0c105d82c01400408003fc1fa0f807803981c80d505e02880f807903881a00c2058028010406bfe0fd07c02100fc07902c014006a018bc83500e805802a8148088014,0x20da20691f9e1f141ecb1e751dea1d601c871bfc1b7e1af41a761a1219bc193e18b4182917b8176216b11668160415a0153014c0149d13df134712fe128d123711ee1130104a0fa60ef40e760e200d890cd70c590be80b2a0a920a2f09cc095b08ea081107a00722068a055704bf042803c5035502ca0281022a01d400e100640000)) else (if page < 38 then (0xf006002000fe07103401400820380178083e01c00d9064826410c08404001fc0f206102c01400700350107c038010007f03c81840b005702a81400700350107f03e01c00d606702d810007e03c81a00c20580208082820ff07c03801ae0c904c821c10007903401840b005001c0080033ae0d006482a413208703c81c40d3780b003fc1f00e006b832413208704001e40d006102c014007002000ceb832414c096047022010fd00d7068032413208703c81c40d3fa0f8064826410a07902c014006bf00f003f81e40ec07403881a00b0050017dc01e00b605702000fe071034014006de00e004001c40d006102e01600ae05002780bfe01ac08003c81d80e806802f01600ae04600b7e83c01c20d806b03401820a8050024811407e03c81800ac05002000e006a0290044a41e0071034014009e04d01800bc05be20d8068032418808803c81a4053f00d405401e40d005c02c015c0aa03801a80b405202000c8022df16f4b260da06b028813c09c02b0108045a807903a01700aa050027813408803501800bc05a02000c8022000ff07e83c41ac0d006002000f206902b014009e04d02080e006a0290100023681760ac051027813809204500b000c004d406482a414008c044015009c02efd07c03841bc0d806803001400800306a03380f205e02e01600ae055028013c09a04101c00d4060019003fc02000f207402c015c0700370100064028008fd070830416e09902000b8059fa0f106082e01580a003a01b009a04001c00d405a02900a7e83e01c00c104c81f80f206002c014007003500c5841fa0f807883a01ac0d006082e014008003c81600ac05501a80a6580fd078830416e0ac05002640d804d01a80b4053c00d606a033015c0ac05401e40d806102c01580a004101a80a4011f00f7070037c18209904001e40d006102c01400820380100067f41f00f0064830413207e03c81c00c205802800e006a02900c4d41f00e004001fc0f207403081600a004101e00e00610007f83c41d80d005781c2800c004001fc08203b01c00d4061fe0fd078834015e07903480a712169c1580a204f00b004401ec205bd0560288058022fd07c03c01c00c904c81f80f206002c01400700350148062f011807c02000f206802c00f4070035010006402c008f005602000e206b02800d406002f0168032f81700b705302580f207702b80dbe01c00d605b02000fe07903a01840b005001c00d8041f00e004001fc0f207403081600ae05001c0083e01c00d606702d815808003c81d00c205801c00b0041c80d4064023810804e022009002800c0048003681820bc05b82c014009c04c8248115e20ef06701fc0df5f41fc0f807303801b00d706302d81500a204c81fc0f206803081700b005001c00d405179cafa0a805102740b403a01400780390007e83c81e20e6072034019e0b005101c38019c0cc05b02b010007f03601840b004101c00d405a029bf03f81de08003f81d80c204f01b80bfe015007903b01d00d005801c00d405a0290047c02a010007903a016009203801a80b4053fa0f106002640c00540204001fa0f107603901a00bc05802880f807003081769c0ce05b02b80fe061028011806dfa0f1074038415a070b003f41e20ed06702b00fe07903081600aa0500160083f81de0e003f81e40c2058027810406ffc0e003f81e40dc06102c013c082037,0x2620259624cb24272376229d222d214720f1208120111f871f091e721ddb1ccf1c511be11b161a8919be18be183417c41747166f15d8157514b71413133a129511bd10f210270f750f1e0ead0e4a0de40d980cda0c280b9e0b2e0a7d09e6093508ac082107e506c9064905be0500048203eb0361030b026601f501ac00fa007d0000) else (if page < 39 then (0x1f00f006482dc150096044021c0fe07903b01c40d005802800e0060028fe078034019c0be056829814008e044021010007f03b01c00ae05002301100820370120050011fa0f8064830015209903c81600a00359683401600a004602200a00300100030011fa0f1070832415209904382100f207003480a75010807902e01600aa04d01a80a4048014002ff033810007f03b01780a004f023010405f6481fe0f8070837c11408604202000f206802c010406e03500cfb03501980c805a029810807402200f007002400af807801fc0f207103401600a003701a80bff81920a904c821c0fc04e01b7702f815e0a9053023805db00d006482a414e0a004c821c090018fd070834016c09903f01800a8036e106f82d80fc04e01b70837c0fc056011fe83841a009904382100fc06001a806402bfa0f107403841bc0c9058026410e0840380127e01e00e606f83241800a904c821c0fe07903801a00ae03801b0066fc0fe06702b810007f03b01c40bc05702080de9c0ce05b02b80fe05e028011806dfa0f107403841920b0053826410e0840380063f41e20e8070832418e0b004c821c10807000c6b01e40c205802b813c08c03701a806400b7e07f033815c08003f81e40e206102b80f805dac07903081600ae04f02300e006e01900a0023580f206102c015c09e04601c00dc04001900a0023a01b00c505b82a414c0a004c825811008701a80a000bac07902f01600ae04601c00dc04001900a0023f41c20c9063831413208604201f80c10807902b811007003701a80900400190060016100f205702200e006e024010006402800c0040017f41c80e106e835018a084f807802000fe07903881a00b005502780d4060029fe07783a01c00c9060026410c08403f81e40b005002401040700370187b03781ae0c904c821c0adf008003c81600ae05501c00dc06a02000c8050011fe0fd07c03c41c00d4060026410807e03e01e40d006102c014009004101aff83f41f40f807883b01c00c906002640fc07903401840b0050024010406a030fe07c03981bc0d7064831816c09904b01d80adfc0f807303781920c605b026412c07e03c815bc41920c6054829414409904702100f207103480d4033c80d4068031415a0a90500238110084f806002000fe07903401840b004101c00dc0614107c03c01c008003f81e40e206803081600a00380180083f81c00d806a83381920a604b022010e07e03c81dc0c2056e806302dc152099044021c051fe0f807002000fe07903401840b005001f80e0041f008003c81a00ae03801b80800320140046541320198c01dc0be05802b80e004001900a0022e00ff07803781a00cf0630238100071034017c0a0030b003fc1f00f006b833c19209904382000f207103401840be05802800e0060020ff06b83241700a904c821c10807903881a40ac028d4066031414a084e805c02bc1520a2049022810e028ff06b833c1920af02767832414c09f04c822010e006fe07803381920c705802bc14c08704001fc0ec07102f014009e037017003bf81e00e006702000fe07103081600ae050027813406e030017803bf81f00b604201fc0f206e03081600ae04401f00e006e0350120058018008002de41e00ce03f81c40d206102f01740a004f02680c005e00eb883fc1f00e006b832413208704001e40d006102c0140070020fe07c03dc1cc0de06c035c18c0b604b01fc0f2056,0x269d25b824852408237d22e6224f21c520f720541fca1f671f111e941e241ddb1d9f1d151c7e1ba61b0e1a9d1a06196f18e5184d17b61712166115ca154d14b6141213bc1318123311dd113910470f480eb10e1a0d690cec0c550b960ad80a7509d10947092408a607f406f40650061405a4055b04f80406032e022f017000a40000) else (0xa003f41f00f107403581a00c9060026410e08003f81e40e006903301900c20580280120082035014fe83e01920c004c821c10007903801a40c0058028010406bfa0f8064830013208704001e40e0058028010406a018a003f41f00e9070032418009904382000fe07903401600a004101a8062800f807883801ac0c906002a013208704001fc0f206803081600a004101a80a7e01c00c005402000fe07903401840b005002080d4052005fd07c03801920c004c821c10007903401800b005002080d4031fc0fd07c03801920c0056826410e08003f01e40d206102c0140082035fd07c03bc1d00c9060026410e08003f81e40e006603201840b0050024010406a005ee068033c19208e04381fc0c205f02b013be01e20ef070035819e0c906002dc12c08804382000fe07903301900c205802a814008203801a80c0009c00d6060023c10e08003f81e40c205802b0140082038b003801ac0ce04001fc0f206102c0140041e20d0066831c15a0a0044021f3812a08403701780a004f023011006a0240070030010005fd07c03841920c004c821c10007903801600a0035fd07883841b00d0060026410807903001600800350148053f41f00c005402100fc07903081600a004001c00d40310007f03f41f00f407983b01b808003f81e40ec06e03401840bc05802800e0041920c50600114080006a003f41f00e106e832418009904382000fe07903401600a004101a8066a811806a026410e07903a01700b005501f80e8070035013808804001c00c80500140080030012580b6055029810806c02200f005c02400a0030013e01a80ac05402881380920450210100079034016006a03001600a403c01cef07503981be0ce05701fe000fd07c03b01b80c005402000f206802c010406a0290100017f41f00e1064830013208704001e40d006002c014008203500c7e83e01920c004c821c0f205802800d4051fc0f807303801b00d706302d812c08003f81e40d006102c01580a003801b8082820f8070035c19209904382000fe07903401840b005001c0083f41f00a804201f80f205802800d4050018fd07c03c01920c004c821c0f205802800d6f016007f83e01920c004c821c10007903401840be05802b01400800380107e83e01e00c0054026410807e03c81c40b0057028010406a02900c8016f20ff078038019e0c904382000e206803081600ae0500180083e01e00ce03c81c40d005e02c015c0a004f02080e005e01900a0022000fd07c03841bc0d806802a014008404001e40d005801c00d40514e08701b00a404fc00c9044021c0c005601b00bb801920b7044021c0c005601770035c1920b7044021c0c002eee070833c192099043815809c0360177c03c01c00c003f81e40ee07103401840b005002080e0061f00f0070034019e0c6054029c10e08403f81e40ec07102c014007003601a80c0053f00e0054028810807f03c81c40b0057028010406a030014fc03a01c00cf06482a013208704001fc0f205802801200700350140083e01c00d606a02a010007f03c81840b005001c00d4050020e806482a011008702a0138090028a204a41fc0fd07a03c01aa0c905602a013208404001f80e206803201500a004801c00d40520240040017f81c20d5064826410e07e03c81dc09003700c67832414c099043815806c018f8078038419e0c9054026410e08403f81e40ec07102c014007003601a80c00534e08701b00b804f3604c825c10e07601f00e006e032,0x276c262b256d24bc23d622d62218214d20681f5c1ed21d851cd41c491be61b281a8419c61915181517cc16e615b2150e141c13c612fa122f11a510a60fda0f500ec60dd30cee0c220b4a0a710a3509d2096f090c088f07d106c506070522046403f402a6020f01ac00ad00710000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2550 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (7228+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 7228 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 7228 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 7228 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 7228 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 7228 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 7228 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 7228 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 7228 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 7228 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 7228 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 7228 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 7228 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 7228 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 7228 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 7228 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 7228 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 7228 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 7228 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 7228 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 7228 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 7228 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 7228 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 7228 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 7228 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 7228 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 7228 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 7228 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 7228 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 7228 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 7228 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 7228 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 7228 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 7228 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 7228 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 7228 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 7228 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 7228 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val) < 7228 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val) < 7228 ∧ rawSeed (2432+i.val) = rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 54, refAt (2496+i.val) < 7228 ∧ rawSeed (2496+i.val) = rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2550) : refAt (i) < 7228 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_20 : i < 1280
  · by_cases hp0_10 : i < 640
    · by_cases hp0_5 : i < 320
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
          · by_cases hp3_4 : i < 256
            · have h := seedPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := seedPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases hp5_7 : i < 448
        · by_cases hp5_6 : i < 384
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
        · by_cases hp7_8 : i < 512
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases hp8_9 : i < 576
            · have h := seedPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := seedPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
    · by_cases hp10_15 : i < 960
      · by_cases hp10_12 : i < 768
        · by_cases hp10_11 : i < 704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
        · by_cases hp12_13 : i < 832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · by_cases hp13_14 : i < 896
            · have h := seedPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := seedPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
      · by_cases hp15_17 : i < 1088
        · by_cases hp15_16 : i < 1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
        · by_cases hp17_18 : i < 1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · by_cases hp18_19 : i < 1216
            · have h := seedPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := seedPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
  · by_cases hp20_30 : i < 1920
    · by_cases hp20_25 : i < 1600
      · by_cases hp20_22 : i < 1408
        · by_cases hp20_21 : i < 1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases hp22_23 : i < 1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · by_cases hp23_24 : i < 1536
            · have h := seedPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := seedPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
      · by_cases hp25_27 : i < 1728
        · by_cases hp25_26 : i < 1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases hp27_28 : i < 1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · by_cases hp28_29 : i < 1856
            · have h := seedPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := seedPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
    · by_cases hp30_35 : i < 2240
      · by_cases hp30_32 : i < 2048
        · by_cases hp30_31 : i < 1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases hp32_33 : i < 2112
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases hp33_34 : i < 2176
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
      · by_cases hp35_37 : i < 2368
        · by_cases hp35_36 : i < 2304
          · have h := seedPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · have h := seedPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
        · by_cases hp37_38 : i < 2432
          · have h := seedPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases hp38_39 : i < 2496
            · have h := seedPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := seedPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<7228, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2550) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7228, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2550
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40706518082c148207c9021380fbc07c60fa700508163401d60f8d05ed82f1c028a014700a481734003e0c15062b837dc054a0f9b00458157c02a20441047c84a1c148e0d5103a9810c4097e0f37018a40d2625da090f0141813641f4e032909af8208c0f920289041b80f8411de042701f580fbc1a96042900508221411060887044a8008c1b22005100a38007c054a04b305208101c18a20caf065181b9406de043108fc80e54111a0893037d81fcc043e030903c58406c0ef10309800f83e9c1956014d010c8050c26ca0349018a8132c06120e3e83f9c08c4178e022903bb808340f9e0a9b050780a4c0fb208b503adc23d40e7d06fb801181e0426ea077481b7c243c250e038f0836847e406de0b268372c051c1fc206c98076814360f9e0b268259c008c0f22137503bf40ca6203211fc8018c0f84275a001d026c84ed4121e07b509bd813b425da0895029f806dc03720a1f096f80e4406e60031014780a0403120fd7039284f140ebe0769001181f140f9a0833090184ad40002118d039b400c6112a01b7048780f840372039101bc81444112204e50449813ac06e6051908108147c06ee04d9050f813d40442053b0111814dc0a620513096f823bc0a96053500508140c110a08830285814841b66052b07d3810a4084e051d08fe80f8c07de03eb098e81f240a46051708fc8247c123a043d0496824bc06de0e21070b83584187e04e902868146c0a2a07f5047a813e42776054709af8365c27960409062881154096604bf092680a241046052702998150c0956050702a280ca4120208ff027e813c409f604df027f84d1c0e5a09d703c581de425b20740800ec4ed4014213ad048784dec25da13cd001883f5c0eca07c5000e803940ed2120308d380004104a0d910028808c4032e001f011380634029e13aa8072c4ed425da0fd703e28008c0eca00a103da84dec01ca09c903b180dd40546012d04b680124105a073701cdc0b3c14c9012d83b2827240ec603dd01188065c044e018d010a806041ad900e589da84bb41fae07c5001180284275a090f044384dec112a07f303f381f840fda082506c8842740462012d01058089c0ec20215010880f7c0ec603750151839241de603d9059380f0c077603c7066e80e54085a04310076803fc1c9e0e1b03ae829ec0736039905ec81d7a003b13b50976800c41fae07c509e681d94014213ad048784dec112a01b700dc840840ec6001d03b48480c256a11a7081d820940e6e072508c381f3422220e4d03af40076006213ad048784ed4037201b7081081d8c035a01b1097683f5c0f8a002309e681d940df606e503ad802840f6a137b044a8084402ee00e5055684a9404f201a500cb808140416076101ef826cc2222104b096f8224406f2075f03ae8470414ee0bed054681f3c19b2073706028049c164a099f095a81f8c0002095500268021c003900e5801884eb4121e13b500dc806dc2042076309e681d9402ee0211097683f5c0f8a0023005084dec112a07f303f381f84104a06c903b08082c0456024700c8840a401c906c980dc806dc1fae07c500118243c0f6a089501ef826cc2222104b096f8224406f2075f08e080ae4151a13ce8072c20741042082503f681f84121e01b900db840840ec601770108806b4036206fb037281b240eb607b5044a809f40462024101228013401ca0749015080b4c13ca075f0546825540252026f04298210410f6096705248007410fe01548546c078403be0cd3040bc23d40e6d00e5840e820840fc2076300bb80844035a01b1037d81b940d92075b001681cdc11ea0cd3022b8116c0ebe09550094809bc010e00c70429821ec26de01548018c4f34276a00a109d681ed426f612ed044a820dc27ce082303e4800c41cca00bf06db80634143a084f060f8367401ca00e7011d83c741bd2096d05d08011418ae0225011383db400d212f7000f80a94102e014f004581db415190d9d805081f2410460e67041b82a7c0f6a088706528037c103200b100568029c00320f6d026780224088208f909128129a011306f5085a40066103207c9005081ed40f5607ad06c88000412ce005101188007c044e02a500448053c00310c1f805083994106e07b5044a84ca413920d3704eb8367401ce13b1062b81d4c27aa02a1060f4367601420e65069b820dc2652018d044a8329427c60a9d012f80a8c134602270978808c427060c56805fc02840f9208230733820dc110e0f7f080181cbc213a0001007380144046208f901058007c01be00e1011381e3401120755005781e6c099e122508fb402be10460b8d054e84e72006313b509f381f24104613cd005084eb4121e07b509bd84bb4112a01b100d6806dc0372102109f484f5c015e00e5007380684047600bf07b68133c256a10cd081d83fd41d5607410396800841a760d9d0018837cc0f0612d7073e843241f3a0c3f0456840c21d57082300c681f2401420cb507558398404160003098d808aa1d57089508888412c0e520775001081f4c207900bf89f484f3427ce0823005780684031a023b007284f5c275a090f09da806dc0372102103e4820dc0142137b097680004003e00bf01158053c0f2e10cd0755402fe27d213cd09f38208c015e01a100c684f5c276a01b900db820dc014213ad048784dec25da089501038082c017e0eab882484102017f0d8f04d981e42015f13d709f484ed4037213e70411820dc279a00a109d68243c0f6a088504418221c194a0a93006f802b4014e13db095a840ec015e06f5039381b0c0dbe07210616802fc160210b503d0837c4101e08c5045f83aac2565104783d284ac2015f13cd09f484f5c276a00a109f38208c152613db041b8037c015e01b900db84eb426f612ed08238410227b713dd039944f5e27d213ad048784ed4036e01b90810806b4036213e70411820dc279a00a104438225427d601a100c682ab41a6e13d300c084f5413ae0e1301d980e44041613db0157849cc27ae075289f5c4fa4275a090f09da806dc0372102100d6806c427d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x90f0443813b40a7e052106d984b741c7a04f3028d80524088208f909438291c15360d51095c810b408620449022a812e4097e0e41079b813e423f20a91070b814cc0a7a0507027e813ec12e6039502748145405ba0893044880de409de04eb027281444268e04ff026f405260f6a088504418221c25a9014581f08352c110a08830487823bc0852) (ReplayFast.packedGroup 1 0x2dd858082b14170e0af1096d405460a26088504418101c1946054307308082c0a6e051902048149c0a3e0f9d061481f240a8a05170291814740a5e054b029a802840a06))))
def a0 : List (Nat × Nat) := [(12,0x3e015009904382000f206802f81680b003f01d00d40600290100070032005), (14,0x7e83e01920c004c821c10007903801600a0035), (24,0xfd07c03841920c004c821c0f207003481600a0035), (68,0x56016807402c00f007000c004), (87,0x1780a003e01c00c906002dc11008704001fc0f20680300104070019), (95,0x7e83e01e20e00648300150088043821010007903801a00c005802080d4052019), (114,0x3f41f00e0064830013208704001fc0f206802c0140080035), (150,0x9483e01c00c9060026410e08003f81e40d00580280100070020), (162,0x2000ff07e83e01e20e106482a013208703e01e40e006803001600aa050026812406a0300148080032014), (164,0x6d02ec15809e04e021c058004), (168,0x7f83c01c00de06502000ff07e83e01e20e106f83681b00d606a03381980c905d82a013808804382100f807903801a00b805802b812006a0290100064028004), (366,0x30815a41b40d6051027813809202b0108044012), (388,0xaa04602000ff07e83e81e20e407083401760a6051026412c07e03c81dc0e806002e01600ae0380100064028008), (404,0x4001fa0f8070835019209904382100fc079030016006a018), (420,0x3f41f00f1070832415009904382040f207003401800b005002080d4052005), (461,0x32418c0af04b021c04e006), (601,0x7f035019808403f01e40b805801a80a4028005), (646,0x94821009a0440120050010005), (868,0x94821009a0490120050010005), (882,0x2520fd07083741a808403c81600920350120050010005), (893,0x6a033819808403c81700b004e01a80a4028005), (941,0xf106a02c40a802e), (1035,0xf106002c408002e), (1350,0x3f41e20d006001fc0f206f034813c080029), (1551,0x7c03c41c00c906002a013208704001fc0f206803081600a004101a80a4040008), (2083,0xc485bd0560288058022)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a109e94029e0032001d001880a2c276a01b5005084eb426f612ed044a823bc07c204d502f1819440d620ee108dd8153c015a00a70174c471c1ed900ad841382214235a0e6108c480a741526020b02208237c113204a302538496c128e0f648053c0074006213ad035980f8409aa090f047784bb4276a00a1044a8194426f605e308dd810ac030a0ee1035881a0c003208270145806d41072088504418221c052e00ad07ce8029c0fca0451073d81abc1386091500a881364085a04310239811b4152202e901498312424c607210074814f60042052b80558309205d3028b0413806140d6606af00a8824540d6204d504428220c110e0635029b835440a56089f062480ba40601053786a38128c1282052f84a38386a0a5700b106a8840340802023b05bf81d020a4f074f039e80b2c051104d9814b81acc07c204d50487823bc085601850358819440d0608850441822542042111104d98453c071e041901bb8224c079608cd003383ec409450451848781104237900a7800c84bb4112a13ad09da80284003a083900da800c407c2065109bd8178c237604d50487823bc085600ad07ce806140d620827014581ed41cce0e6506e78029c02be016b0073839ac194a12b702208030c011100ad835881a0c09aa0883021f81a6c1d220b6f01b2829ec122a03730349824fc1c4500a789d680074006213b509bd806d410720c570300802841742028b04138399c112a08ef02f18194407c20ee1014b81acc24f604d5048784bb42376042b00c281ac4003207b504428220c1f3a00a70216810c408e6046d0237839ec0d5e09c3005680544051201d102288271c08e306e1036281ce4173d0451843b8335c04fa026e8144c268c04d302ff039e40546153a00c100e9809d404d100ad84878221411060887045180dcc0d420405071380ed2014f0297035980f8409aa090f0477810ac030a05e3034180a2c110a0883044a84084222209b308a780e3c06ee037901e58019c1e16102703948084426e60fb88033c1ac409aa0441047c8128c095a047b045a80ba41386093b09dd818fc0609001980188209c003a028b09da806d4107200a109d6822141106088709bd84bb40f5607ad03d781ec40f8a0d9105818399401ce0ca5006f820f4015a006709f0836dc031a115d042781ea400320d8d08b282b8200cf01b50145802841072109d04138364401ce00df00338082c121e08950477813540d0605e308dd84ee4088604410238810fc08de10270865400c6276a13ad048784bb400620fd703b284a3407c201508018c4ed4003a01b5041c80284275a090f03da8221c26f612ed0146800c41efe08ef01f0813541f4e13b70213846b41cc207c904118000c07de020b05298037c01c20a2f01178090c1e3600ad0053820a427810031800e80a34276a01b5041c80284275a137b044a842741b22020b0073800c4051213df03c681e6c0b96082301ef842c4099e11f7006f40a26276a001d041c84dec036a0d9100188039c051a00a1084e8082c041a020709d68243c110a0883047780f8409aa0fa709db810a4084e079104118314415260a9b0395400c6003a028d09da806d40142023101138039c112a0213001884f7c028b00af03aa400c6003a028d09da806d4275a090f047780f8409aa13b709e18109a003b13b5005084eb4121e088709bd84bb4003a04d9001880a24051e0281014383f5c0ed2002303e28480c234e08250000805141b22023102288149c0ec2020b080f81d74087e1099047c8426c213e07628293c3f5c0002082504878225407be03f303e782c9c141e036d03ed80e5420ca0373044980de40ec6075f09a881f640e9207370291c23d419d5045187eb83644028e000103e28008c121e088702c681b240eba043f01f981d84041600ef076f8361413b607cd02cb828740e4a04a7075e840ea07e7075d021f8243c06ca03f107438300c14aa08ab07d640516051e0fd703e28008c05020769026c8243c112a01b700dc80884143e12b5081081c940e6e076303e6805140ec21083021f830fc08a2075f00ba81f64166a0b3b059e84494031d014580dc806dc1fae07c504878225407be1111082584b7c0ebe014503ae40a26006213ad000e81364276a00a104878221c26f612ed03b283dfc106e028901418008c0f8a079b09018208c000202dd080183ebc00f612b903a180d2408620ebd026f813fc0f1a11dd03bd80fcc0fba07d9059381e1401ee04510551841941f6e08ad03c981cbc074612dd02c78472207e7078d01058051c10460289026c8283c0f9a07b9039782f6c11f203f3052d847ca0a17088707bf8243c06e6045101ca83edc01ee072f0283c1f34164d04ff844383dfc121e089501ef813cc0f9a0fab027cc23e40e5d04f3844383dfc164e0a0f01b681f64072a04ef81b981e1209bf00a107bf8400c00f607c507d7800040046058d054881b240ef6036f03c6847241996072f0058812e611f209ee81b7c20dc014211f701f88465414150349895c81d0c20760c3f0397811440f9a0d4303c240b76110e0f7f03e28008c106e00a1048782254036e01b9050f84ad423e2104b083681d0c07be0e0303bd84b7c0f0a0145807a84632006313ad000e81364276a00a104878221c26f612ed044a823bc07c2003100a280a3c05020189014383f5c0ed2002303e284694240611a705438488c008a042b02e48100c0ebe11a9016e83af4236d02dd800e80514051e028103b484eb4121e018909da8136425da0fd703e28008c234a08ef01f082a1c26f611a70911800c40142004502158100c0ebe11a9090181724050e089508d58129c12360377021684312028b03e109da84eb4121e12ed00a283f5c251a0151800384f2a028b03e109d68007409b2090f04778109c07d603ef01f18352c08520fa70295800c4276a07b504428220c110e137b028584bb4112a124d041b80a2405060547019484c741046135f01a483db41cc20f9d05208101c18a20caf00a28054426c2076d06fe81bac0d9e0ad5061681e9405b9) (ReplayFast.packedGroup 3 0x29e036a00310145802841072137b097683f5c213a020b03b080f7c1b220231011384eb4121e0895047781a0c0bc60651035683b84279203df0109808440e920763015080dd421f50019801884ed4003a01b5041c84eb4121e137b097682254003200a7005683db4240605ef02e584cd407be10b7085884ccc087a046f081984084222203770859402b6014e0031041380074051613b500da84eb4121e137b09768307c1f8a04730810802b4235a13e28239c4ed426f613ad000e800c4051600a700da8209c183e07c9005082724121e046d09f2806842762018d069b84f4c27aa13d88056c209c121e089508108444427c6))
def a1 : List (Nat × Nat) := [(12,0x3f41f00c9060026410e07902c0140082035), (14,0x3f41f00c9060026410e07903801600a0035), (24,0x3f41f00c9060026410e07903001600a0035), (51,0xfd07a03c41d00e6070837c1b80d006702b414c0a004e024811c08a04401fc0e2061), (83,0x1fa0f8070832418009904381e40e2058028010006a029), (162,0x1780a003e01c00c9060022010e08003f81e40d006002080e006c019), (168,0x3f818008003f81e80e205e02080e005e020), (308,0x77033817c0b0053023809c02e), (324,0x77033817c0b0053021c09c02e), (366,0x8003fc1fa0f1070032415009904382100f206903001600a004101a80a4040014), (372,0xfd07c02a010807e03c81840b005001c00d4030004), (420,0x9484001fe0fd07883b01d00e006801c00c00500180080010005), (439,0x4001fa0fa07883b01c00d506682d015007903401800820350148090028008), (505,0x10007f83f41e20d5064830013208703e01c0098040), (552,0xfd07883b41aa0cc064828013208704201c4090018), (568,0xae053019806c02e013808800c004), (604,0x3f41e20cd05e02b414802c), (623,0x4001fa0fa07883901c00c9054028813208403c81a00c004902080d4052019), (631,0x1c00c9063821c0c004e), (633,0x4a41c00d806a834019208804382100c005002400c005e0240100050018008), (636,0xf107002c40c002c), (639,0x12907f83f41e20e006a832413208704201f00e0060028012006002f0120080028008), (643,0x94821008802d0120050010005), (645,0x2520ff07e83c41c00d8067832411008704201c00c00550240090028008), (657,0x3fc1e20b7057829811c02e), (659,0x77033817c0b0043813806c02e), (661,0x12c05601c409a04101a80c005a024), (663,0x1f60f507503981c80a2), (667,0x10007e83ec1d80e607203701780ad05202880f802c), (670,0x12c05601c409a04101a80c005a029)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x957006f400be01ca001d048784bb4003209cf00e68209c051e137b04c0820dc013e0f3106dc806dc036a01b9025a81f24005e06bf036d835041a4600e700d08351408e60b5b095a840ec140a09cd0053834fa005f12ed09bd80064130204b503e4806e4036a01b7007280074121e09cf00e68209c051e009f044a800bc207600c305ad84bf425bd002f84c0806e4036e090f04e78209c051e009f08b8845a41b7209cd05498039c03420d3b023982d6c256a0a050053800bc156200c504688230411a606bd046484252018b117108b483cc41c320b01046a8230c11ae08cb07b94030e130207c904878273c104e028f041b8027c22e211690220823e42076047905ad84cec08e6097f00d08065c194a0a93006f82a74018a00c300588281422b60be7022b8203c1c320a010468822e4117608c1046483dcc09aa0027065080134063a055d018d4135611f2044105f38068c1b72125b04f781f5413c20b3500af804240fae011f007a82bfa096b12ed09bd80064130201b900db80394003a09cf00e68209c051e0837004f8134408e601a105498273425fa0d41025a41346238e0b5a825ac2604121e089504e78027c051e08270074822c419a608ab096f806e4036a01b7041b8110420760b5b099d825fc08e601a105498037c05e600b1044b8496c1c320ca1018e8456208e70aad069b80c56140e030d868f8280205e702f3017880c34194100e984c08273c106e117108b483cc41d760e19046a8230c11ae08cb04db83dcc11ea08f9058082814139a00a7001082a4c156200e7007440396003a090f097680064139e01cd041380a3c26f60981041b8027c22e21169044a823bc07c204d5023983a34064a08d104608234c0d7a08c9075d83dcc0bc607c902c8817a41cce09cd0220823e4250e0f67021882a4401ca0231018a839aa01cb09cd04c081f24139e0837004f836e412da0c57057f838440f7e07bd0502803940faa124f045a40c96112a0325070c812c611f20f328239c135407c208ef04878273c104e028f04c0820dc013e117108b4836e4112a01b700dc8287c25be09cd001082a4c01ce1197019282344118208d3035e823241d760f7303e4816f4009a03ef057f849640f7a000307b18433a07df000103e682c5a064b09cf04e682a4c01ce09810010820dc22e211690798822541c3208d504618235c11960f3307b9823d416020a05005382ac401d307c1063d4029e152600e90073802ac0042083703e28410c0f9a1044800ec4bb4003209cf00e68209c051e009f09bd8260422d20f3106dc8280c036a116d000e8063400620b5b08b5845ba006301b5041380a3c106e13970993832b4194a0249051f4007625da137b000c82604140601b504e780734104e028f041b8027c112a08ef01f08403c003a0b5b091f813440b9200a70018808c423860315852983462014f090d0490824941ab2043906ad400c626f6001d097680064139e009f04c082d6c247e01cd041383cc414060db90147845a4036a116d041b800c407d203ef04f1846b40326020b05298000c194a00df0121820640286085708ad400c626f6001d097680064139e009f04c082d6c247e01cd0501806d4106e07c9062b81584051e082708078134400620e6704e68164407c2090d0477845c422d20f31044a810ac236a122301fd812d40962049700538230c0d7a0f3307b9823c416020a0504b282ac2014f03fb04e78027c22e21169044a83864116e08b9045d8230419660f73019284dc40629003184c08280c036a09cf041b8027c1b22109d08e18082c1a31001d8486823bc25da137b000c82604140601b504e780734104e028f041b8027c22e2116906dc8225425fe0a05000e800c40f920e6704e6823c41e660e1904688230411a608c9005383dcc12da0c57057f81efc0f7a00e503ea822d4246a0be306348074402fa0472800ec2604140601b504e78027c25fe0a05041b845c422d20f3106dc8007409b209cd0478807f41a9e0d1a826cc06d4106e009f04b683dec0f820a8480fec273c140612ff0502823c41aa60d130062807f41a91001d8501807ec003a08a706894073625da137b000c82604139e0837004f845c422d20db9044a827fc11de090d01f08073409aa0fa706a5810a4084e09e306ac80f8c07de03eb010582784075e04d905ad8480c14820caf02048101c0f92082300018281c140212cf096e8273411f20f33070c823441ee6101d057f4136613c6020b01f783564130209cf041b8027c22e211690798836e4050611ad052984274045e02430118813640f9208230001828bc24e600df00708007c028600c305aa81efc277e115a826cc0f8c1ab203e104778260422e211690798822541d7611b1070c8239411aa0f3307b9823d411f20b01090d82ac2075f09ff01f08243411de04d5021380fac08520fa7044a806dc036a01b9096f80e4423f21345048d82474087a0959061f823d4075e13ba80e6c4bb4003209ff01f08243411de137b04c08273c106e009f08b8845a41e620db90501806d4051a12d1026c82d6c247e04d1092181024080607c9041183ecc084e0a0705008278c07de03eb09d48082c14a6000304f0828bc259a024909d284b3c12fe01f1050282d0c039a0a58826cc3564139e0a03014682604036a090d0477820dc013e117108b4836e4112a0be5001881f24104612ff073382814139a08f107998386411a208c10469823241ee600a704b68315c15fe07bf03de803940faa08b5091a82f8c18d201d10239c3f8c24f900e584118027c154a0b310599802b6255a00de8053c280c03f6001d04ae82f8a006309810501806d407c208ef08b8845a41e620895075d8455c1c3208d504618235c11960f3307b982c04238a001d8501808c403f6022700f882574042201d5050082f54140d001989bd84bb4275a13b5005080074107201b5001880a2c00320fd703e283644213a005101188065c0416022703b080f7c014e00e503b48480c104a000104a9817b4003e05df00a7835b2014f001909da8029c0039) (ReplayFast.packedGroup 2 0xe504878225409a213e109948272425fa097f0503803a4054e08ab0458823ac11d20473006282ac40f820e6704e6811040341047384e78209c051e009f04e48281c130213e108b8845a41b7208d1045e8234c0d7a0f73057f81f041cca018d069b806041402031d81b880f6a0343098104e7820dc1c3200c5044b83a3c15620d0f001381f040187))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x132904e484bf41a6e017f00c0825fc140e0a0108ad80a9c06e200df01eb808ec08f302150113411ce039a12ed000c8273c013e028f041384dec13020837000e800bc1d1a) (ReplayFast.packedGroup 0 0x153c0f4413c500df84e7836dc051e082700c68213c013e))))
def a2 : List (Nat × Nat) := [(12,0x1fa0f8064830013208703c81600a0035), (14,0x1fa0f8078032418009903c81600a0035), (23,0x1fa0f8064830013207903481600a0035), (24,0x1f00f007003000fe07903881840be0580280104070029), (83,0xc005602a010005002080e006a02f01680a4040005), (86,0x1780a004601f00c004001e40d005802080e006a030010006402c008), (97,0x6002a010006802080f00700300148090040008), (98,0x569051024810c084), (111,0x16007c03801920c0051026410c08403f81e40d006102c014006a030), (114,0x1fa0f8070832418009903c81600a0035), (116,0xf106c03401800a80510280132088043021010005001c00d4040018), (208,0xec06002c015a0a8051024811808604202000d003801a80b0040004), (230,0x1fa0f8064830013207903001600a0035), (254,0x7f03f41e00c0056828c10c08404001fc0d005001c00d4060020), (339,0x7a03701b00d204a0218108054), (377,0x3b018a0b005682a81500a204600d4058029), (390,0x74035c192099043021009c048), (394,0x740324132086042015809c048), (398,0x6f03601ae0d2067832412c056), (402,0x3c41c20c906002a0144099049021810808002800e006a020), (471,0x1fa0f1064826410c08403c81a40c0029), (503,0x141042011006a02d0120064010005), (569,0x1fa0f8064830013207902c014006a018), (572,0x17807c03dc10007f03c81a00b0038), (600,0x3c41c20c90568264116088)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d7025a83dfc086a090f0191823ec11da047302b58181c0c2207c508f4811d41a72078d022081dec20da00f107e9411ce110e0f7f021a8243c064608fb054c8223c08e6059f0268412d6064608fb04428225406e20fd881bfc007400320323047d8221411060887047684bb4096a0b81001781e641efe037f041c81f1409b2056902b7815ec0aca0e31019c826f40686033f03aa80cc4065a0a2b03a1800b41e06072f04ad83d040f1a005900fd81e141eae11cf04d64136600320885025a800bc0f32037f041c823b4064608fb05c080074112a12af05cd81e4c04220cad061c809240e860c6900f882284067e033d03c2807541c6a090901b980ecc0c3603d7862d8107a06ff12ed044380064110a04b5001783dfc0f3208ed0191823ec1702001d026c80dfc0aba090b03bd81f3c07ae0e3104de80cc4065a072f02c2c00a421f103d7848481e140f32088504418221c112a059901c584c4405aa074305ab83d0206ff12ed044380064110a04b5001783dfc09b20001047680c8c11f60b81000e80f7c0f1a020b05d5808dc06fe0e3104de80cb422120029039740dfe112a059901bf80e34264602d505ab80f5a0abb00190442812d4005e08ed0191823ec1702001d0976822540aba0e3104e5826f4067e0347021980cac065a0743052680b5c1126059682aec4bb4110e00190442812d4005e0f7f026c800040f860799047680c8c11f60b81000e8220c112a058d02ae81d0c172e02c7045084c44067e033503c980b5c1bde043303cd81d541906131f0015839440faa089d058e803b4190d055d826c8006411da0323047d812d41702059902c684bb4110e0885001783dfc0f32001d044a816140aba043301c08165c05ae0e510196826f40f36136d061c81d54042a021107074165e0f320323047d82214110608ed05ab8222c111e02c9062383d041952075503c28237426da079b04de829fc065a0e9902c7c103c1985055d89768221c00320885001783dfc0f320323047d823b4112a02d50630845441126002b03aa80e5c26da0ce303cd8150e065a09bc826cc4bb4110e00190442812d4005e0f7f03cc80074064608fb0441823b4112a0f0105cd84b1c1c6a079303e38320c04220c3903a180b1c11421311016b810cc0716038d0015837bc056a07d50187800241ca20b1d04ec8135601da077a825ac007400320323047684bb4112a037103cc820ec096a056b030384abc173611e503c980844195a0c39012481d0c03e20c690163822840c1e078509b48242406e6033d05c9412d625da001901b881bb4110a088703b781c1415c60e33058081e6410760f7f036880074064607b5044182254096a082303e18000409aa0909048581e140ef607cf077581d0c172e131103c980dec263e0d7503aa41356110e0f7f000081f0c1046059f03cc80c8c11f6089502688135407ba03df015780df40f26078d05b884c7c16c6074303aa8092422a6122e826ac23ec0646059f0268810cc110e0f7f000081f0c1046058b04428220c11da0895026a80b5c1ca2054303c2813640e860b97045081e4c1bde131f017381d540a8f033505274150e0f6a089508a9827940eaa02a3098f81e4a09b30799041d83c141dd6024903ea81f3c16c608b503bd82ee40f1904d5844383dfc000207c303cc80c8c11f608ed044a8224c058e088f01648311c072a0743065481d5411ba136d098f8466c0f36112103c941346110a0883044382254262202d508a88272c0e860b5703aa802ec07ad04b589768006406e20799041d80074064608fb04428220c110e08ed044a82e6c258e07930108830e4044e0743012480b1c1142131100f88257405ae043300ea81e1426d2030304848345c06e60b91019980b9c05c60625052640dc6064608fb047682254121a03e1026d837141fda042701b88167c0b16119d065982244072a056b08fd8272a06e304db01f08243411da042701f683fb4112a11fd015a819042335001d800c80c8c11f6088504418221c11da12ed044a810dc003a090f026b80dc41ba6002f04c58323c1efe072f0014812d4036a0959016cc34e41d3a0e99062380b62096b04d70487810dc064608fb0443823b4112a0989063083b541116089304d584cb408e90371826b8243c086e0323047d823b406e204b500db815ac23ce04cf88f481e32096b088707bf810dc064608fb04428220c112a098909888454416ae0893044781d0c0eaa00bb02398167c07ae0dac8239c0c8c11da0895051b8429a06e304d70487823b407c2042701b8806d426ed037181f08243c086e0323047d82254131209cb04478167c2361001d821b80064064608fb04428220c110e08ed097682254003a0b81001781e641efe125100da806cc00561311016a845440e860b5704498223c0eaa08310067807340f86000101eb80e4406e207e7006f40f5e0eaa03dd01ef81e4c0f1a02170916836fa06e3074300d980e4424ee0909048581e140ef60a73007a82ca2039b08ed0191823ec17020f01015d828dc061e119b0072c2314117e034a8017c0c8c11f60895026d83f62003b0437000c80c8c11f6088504418221c11da12ed044a800740f320f7f0928820ec036a002b098880b5422a2074305ab8224c0eaa00bb00178208c0f8600df097a8311c14ba079303ea81674268500df83a1824241216078503bd81f6414e6003583e782cda005f0887044182214086e00190191806d426220743044a823ec22a20755005d80b54111e088b0928823b425da02bb05cd828dc258e11e3018781e4c0f1a021308cd8082c11ba022b045a809f412120b94800ec10dc064608fb044a8243407c204db07f68007423fa056b04e5400760b3e1010800cc4bb426f6001906dc845a4139e117104c08027c106e01cd01478209c003a00e5001783a3408e607c9054f839941cce0db700c682734143a084f0220823e401be0b5b026784ee41cd60045062b8009c1d1e0e19045b82344117a08b9045d8230411a608c907b982bfc1b9a003504bf8260c247a02b305298336c054d) (ReplayFast.packedGroup 2 0x12ed044a8007406fe090f026b810d4096a0f7f02398374c1702098b064780cc40e5e002903e6813441e06078d026c815dc0ade0d3908a783a8a09b30435026b8243c064608fb0441823b4112a11e90749839dc0c3e095f069c832e209a3032304768323c1ba60435026b8243c11f60887044a8317c1532101704d58338c11260dc3023a411ce110e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x66b03238464426ce097d015a810cc05ae08910444846740bf202c301ca830441bde042b01968291413b202ed08fc8270c1925001d800c80c8c11f6088504418221c11da) (ReplayFast.packedGroup 0 0xdfe11f6088504418221c11da089503068196c0b5e))))
def a3 : List (Nat × Nat) := [(12,0xfd07c032418009903c81600a0035), (14,0xfd07c032415209904382000f206002c0140070035), (23,0xfd07083241820a904c82480c0040), (26,0x97814009a0300100038010005), (111,0xe0068832415c071030014007c0300130080010005), (114,0x1fc0bf05b02b813a03e), (230,0xfd06082d815c0a9052826412c088043821008003e01a80a0030005), (364,0x10007e83c41da0e806802f41700b405802b01520a2050022811008704201c006a029), (440,0x3f41c20c906082a41320870420180082035), (447,0x4001fa0e106c03401920c105c02a41320870420184082035), (491,0x7f03b81c00df06b034019e0c604f02380bc04e), (602,0x4001fa0e1064830415209904382100c0035), (615,0x7403801a00c905c02801320870300150090018), (618,0x1c00cc030012408a005), (673,0x7f83f41820b805802b4140040), (675,0x1c00c105b82c015e0aa05302380c002e), (706,0x7802b0100071034014009a03c01a80b4018005), (711,0x3fc1b60cf066831811c04e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59f04138225414da0ca902ce824bc23f20ce3000780f240796032d01788111c09a611828223c111c0e82075303c181e5c03a612808223c209c074a078903bf83db4196a03a783e182d82074b082705568084402ee027900cd84d64018207348178c3dac0f2a077d03ab81f0c0f9e13408157c00640552058b097680bb4086a12ed000c80aa40b1602ed0219810dc003a082701bf80c8c11f607b504418221c112a03a501ee80f7c055e038301be82dc40b4a05a7016b8279405220551031a82294058605a3019681604088e03a7062c80bc40b42124082d3c225425da0019000e80dfc104e02a902c580bb4086e043301d280f740b4a083b015780df416e203df02dc823ec064609eb04438222c0592061d090c8119409a60e3708a28091c04920db700c6829e41fbe0a1d02d682d4c228604ac82d2c17dc0f2903a58976800640552058b0176810cc086e05b902cf8007406fe0323047d82214110e08ed044a80e940b5203750151841940c4a0ca902d380f1c001e119b08fc832c4118e08df046e83874188e094f04a480b5c094a0551022380b0a074b06310976800640552058b0176810cc086e059f000e80dfc064608fb04428220c110e08ed044a81694074a02bd044782244111202d701ca837bc0aa2063f88fc82274058503a582c580c8c11f6088504418221c11da000f08cd832c4118a08df046e822d4188e08a1045180b5c0c6a055102d180b0c0b020447017880e940afa09430170416960c6212ed000c80aa40b1602ed0219810dc0b72059f044a823ec064609eb000e80dfc110a08830443823b40c7e088f044880a84111202d705b7837bc0aa20cbb016183abc0c8602e70322818740c36030502d282e4406aa0a69070d812641eb9063f8318820ec25da001901548162c05da0433021b816e4112a08fb0191827ac003a082701bf81ed4110e0ca9000780a5c0c7e02d704f2815440586032d0321819140b2e078907b681e5c196a017503e18080c274a01f103a3816c41bf10645841381904071106438269848120c8309c909e9832240ea5063f831884bb4003202a902c580bb40866043702dc8167c112a08fb0191827ac003a037f04418221c11da088b044980b1c05920c47030e82dbc0faa04d3071b80a4c065a0f5c8318c4bb4003202a902c580bb40866043702cf80074104e037f0191822541ed6000102fb81e5406ea02a30832832a40b3a062502d380f1c0f1e020b090082d8a0c4b082701ed84afc07b105f787b5800040f860323047d8221c1392131f03ce81d5c05921257072880b5a05db059f0191823ec110e08ed044a80b5418c209f104458224c0aa20393049784cac19c502a9800e8209c25da001901bf80c8c11da089505cd80aa4121e0909048580bb4086e0387015b8304c054a113f041d815760aba059784e484f4c0f06020305ee41576246603888232c27240bf2074081c4c209c25f102ed81548242c1212090f04548225400320323047682e6c25da001d01bf823ec110a0883044384c4405aa0c6108a882d5c111e02b7015d828dc0712030f017681194227206348232c209c0756027900cd8119401820741097d81cfa08cb079103cb8082c22660f6c8060c030403a60a7304aa81e0a07570827091b84f4c249207968176c3dac0f2a078f0105844ca055300190976822540af60435044a84bb40032057b021b80c8c11da0b9b047d827ac003a037f023280b5c0552064d019582dac061e031102cb83d6c056a02bb01ef80df4054208890312848640c36061d0123809241b6e0a7900f88287416a60649025180d5426d102a9844a8006411f6032304f584bb40af60465016b810cc086e055d047682e6c003a037f03da8221411060887017680f7c0706037d0312820ec0756029f0150822240552121906f78091c04920db7053c8294416a6025702fb82764022e0a3d072883c5a0bef12190123836dc04920a79012b82d4c143a083b00f88221c247210a106328394405ce05f7030d818740c4f045f0181417de110a0883026983e220757083b044a8006411f60323016b84bb40af60433021b823b41736082701bf81ed4110e02bb05b8827940522119b03ed82294101208df0470818d407560a3d072880b0c0dea06c3036f81c9c0e560b4902fb82d8c16960b3281d5c231411060887022383a1c0c6202f101d58250c0c4e02e0831ac48e424760247010182d8c1e0a073e8312c225400320323047682e6c003a0827097680dfc0f2a114104e481e7205db0895000c80c8c11da0b9b09768007406fe08fb04428220c110e02b7060980ad4112202a5044480e541bde07d5046e8466c16de03c901e5832e40526113f017380bb40c4a061b030e80c14060603550534812bc12760e788312c48cc09a6067308cf41876104e061b03a3827240e81061b841d8209c0bf20f270123809240c1b018d02fdc07c41cb609be82fcc27240beb136d03a941196086e0895000c80c8c11da0b9b000e8209c25da037f047d847d411160893016380b2409a203df090c8091c0492018d03228165c08ca13d303ce816660e8e0f0503c4411960c8603b701d9824f40c92046482cbc193c2465057b8191823ec11da02d50630815d6111e097b026841576112a00190191823b41736001d041384bb406fe08fb04428220c110e126103208134405aa02d7021b810cc071a05f504e480b0c056e0c1303a98222404260def011380b9c04920a9903ca820ec26da074101818155e0cba01f08268c223c188e02bb051b811ce11ba119a81bfc0c8c11f6088504418221c11da0895048680f8409b6037f01ac8375c1362032f0239815d40c3a097d015a822441112119b06f782dbc1d31047381f082434064608fb0443823b4112a047302e48272c086604d1016b813660aae02c28268c0f84121a0883044a8224c111e0c47065983a6416de119a8239c0f84121a0323047d822141106088704768225412fa02b50447822441112119308cd80b5c1bde043303ea832e4058605fb05b740dfe09b603e1048680c8c06fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5b902cf8225411f6032304f584bb4003a037f04428220c110e1311016a8318422a20b5704498223c0aa200bb01ee816a414da0ca902ce824bc23f20ce3000780f24079603c7019680f6c07b209f702d6816d412a60491010182534094a0b530060820ec03e60da7006ec312c1a4a073c8060c3dac074e077c805dc15440b160323047d823b4088e03df02d08030409a600dd03a081e2c0ea6078303bc802ec226d00dd841d8169c033e019900cd806740bee00db006e80d8c065a12550318c1ddc184a072a82fbc36fc226a073482d3c209c249212368060c0eac04f2019b02d380e940182074082d3c1dfc1eda079103e1800040b4707cf007882c920b430f6b03c781df40f8611168223c15440b72) (ReplayFast.packedGroup 1 0x223c1f64166e005d059a82ccc03be018d01d3c428c0f3900bb81578242c1212090f000c80aa40b16))))
def a4 : List (Nat × Nat) := [(93,0x3f41f00e806482a413208704001e40b005002080e006a028), (96,0x16107803301080700220090032014), (110,0x5c01e00ce05702000fe07103601840a0030), (340,0x3f41f00c9054826410e08003c81600a004101c00d4050018), (343,0x3f41f00d006482a413208704001e40b005002080e006a028), (374,0x7403401920c105a02a41320870420104050019), (376,0xf006b033016c08403c81c00880380120080032014), (447,0x1fa0e1064830415209904382100c2035), (452,0xfe07c03801ac0ce05b02000fc07903401840b0041), (466,0x3f81c00d606702d815c08003f81e40e206102b8140082026), (467,0x5e02c00f8078035c19209904382000fc07903801a00c205f02c0140070020), (469,0x16007f03801ac0d4067033010007903081600a0041), (547,0x7c03c01c00d706482b813208704001e40e006803081600a004f01f00e006002f0130080018008), (562,0xf807803801ac0b605702000fe07903881a00c205802800e006a020), (569,0x1a80b404a8234108035), (616,0x6802e01680b00538280132088043821006a018), (620,0x1c80e105a02b014a0a204c82100c2019), (683,0xb803c01de0c906082000e20680280124082030), (686,0x1fa0f807803801ac0ce06082d813208003c81c40d006102c014008203801a80c0040018), (698,0x6802e01600a70528280132088043821006a018), (701,0x3a01a00c1054826411008704200d4050018), (715,0x7c03c01c00d606702000fe07903881a00c205802800e0060020), (716,0x2e00fe078033815c08003f01c40d0050), (720,0x3c01a80cc04201e40e006102c00d4048019), (721,0xb082100aa04d0120050010005), (722,0xfd07c03c01c80e006b03041680a904c822010e08404001e40e006803081600a003801a80a0040019), (723,0x16007003581a80ce06602000f206102c015c0a0041), (762,0xf8078035816c07f03c81c40d005802b014006a02f), (763,0x9b04b819c0b605701e40e205701f00e004c019), (764,0xf807803801ac0b604001fc0f207103401840b005001c00d405e020), (765,0x5c01fc0f0068031811c08003f01c40d006102f814006002f), (774,0x2e016007f03c01c00d0063023810007e03881a00c205802800c005e020), (781,0x7f03e01e00e006b034018c0b604702000f207103401840b005002080e006a02f), (782,0x7f03e01e00e006b034018c0b6057023810007903881a00c20580280104070035), (786,0x3e01c00d806b834818c0c104c825810007903401840b00560280104070019), (787,0x6782c015e0aa05302380de02e), (792,0x12c06a033015807102a00f0060024), (794,0xf807803801ac0d4067033015c08003c81c40d006102c0140082035), (799,0xe406a03141680a50510234108024), (800,0x3e01c00d606702d810007f03c81a00c205802800e0040019), (801,0x3fc1fa0f807803981c80d506082f014407c03c81c40d006102c0140082035), (802,0x3f81f00e006b033816c08003c81a00c20580280104070019)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27d01238074404d60191042a8005c115e0909092384b4a002f07e7044a80c8c11da0b9b047d822141106088706f780b9c052608c7046e8107c056a02bb01be80a94076601c88008c225425da00190007823b4064608fb05c0800e4058200bb01c582e6c003a037f04428220c110e0b5708fa8222c058e0d0901c3813441f26032b0008826f40c0609d9006482b840daa0773037881d640e12079706d181e440e660d8d05818288c042e120903d4808e4048e008f004984914002e0f968064c11941042081d006483d3404220177061c8089c0dc206c5039c81cd40dee073f0390809f40472024701248034c186600930922807bc14a2006300308181e03820a488301c17d41eda075903bf81e5c0f2205fd80788085c0416016304f6417d60192055d8108805dc18720227039d81cfc048e016300c840b06064608fb04428220c110e08ed098880b5405820c6081c5c0c8c11f6088504418221c11da0895021b84944262202d508a880b061a12030f08cd82314117e08df0685826f4189d0039805d8225400320323047682e6c11f6000f05c084bb4003a037f04428220c110e03df04bb83c1c146e0e93015a80a9405aa02d7014b810dc086602c104848242c07160039091982b840daa0773037881d640e12079706d181e241b1a0b0305118085c02ea07a9011c80914048e09a500488055403220821040e8018423090039847683c1c064608fb05c081574007209c909e981d4c048e0dca82aec0c8c11f608870476826f42236032d02fe80b0a007307b504428220c0072034105348203c039301c903a981e0c0426017d00e8834520393081d041081fb40422017701138345404fa0239012280924039201d100e5809ac02aa0cb700f781c040d9606e903a781dd410fe01bf06b98292205830895000c80c8c11f608ed000782e0425da0e93016a810cc086e03df015a80a5c05ae0a3704448224412ee0b9b000e80dfc110a0883044380b0416de09d9080c83a7c147a06c3036f81cb415fa0f4704e440b06003208ed047d8225406460e7703ea8003c170212ed074980b54086e03df015a80a5c053602d7051b82224054a029f044883c1c01760b9b000e80dfc110a08830443832ec052609bd016080b9c0aba101907b682b840daa0773037881d640e12077f03cb8368c072a0d8d05818085c1446036d03d4808e4163a009103f48265c00c209a502dac213c02d6113082aec1ed4110a0883044381574139205f90232837f40dd606cf038181d4c0ef2030301998118c1ee2021300ea81fac16020227057e8091c04920b1d00c5816b602260dd482d4c11f40b3303550252415760fda0463001cc00e4048e0203011382e3c042207408231c0d04088e075309b68084c0606022700ea8261a088f021100bb830e41a2a02af80ea80c0a007300390064c17d40e810039840e8208404220177061c8089c032206e1036281cd40dee073b013e808e401a60d7300af8023c18660b4d001c402ee112a00190191823b4173608fb000782e0425da001d01bf822141106088707b583c040f3a006f021b84c4405aa0c6108a881d14111e00d700e6401be0f2a079d00bb80844110a06d3044181bbc16060cc903d481dc40e0e0323047d8221c11da09c9011382084103a027d011b808e4048a024700c8802ec0f1e020b00038491402c60e4503be8032404d6083f0422801bc00ea032b0015800a413de0730805dc22140da60883037782c0c199207a903ca81dc40e0e08870783828dc0eae02a506b98461402a9000f800c80c8c11f60887047684bb4112a000f02b58180c0176090f026b810d40c2204d104af83a7408e900bb844a80064064608ed0007815ac17360837000e8209c25da037f005d82424121602af0217806d40b2e123303bf841340f21042f800c84af40f2a12fb03c740abe01760909044a80064064608ed0007815ac17360837000e8209c25da037f078380abc036a055c8157c0064001e056b044a80c8c11da0a37015283c1c0176090b048482e6c003a0827097680dfc257a0795089f81d5c27a60211001f802f40553019f0047402ee112a00190191823b4001e056b05cd820dc003a0827097680dfc017601b501548224405420889015784854048e024900c6807c40c16060f02ae81824076502af84428221c11060019047d80aa411120def03ea80a84053e08910157810bc0866000f005d806d4112a12ed047680c8c0ad60603026882e6c0c0e0613000e80dfc07be0b6f015a80e5411ba03c901e580a4c065a0643030e8186c05d60355070d80b6c06f7093b018140d56110a0883024c826a205d7032d02548129406aa02eb018240aa60032000f02b580c8c11da0895051b80aa2055f089509768006411da08fb01918003c0ad6060302688181c110a088304438257c23d200270154822441112039306f7824bc0c7d02a98007802ec036a089509768006411da08fb0191815ac0c0604d105cd820dc003a082701bf81ed4057609e508cd8165c11ba123303c4822d40f2e0da904c9832d201770895000c80c8c11da000f02b582e6c0c0e001d041384bb406fe12bd03ca82724254a04370105847a40f1d000f800e8209c25da001901bf80c8c11f6088504438225413d602a902dc8162c055e08a9048782424121600bb021b810cc06f603870223820ec08c60b97015184bc4195202c900078154409a605bb0981838dc14f20fdf05a983a2c069e064306588129a0aa3083b02a8816b412a602470101807c40b3201d302cec2da40e6905518151816a4267205b505d94118e0b1605b90191823ec0f6a088704768118c05ae029102a880a840586064501968134c0c860363019f818d208c70827041d8165c0b720323047d8221411060887047680b1c111e02c9031a832a40c8a02970321838dc069e121702d883f7c08c602490101824e419b60f248223c02ec0866043701578242c1212090f0454800640552058b000e8209c25da037f044a83dac0b4a078703be81f0c0f9e0b97015184bc40e8a0b5706bb820bc088d) (ReplayFast.packedGroup 2 0x12ed0007823b4170200390160802ec07160b9b000e80dfc002e123307b681d640efe079703c88001c0bf90017844a80c8c11da0b9b02fa82284002e075303bc81e2c0426016301138091c0492019106c982f7403e2018103c18275c03aa0f28800bc2254064608ed05cd817d4067a0341019f8228411f6021100bb82724088e0c3901138345405f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9d906f78226c0bfa073d039480d0414d20a3d013581274065603110252417f60f6a089501b982794088f0c5b01d980b9e053e041e800bc2254003208fb01918004405ae) (ReplayFast.packedGroup 0 0x49d861c8089c0fda027d01238092403220bdd00f8807bc1ad20a1d04d18075404ae))))
def a5 : List (Nat × Nat) := [(7,0xfd07c032415209904382000f20580280104070035), (8,0xfd07c03c01920b6054829c13208704001e40b005001c00d4050018), (11,0xfd07c03c01980c905b02a413208704001e40b005001c00d4050018), (28,0x7e83e01e00d506482a413208704001e40b005001c00d4050018), (55,0x3f81fa0f807803801ac0c105f82a413208804382000f207003401840b005001c00d4030005), (93,0x7e83e01e00c9054826410e08003c81c00b005001c00d4050018), (100,0xfe07c03c01c00d606a02fc16c0ae05602000fe07903881a00c205802800e006a026), (228,0xfe07c03c01ac0ce06602d810007f03c81c40d006102d01600a003e01c00d4042016), (340,0xb082d80ec03e01c00dc04c016), (343,0xb005782a814c08e03f81c40de02e), (352,0x1d00d406082fc16c0a904c822010e08402000d4050018), (371,0xfe070037c1b40d604c825c10e05e), (373,0x1fa0fa07a03701820b005782b414c08e04681f008202e), (426,0x1fa0fb0798278138087), (445,0x7d83ac1600af055029811c02e), (453,0x3501920c105f82a413208704201e40e206902000d4050018), (535,0x3f41f00f007003581a80c904c82000f207003081600a003801a80a4040018), (547,0xfe07703801ac0d00678318132097047021c0bc04e), (561,0x3f81f00f006b030417e0b605802bc1540a604702000fe07903881a00c205802800e006a030), (590,0xfe07e83e01e00e407003581a00cd064830417e0b0054829814a0a2050026412408a044021c10808003f81e40ec07103401840bc05802800e006a021), (680,0x7f03e01e00e607003601ae0ce06483181820b6057026410e08003c81c40d006102c0140082019), (686,0x7c03c01c00d406602b810007f03c81c40d006102c015c0a0038), (716,0x1fa0f407983b01b80bc04f027010e07c), (718,0x5e01f00b605702000fe079034016005c019), (724,0x1fa0f307603701aa0bc04f027010e07c), (726,0x17007802000e206e034017409a045), (730,0x1bb8afa0a2030817c0ba0570268108074022), (762,0x1f00f007003581a80cc05b02b810007f03c81c40d006102c0140070035), (766,0xfe07703801ac0d0067832414c099047021c0bc04e), (771,0xe407103681a80cc05a02100e805a02200f007002400a)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x375098084ce20bef073d09b681d3a0beb001d00088209425da001901bf823b4064608fb000782e040072049d04e48225413d6088504418221c0c8205f903a981194121208a3068b80dcc01a6021305b480b1c2622033f03ea8269404fa0247012480b5c0866017d06688062c06220b9100ea8287419720779070d8375404da0a19023e8126c0b4b0b5302524127607be0323047d8221411060887044a810dc03661311016a8454422220b5704498223c24ee0ca901e3800ec02f201d9003a80f6c0302041d847381074058308d901a540766104a0aad00cf8066c0bed0179841284f4c033e019b02fb8035e184e0740801dc034c01ae0734801cc007400220825000c823b4064608fb000782e0425da037f07b581f0c0002003903ce826f40672032b019880cb40eae073103e6800a40076078f02d08082c19fa0ec9048584b3406d2106503ca400ee003208ed0191823ec001e0b8109768007406fe0011001c81e740672075704428220c137a032f01a18328c1456032d01958134c1ed6000103e182094112a03df0758800ec086e0433098f8444c0b49003b87b581cc400520323047d8221c112a02d506308224c19c60f1504c7835e40b9e04ac801cc3dac000207c3044a823ec064609eb0412800e40f2a03750151801d4007603dd065481e3c03b2043700bc82eac22a602470936407661ed60323047d8221411060887044a80b5418c2088b001580c3c0b42119b0485823741bdd003b847d83dac0f860001001c81e5400ea02a301ba82254064609eb041280f7c0076017908a980cdc0f0e017d05bd80736091a09a480bcc1e5427660756801dc0f7c0f2a0075015182e5c1ed60001044a823ec064609eb021b8318422a2002b001d401d6098a04bd099c400ee0eae021303ca8221c110a0883072181d1401ae037505d98060411ce095301a58030411b2010308888107200730825044a82724155a043700ca84544195607568008c006411da0323047d8003c170212ed000e80dfc110a088304438225417360011001c806d41072003b0919840641eda0797001181f1400ea079101058294c000e0c17080f808c4048e024905a981dfc22ce124500f88242c16ae0da906f7827640faa089b039982c742412036900b783c14005a136a80b7c1ccc0efe089b06d482b841b1a07a9044281bc4110606d5058181c240ee6088703a380ccc14d203e7062e80ea417320789065a80764103a0d9908938391200eb0ae106c681ea4110a06f1044181b5416060f6d03e28008c112a0323047682e6c0f2e070903b9820e4036a088701ef83c1c146e02b503ac8368c1122029b014b8288c042e0b6f0118808e4048e024903bf8459c270201ef03e7800b400c20b1d03a38044c14d2019100c58203c02f208210722400ee00220039041c806d4112a00190191823b4173608fb000782e0425da001d01bf805bc00ea003b08a980cd4067600c903c584cf40f0500c98108805dc187209bb068a401d625da001901bf8188c223e111c801dc0734110a088704858220c11f6083900da8485404920c6905c78268c1bde089b04768225413b201f100ea808dc04fa003b003a8275c0581007584d1822141106088706668084402ee006f037481dac0e7a0ae5038081b2c0f02074f039480ccc0682033d053482b6c1606020b0010809ac19ce0e2d057783dc40f460b01056682bf415d200070030820fc00e9003b80da800ec058e00c880e6c06d4112a049d08a980ce4066a01cc824ec20e4036a08fb02fa84854058e08a1019f8118c048e0249017d831a40392018100bb81e0c13ae0f2880e4c064400de0171892381e0202df0011001c806d4112a00190191823b4173608fb000782e0425da001d01bf80f7c1e0e0a37074980ad4112202a5044480a5c05820ccd0108805dc039207e90410832b416de03f1013e808f4048a024703108188c0c0a0619078f829f40c2a026b00aa8215410fe07fb030b805bc02e201388160c20e4036a0885044181d4c26da021303a0832b4067e046305348092405f60c6903c18076e12120c5a80e4c2254003203230476828dc111202a5047d8003c170212ed074983c1c00220039041c806d41736001d01bf8333404220177065680914048e024900aa8064418d201f100f78214404ae01d500e48188c223501c980378072401a6074e8037c24240bf9003980088225400320323047682e6c11f6000f05c084bb4003a037f095e83dac0072006f03118446200730011000e80064257a08950191823b41736079500bb8084425da0f6b03e28008c11f6000f05c080dfc086e01b7001f800e4085e078f03f38082c000e101f069481df4048a0247058e8242c0177112500c8400e61ed6089501ef83c1c146e0995015a81d5c112202a503be80a6c01a60d79004781f3c237e0b208008c225400320323047682e6c11f6000f05c084bb4003a037f005d800e40716001108b980b2422a60339019a810cc05ae01cd00ed81e440f120747010583fca03b7049d03c581d0404160b6505c740736002e077f03cb81e440f12074700b184b9a002f055d03bc81e2c0f06074100b1805f424ce0b8e8008c4bb40032000f047680c8c11f60b81005d800e40716089504f582e6c003a037f04428220c110e02c102198004405ae0017048580c4424660f6d057081b540ee606f103ac81c240f2e0da303c88363416060a23010b81ea404720247012484914039a08a104ec837bc1cda0733044d84e042412006107228207402f209a480e6c23b4064608fb05c08368c0f2e0f6d03a38073410620f05044880a7c111201f103c4826fc03b60c5b0301c05ec083d031184858006411da0323047d8003c1702088709768225406220211024e830e4137a033f019580cb4147a07208188c23ec110a08830443823b40ea6136d010981d04044e08a10124827641bde072d044d828f4106a0bd1053480cac06220d6901f38129412f20e78824ec242c003208ed0191823ec001e0b8109768007406fe088504418221c112a021100bb812741391) (ReplayFast.packedGroup 3 0x20ec2d5c1126088f093b832a4125e036d01e380a5c0532049d030484c5407b60da3072d810720c13079704de817d6065a0f68824ec20941702088504418221c093a120704de80d0c068e032d0728828f42026072906df8067c1969049d87b681d640efe002b03e784d0a039b03df001c8007400220825000c823b4064608fb000782e0425da037f04428220c112a049d04e4817d405421153019a832a4052e0a0d030280dd4077203db01ec806040399060584e48165c1062074082fac00740022082509768006406fe08ed0191823ec001e0b81001c81274139203df044a827ac0bea0b97003a817f60bf2018104a982694040602130974417e60546))
def a6 : List (Nat × Nat) := [(8,0x1fa0f8078032415209904382000f205802800e006a018), (11,0xf807803801ac0d4067033015c08003f81e40e206803081600a0038), (28,0x3f41f00f006482a413208704001e40e005802800e006a028), (29,0xbf05b02b80fe03f), (55,0x7f03b81c00d6067832414c099047021c0bc04e), (58,0x7f835c1920bf04c821c0fe056), (93,0xb005581d00e006b034019208804382000ec06102f01600ae055028012008a005), (100,0x7f03e01e00ce05702000fe07903881a00c205802b814007c038), (107,0x97035819c0ae038815807c026), (183,0x2c00fe07e83b01c00d0062030417e0b0056029811a08704202000fc07103781840b405802b813005c01c), (184,0x1a80ce06601840ba04e), (188,0x70035819c0b605702000fe07903881840b005001f00e004c019), (228,0x2c00fe07703801ac0d4066032414c099047021c10006102f01600a004e), (230,0x7e83e01e00d506482a413208704001fc0f205802800e006a028), (236,0x1c00ce05b02b80fe07903881840ae05001f00e004c019), (237,0x3b81b60cf064831811c04e), (352,0x3f81b60bf05b02b813c03e), (392,0x3f41f00f007303901ac0cd06482d81520a6052826410e08003f81e40e206802c0140070035), (526,0x1fa0e006c035419c0cc064830417e0b805b02c015c0a905382941440a004c822010e08404001f80f207103481840b004001c00d4050019), (722,0x3f41f40f406e02f00f806d), (762,0x3f41c80d606082f41680a505102100ac035), (763,0xf8078033816c0ae03f81e40e206802c014009c035), (764,0xfe07c03981bc0d806b832416c09904381fc0f2056), (766,0x7f03e01e00e607003601ae0c905b02b813208704001fc0f207103401840b005602800e0040019), (769,0x7f03801be0da06b02780c2057), (770,0x7c03c01c00d606702b810007f03c81c40d006102c0140070020)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7988007c0064064608fb04418221c11da12ed044a8003c0022090f026b810d41ba6098b064780cbc003a003902bb800fe05b20474801cc10d409ae090f0191823ec110e08ed044a8134412be0027074e8338c08ea061f01c9847a41122119b015d40076086a04d7048780c8c11f608830443823b4112a0c5f054c815ec11260c47074c834e40b960559083e40046003208ed0191823ec001e0b8109768007406fe08950008820940072056900278159c059202a108a980ce4066a0337001f80104008602c703cb84dac0e8e03dd07828092414a60227099281e42058f08390412849ac0c0a073d01ee82e3c02f3020301884010e104a079503c381e7407ba037500be82dec0af209a4801fc00fc139202d503ce400fe036a003f002181e1c0f3a074506788033e0fb201df04dc4013e0022003902b280074104a0019047680c8c11f6000f05c084bb406fe07b504428220c112a00cf00208013c02f209bd01a180cfc065e032d051580b1c0c3203a781ee80dd4054609f7065480ee4233502c7847d822141106088704848228c0ae203730207837bc19860e9880bcc013c107208250020815a402f2079707b681d6406ea0b97001181d1c005a116707a08065c03f6078904a9807c4121208a302b9826fa02f3083902b78209411f6126b04eb805e4172e02c704508118c0c8202fb04848073619a2006e80bcc2094112a046501f3817dc07ba090908e64013e104a004103e483dac0eae0795001182e5c0e8a082d00168013c0462019705b480e9c12a5004182b781f24086e01b500208010c1ed60795000080f7406ea0b97068f840841af2074503c38242c0ada07d903be81f3c167900cf80088006411da0323047d8003c1702003902b481f24003a0825097680dfc110a0883006782724093a10e90903826f40686033f019780cb414560ca300e6805e40c1e041d039a8414c0e79041d84428220c110e002d03a78404c206e072280e6c1d5c0e8a002d03054033e036a003f07b581d5c1b7e0001004a828a20073001d000882094003208ed0191823ec001e0b81097680dfc112a003900e68033c22a61151019c80cd4086e02d5020e81e240f22074707828123604920baa820ec20940c0a03dd01888091c04060bab05c781cfa0623082503028254c1a6e0181039e830bc091a0c38816ac27240c2900cf80e6800e4112a0019047d80c8c13d6001104768003c170212ed000e80dfc110a0883006780b540622041d04de80d0c067e032b019780cb41456119b02aa80f740bfb02a30654415561e9a082503da818640f160909045180dcc081e0bab01238092426320952820ec1e5c0f220375015182eac265e0247072d8254a062302d50067800e4112a0019047d80c8c13d6001d00088209411da000f05c084bb406fe03110232801d407cd0311816a8033c039a0039044a8006411f6032304f58007400220825097680dfc110a0883044382e5c058e131103a981e2c05ae043305b48091c03160163018881de207cf0825023280f740bf902d58067807340072001d000882094003208ed0191823ec001e0b81097680dfc110a08830443822541392049d04de80d0c068e033f019580cbc065a0a2b0651805e40c1e0b57016a80b5c08660a3d016181cac0aaa020b0925405e60032032d0976820941392049d04428220c110e09090451818241bde03e7074c4033e039a0039044a8006411f6032304f5800740022082504768003c170212ed01bf8221411060887021b84944262202d505ab8222c1126088f020e8186c1bfa06eb036781c0c0ea607410418805e40f2e00cf0903826f40686032b019780cb414560f7103968154c16020783057e831040fb20a7302adc1f34166d017983c58000c04160753044a8006406461251021b823b411f60b810976800ec02f20213030b808ac137a055b030ec08dc2211061b81ee84bd424ee090b09894185e0366089504848347c14ba075303a081e2c125e021300e98082c23f2022b0688809f41812061180c083032083b0895000c80c8c24a2001d0412823b411f6000f05c084bb406fe088504418221c083a06110903826f406860347019580cbc065a0a2b08cd80af407ba0553030b81d440e9e101301058000c196a002b090e4185e104a021706df808e4033e022b0105848da0aa7088504418221c112a09090207829741bde0ce3074c8154c1985061187b681d640f2207c302e1c0004266d041d8412800ec254a0aad01058067c1b7e075080e6c00e400220019047680c8c11f6000f05c084bb4003a037f044a80f7c039a041d03088170c059202a108a980ce4066a132503c481d1c1fe2022682e1c184425da0019000e8003c0022003900e68107407be0825047680c8c11f60b8103da822141106061704de80d0c067e032d05158170c2226061987a681db40dd606cf038181d4c0f060741039683d0c0f8607cd07754170e07be088504418221c112a0909045180dcc081e0def074c82dbc0b860cc2830bc184425da0019000e8003c0022003900e68107407be0895047d80c8c13d60825047682e0406fe0885044181e5c1b46037505cb80a8c1af60747099780a5c10620e5b04e18239c12a609a501a58091c04060e0d01938322c044a01ef01ec8083416a603c302524184625da0019000e8003c0022003900e681074104a08ed0191823ec1702037f044a8184422a60339019a818560f1207470309c32d404060f048308c4bb40032001d000780044007201cd020e8209411da0323047d82e0406fe088504418221c112a049d0903826f406860347019f83ac40656032f0196828ac19460609030782d5c05aa02d7021983944147a1013039481c841fe20a228307c182c0e6a0f4103a74182e1446023906df418260032032d07a68134c104a088504418221c25da0909045180dcc274e040f06f780894179e0e9908ca81cd419860b530516412761eda075903e180004263d041d81ef823b4064608fb05c080dfc110a0883044382254086e01b3092884c4405aa11510888826540839) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x11014084af2009f04dd0191823ec110a08830443823b4112a0057014680a2c04fe0b81001780d640f3606d1037681c140ede0f7f057180cac065e0331019680d1c067e0339053f82c0c0f860001039781d0c0eaa080f001481f34009e03a703c94013e002a021700278206c103e0e4500308024400b7009b00394015e09ba0323047d82214110608ed044a83dac002207c3000080a3c0502082505c080d640f3a032b019780cc4065a0347019f80ce414fe073103a281d5c005207cd002781e5407ba03750151827dc195203b905fa4013e10560cab002b8025416620055002d836fa0087000f04428006425da0041014680a2c04fe002f09634010609ba0f6b000880a3c05020f0103ce40046096a) (ReplayFast.packedGroup 0 0xaf000f00278010c09ba))))
def a7 : List (Nat × Nat) := [(7,0x7e83e01920a904c821c10007902c0140070035), (8,0x8003f41e00c906082a413208704201c00c0035), (14,0xfd07883241820bd05a02b0152099043821006a028), (28,0x1fa0f106483041680ac054827013208704200d4052018), (31,0x8003f41e20e806802f41700b405802b01520a2050022811008704201c006a029), (32,0x1fa0f00648304152099043821010207903800d4050018), (33,0x1fa0f8078032415209904381e40b005001c00d4050018), (39,0x1fa0f00648304152099043821010207902800e006a019), (43,0x3f41f00f0064830415209904382100f207002c0140070035), (45,0x9b82d007803801a80c8048014), (103,0xb082b80fe04f01f00c005e026), (188,0x17107c03c01c00d8067032416e0ae04382000fe07903881a00c205802b0140070019), (230,0x3f81dc0e006b034019e0c9063029813208e04381fc0c204e), (355,0xf8078038019c0c905b82b813208704001fc0f207103401840b005602800e0052019), (362,0x7f03e01e00e006702b810007903881a00c205802b8140070020), (392,0x16007c03c01c00d8067032416e0ae04382000fe07903881a00c205802b0140070019), (582,0xb883e0100079034015406a019), (681,0x3fc1b60cf06483181820bd05a02c01580a504c823810e08403c81c40d2019), (685,0x97814006002d0100038010005), (737,0xf804001e40b005702a80e006e0350100064010005), (766,0x6c035c1820b804c8250110087), (773,0x7c02d810007903401840ae03e01c00dc04c019), (776,0x2fc0fe06f82000fe076038818406e02f), (777,0x78038010007103401840b0057028013c05e020), (781,0x6b83501920c6054829413208704201e40e2069), (782,0x17907e830417a07401c00d4048014)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb99057580704170202ff01908223c022203df038b8425c248a01378054837aa02230227012282254072a0397015c83ba4178a000908cd824a4163a03d3007f80f5402ae0851009b83d4a021b0b53000c823cc007e000f038e84bb4275e027f07c88220c110e08ed044a81c4c217a0bd3008880f7c12ee070b071280cb4123a02db076180bd2013712ed000784ebc0426004f001f800740e3a027f07c88006411da08950876806cc0136010d04578242412160715038980cdc18ce022b01038082c0e2e03df04bb80cec21d610e0819dc1c740e2a0713019183e440f9e01d10386823cc035601af00bb8084c04fe088701338275401a200c70020849dc06da036b019d832d403460ec301be826bc023a016b00af8042c1bbd037d85a9807141f81033b838981c540e3a07e103f68208423960ddf00af8042420ba01908191c05dc04fe0277013c809ec0645033780bb809fc04820247012480c8e155a030f80c881f840fda1123062540436001e009b038682284003208f3038e806cc21da12ed09d78084c009e003f000e809fc1f22088504418221c11da08950116837bc0faa030f0086835f4065e032d01498412c0e2e020b086c404360e3a071500e881c3411e601b30876805dc0426027f0086808ac0416071704d98224c0082130b04ea81f841332027909e9404360e3a071500e881c3411e601b30876805dc0426027f036081c440dba027d01208091c04920267013782ab4032209d500688031c0fc207ed041082154008201290625845d4169e0a5d04d980444021a039f091540c3e0366000f0876809fc25da0f91000c8225406e613910888829740fd2071701058001c01ee022b058e8090c21ae02d9886981c4a0137000f038e806cc21da12ed09d7800fc02ee021300278007404fe0f91000c820c4019a02d901878242412160715038981f642612009b03ec820c4048e130500c840c3e036610ed00bb8084c04fe12ed07c880064112a0a5d04d981c5c04160007007b808ac04fa0243060c827cc21b502d9800781c74106201b308768013c007e001d097684ebc04fe0f91000c80dcc06f2071506f282a840482009b81158081c21c1004f80078006411da089501f08013c003204db01f082434007e001d000781c7425da13af013f82214110608ed044a8084c0136071901518494c2362042b00c280ff4080203ff038a828ac03a2022d061c834540e1a09d5047980d72045b10ed09774026e25da000f09d78084c003204db01f082434007e001d038e809fc110a08830443823b4112a0177004d8089c187213a3011880904048e02490386823cc11420def011680b5c0e2a01d104ae837540fda07e3041a8064c0252070b008882744217102d7826d822141106040501fc80b0e14560c4c8116c1c741822089b038582f4c0e25009b89768003c275e003f00bb8084c003204db01f082434003a071d013f83e44110a08830443823b4112a10ed00d98474c0722118f04be846c413360373044680de40856071500e8802440e1a08f30020837bc069a09d5046e826641386027d08bf40246019a0aa0801fc0074001e071d097684ebc04fe0019038d8243409b60fed07e4847f404160ee5080580892003b000f038e84bb4275e027f000c82254003a0827001f802440e1e0b6d077c84e3a012312ed000c8003c275e001d001f8209c0e3a083b013f8084c017a0091038c8026c044e09a501248060402fa01f1038a8083e03aa0f74804dc4bb40032000f09d780074007e0827038e809fc21da01b3089c84e440e2a009580e884a02012312ed000c8003c275e001d001f8209c0e3a027f04e482ab421da01b3089c809e4272209d304aa400fe11da089501f0800fc009f0b790387400fe0cb6090d038e809fc0426003f038c80dd4054610650810824ac13ce0c3905e281c32007f03e1044a805dc007e070d047981c34114200bd0109819b40cb604db01f0824340e3a027f04428220c110e08ed044a837bc009e0333019e80d4c16be097d015a810ac23a608dd05f48274c1a29004f838682284017a021303368196c121a071d013f801040722039504f3824ac1a2a043903328010e126602fe8020c22841845003f80bb8084c0cda065b048681c741076027f06aa8306421da027701c88196406e60de4800ec003c0e3a12ed09d7809fc1f220019038d8243407c204db06e283fb40e2611fd038b803c41dca0fc5010582d8c000e0f8c8007c006425da000f0050800fc09ae001c801fc003c014600a1000c84bb4007e004101458010a007f0895000c80c8c11da000f005182e6c11f6009f05c08027400ee00a104428221c25da003f002180dfc009e0091090183db40f2e136b03ac83be422e602c901508304c066a0791021980b5c0576038701c181d1c000e002b01878466c25ce0cb101618237402c6099d03bf40246112a0323047682e6c0f6a009108b980b2422a60c13019c80cd40676037d01c6802540eda070303c181d0403ae0f4100be84bac1ae2020f05db402560422022d0975809f4269d009183a98084402ee022d0975809f4048e0249039a837ec155a08a1019f80d040fda095504ae8015e03aa006f03a74013e0146009f005080c8c11f608ed044a830ec1d26038a8021c22540032032304768003c01460b9b047d8027c1702009d003b80284110a08870976800bc1efe0ff903c981d540f360ef9019a80844071612eb03a1400fe112a0323047682e6c11f60b8107b581d5c0f2a0f0108b98454c066a033b03ce810dc0f0e074501088060c03be0267001cc09f40459000f800c80c8c11f608830443823b425da08950007813740086090f021a800740072056b02bb8159406b20c8f001f400e625da00190007813740086001d0191823ec11da004f01ac8374c191e032f001c4013e0032000f026e84bb40506028f025a84b1a003b0323047d823b4009e035906e98323c0039004f844a810d4121e057b02c580bb20087000f04428006425da004f00218015c051a028b013f800bc255d005789768015c0031) (ReplayFast.packedGroup 3 0x17ac22bc1166090b038a84bc40e2601d100be81f3c01ea010d008883a5404560207010581c5c21e210d101b581244129a0ec301be807fc0fda07e300c6806942296027b85da8049a03ff071d00e881c4c0e2206f308e58312c1502027b00ff8099c04de09af00638215404a1011180be80904048e0249018780632021b091b049b843c423f1009b89768003c275e02130027800fc003a071d013f822140dba0883036082c0c0e2206f307c88221c003208ed044a805dc013609c90113830e40fce07e903f682084103a0247012481c340322095d00f8807bc14a208f30450828740e2a01d500e58095c12120373068b8316c076603b500868274414c610d7008b80e7c0e16))
def a8 : List (Nat × Nat) := [(7,0x1fa0f806482a413208703c81600a0035), (14,0x1fa0f8078032413208703c81600a004101c00d4050018), (28,0xbf83e010007903b01d00d0058), (31,0x1fa0f8078032413208703c81800b005001c00d4050018), (32,0x3f81e00c906382f81600af04381fc0e202e), (33,0x7703a41ce0be05802bc11c02e), (39,0x1fa0f8078038419209904381e40b005001c00d4050018), (43,0x3f81c00d606482d814c099047021c0fe071037817809c036), (72,0x3f819c08003f81d80bc050027811806e02f), (74,0x1fc0e003f81e40e206102c013c082037), (77,0x7e83e01e00c905b026410e07902c015c0a003801b80d4050018), (134,0x1d00e706b83301920c505382801320870420158090018), (136,0x179078038019c08003f81c40d206102c014009e04d), (155,0xb4e0a8051016807a03501680a004401e), (255,0xfe07d03c01980a804001fc0f807603901b00cc06402f014009e04401b80c005000c), (263,0xde06b833c19208703f81c40de04e), (278,0xd7068032415009904381e40e2069), (317,0x14e06703180e406e03501980c805e02b014009e048021008801c006), (353,0x4001fa0da06082bc14009e04e0248114040), (363,0x1fa0e106f833c1820af050027010e040), (364,0x5501a80cc05401d00c205802a80a0028005), (378,0x7e83e01e00e8070035c1a20ce064831818a0c105b02d01500a2050026412c092047022811008704202000fe07903b01c40d206603201840b0056028012008404001c00dc06a028011006000c005), (401,0x2fe0f007003380fe07903881a40c205802b814009e04d), (446,0x1fa0c105802a014808c03881b409a028)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x28d0145806ec04fe071b01c181c7c121a03e1021483f2404861243062a82f1c1fa20f5e8015c003c25da0f91000e81f0c0e3a088504418006411da0895004d81c7c09a6010b041280e1c022208a90457822cc121a0909048581c540e2607cf009281c6407ba03750151827dc25e20f550015849dc217a0eeb098180ee40e1a01ef0515835f40386113c8015c003c003212ed07c881c7c02160713009281c6407ba02a301ba827dc0f9e08250269800040f86088504418221c01ea011d0091808ac090e1339074481034166a0b25051581f6400560029038681c2c05ee033f016680bbc088a02f900a5c38dc099501238269823b40416071701dc80f0414560ed308bb404761f22071303e782094000207c3011f8091c16660b1d00c68048c0056037d008e40496104a000103e1823b4196a019500cc832ac0e1e031f092b8360c0e16033107ed40446003208ed000781c740136071f01c38007402160825026984bb41f2207c304428220c0222014b038c80f7406ce130300f7807c416a6120f00928121c26720e8902068091c14560c8b05d5808940e2e020d06498396413f10125838e84c0c03e2088504418221c044e09a5012384c5c0e2a01d7009281c34166608f3045081f541bdd0387841d843aa06cf03ff09d14052e0222001d000781c740136071f008582094003204d3097683e44000207c304428220c11da0895098f81c3c063e02a1019c8495c0e16083503e68052c04f60489064f81c341c9a071509d38482c1756071701ef8458419521261014b83f441946121f0515409ee0e3a022704d284e9c02eb0175038a4052e09a608ed01f0816bc27460fdd07e840446003a000f038e8026c0e3e010b04128006409a612ed07c8800040f860887044a843b40366022d038c80444009e070f018f80a84067212570385820d4005207cd00a581c5c0416101f0389809ec04560489018b8327c1126070d052e8393406d20367038a82c941476113a813dc221c046e02470599830f40fb6112e80a5c3e44112a03df088883784071e0715007a82c941969004f838c82094259a004f0105805d427190111838e808b40e3201b308768134c1f22000103e18221411da089501f0816bc0b2211d301c780e4421d605bd01b980de40e2a134d038780c7c24ae0fd1065484374065e0de306f082aaa021712ed07c8800640e36038309218243407c20dc507f68268402960243038981c5c041600f101158301c1ebe125703854026e003a000f038e84bb41f220019004d81c64070e010b00f982434022101f3841281c6406ea06dd04428221c1e8a0b01038e81b040f6a0883044a807cc042a0213099c81c3c03020d7504a9837040e1901f3838c80a8c06ea03dd038e81ed4112a0c3904d281c340302017d061882994059a07150987817e20223010b000c8003c25da0f91038e800740136071901c380a8c06ea03dd04428220c11da0895026d816bc0b9213a309298408420ca04010495828ac08720bc5049981c3425e2136d045382dd40e1d010b800e80064001e12ed07c881c740136071901c38209406ea03dd000081f0c0e2206f303da843b4036601af00d5808b424ee0d1f0457822cc121a090b038a81c4c03a2017d0088834dc0f9e00f506af8068c034a02030592800ac06fa011d00f98042c0fc6027a807cc03e4024d0387838d80e0c121a0fed0121808b417560716804dc003c25da0f91000e800040f86071d000c823b40422009b0113830e40486070d01c1820941392131f026d816bc18d6070e81c1c1c6c121a03e106e283fb413420713038b80cee04160c00804dc0844001e12ed07c880074000207c3036e82214110e0f45058081c740d8207b5044180064112a10ed00d9800fc104a009b0459824341212090b055681c540e26019503e7832ac003e070f015280c7c061e070d06fc80cd41aea0c9f025d80102061f083107264026e0032000f097683e44003a0211087681c740366003f00bb82094000207c3047682254045a004f038780c7c01360717010584a94045603e1026d816bc04820391060e80dcc06f2010986f281c320137000f044a8007425da0f9103e18000421da071d00d9800640422003f0412805dc045a004f038780a84063e01ab00d781c440de606dd01ef8444413660de101c7832a40e2a0379007a80f34078e01d1004d84a94155a020500d2806a419b2012b00ab8277c02120138804dc3e440f9e031f038e823b409b605af06eb830740e160f4d00e28302c1895004f89a384b3406f2020b04d981c5a007f0895038d8243407c20fed04d080e3c0e2e00f70105831cc17b5001d800781c7425da0f91000c82254275e027f001f8013c003a070f05b683be405420719038b8084402ee020b000384a94045607e703f481fb404860245012384dfc21a6019103898242c21aa112d058e40076007e001d000781c7425da13af013f83e44003208ed044a8084c0136031f05b683be422020719038b805dc0416022b013e830640e1a02f5847980b7e066a0b80804dc4bb4001e13af0109800fc0e3a027f000c823b4112a009b038c83bcc05ea0c390386823cc114202df046e80a5c116a090b085e40b7e001e0719015180dd40f6a071d097684ebc04fe0c39038682994059a0227012480064112a08ed05cd80c841de603dd0027800fc003a119b0187817e405be0181038a82694066f07ed04ae40c3e114208f30476835f4067e0eee816fc4bb40032089504768003c0e320b9b019083bcc233602a301ba81ed40e3a13af013f830e40e1a0a6501668228411e602270124808c407ba004f001f822140dba0883036082c0c0de6088702fc84a6c03020413020582874134a0a2b05348236c0fda0821040e8203403e201ef0575837ac03aa0b53012b8057c060205a9085c80b7c120e0e1b0721824a4094902f5800c8225411da000f004d81c6417360321015180dd407ba12ed09d78084c009e003f000e81c7404fe0711037983e440f6a088504418221c21da01b300d7806ac045a1277068f822a405e9) (ReplayFast.packedGroup 2 0x6dd04428221c1e8a0b01036081ed4110608ed044a8228c06e60a5d06ba803dc0216070b004d800a4164a12448085c23dc13a1009b838681fb40fd207e707c881c5c000e071d036081c440de606dd0385800a425560b19059482c6c152a0c7f09b7805020057016308698069c0321001d800781c7425da0f9104428220c003208ed000e800ac09ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x27f0360823b4112a0a5d06ba803dc0136032d047b80d8421ae09d5058c826620223071b040e820840fd207e7038e806ac035e0f91013f81c5c000e0177001581c4c0422) (ReplayFast.packedGroup 0 0x1370f91038b8001c0422))))
def a9 : List (Nat × Nat) := [(14,0x7e83e01e00c904c821c0f205802800e006a028), (21,0x70035010007403081780b00550280134028005), (31,0x1fa0f807403241820a804c82000f2076030016009003801a80a0032005), (39,0x7c03a01ac0d006482a011008704001e40c205802400e006e0350140064028008), (77,0x15a01fc0fd07803501a00cd06483181820b805b82a013208a04201fc0f207403881b80d206603201840bc05a02c015c0a004001a80a004201e00e0030010006), (124,0x29c14606703180dc06602f01580a004f024010801c006), (132,0x14e06702b815007f030814008c028), (133,0x3341920c1056828011c088), (136,0x3f81e00e006a034019e0c906082dc15009904382100fe07903a01a40b005702800d4050021), (165,0x2000ff07e83d81dc0e607202f814407e), (186,0x19c0a8030817c0ae028), (249,0x1f00f0070032415009904382000fe07903401840b005602800e0050019), (317,0x3fc1f00f0070032415008704001e40ec06803081600ae05001c00c0050020), (367,0x7e83041700b705802bc140040), (378,0x3f41820b805b82bc140040), (391,0x7002000e206102c015c0a004f0178080018008), (411,0xb803c010007f03881a009e021), (413,0x2a80d403c81700b005502680d4032005), (449,0x15407e83241820a804c81e40c005801a80a0032005), (451,0x7f83f41e00c105402800e2031)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10eb03fa81f140f320e3107f683e040f1d0005800e84bb41ed6002300078006421da01b7003b8001400020825005d81e5407ba037508108347c1af2090d048581e1c237e00c1069b402ee25da0019000e806dc00ee0005041283dac000201ad00d88003c21da07c5001181dc40e0e06ef00508225404220177004d80634254a019500d2806a4040a020b05148007c0f1e0757015280f7c2222104b08a780c7c0f0e077d0060832a419ea11bf014b822cc1af2037501bb8224c06f20d6300ab805040e8a015b019a8327c1bf20305025d82e0a0137082507b5823b4112a090d01f08136c0b5e05dd01c8833d406e6037903c384d340eae031f060e8375c0e8a07310019c1f641b3d0005897680064003a01b7003b8003c21da0f6b03e28008c01420887047682254013600bb0454824241216078703be805f40f9e008701ef83be40eae000503ca80dd405460ef30978835e40012010d08df8418c164a0b27054583802000b00190976800741ed6002303e2806dc00ee00bb048581df4010e0ef903ab80f7c0f9e090903c3822a40136000f08768028411da0895000280dd405460ef30978835e40012003308df82c94164e0cf103f680132010f114907b540016042212ed07b5802ec1216077d03e7824240f0e08b304548026c0032001d00db801dc001e10ed044281bbc110606d30581833240f5207c5001181dc40e0e00a1047683be40eae011d010380834000a112b087583bec221e073101988021c032e01990026825a418fa002d05a981d14221a033f04c88202c053e04c1015f4021e0e620ef903ab8225407be08ed04bb83dac1216077d03e7824240f0e017d044281bbc110606d30581833240f52002303b881c1c110e0cf100c881f841042081d00af8391400c200c70043800240572088f09c08439401330099002a4021e110a06ef044181b4c1606070703b8833240f520887048581df402be0e45003083dac0f9e090903c38008c21ce007300978437a000b12ed000c823b4003a0f6b038381dc4199207a9044281bbc110606d305818003c21da01b7003b8026c0176090903c38242c0efa0ef903ab804740416020d010280f7c042207cf00be822cc115e08a903e28008c01420887044a8021c001207bb000280ad40572088f044880a9412ea074500878068c033e01a90871835cc02aa00d108944043e0e8a0757010883dac0f9e017d066481ea40ee20707067880644103a0a1d00af83914018e0d730983809cc03c2026b017f8093c06a2034d08bb4021e1df20757044a80f7c11da0977010883dac0efa07cf00db801dc0f0e017d00d6806c421da088503778220c0da60b03066481ea40f8a002303b881c1c01420887004382ab404f201a500ce806a4164a0bdf08df81d141af2037704498224406f202b900ab832fc052e01410087804941c8a09b50198802cc0e620c2b016d8056c12aa046700cdc034c05fd015b84428220c03ba01e104ef80bfc027203bd05344049600c200c700924054e107e026a8087c05f4110a0883050e8043c07a6012b01de807841779014183a281e1c110a0883040781ffc100e0a6908a68078417e5008787b581df40f9e078700be822140dde0883036982c0c199207a903e28008c0ee20707044381f840fda0821040e805040322027900d28065c033a01a9059280134237e0d7901bc8054c1bb200870042804941c890141840e820840fc207cf00be8221c02be0e4500308031c028210df013b804bc02490141858c82cb4024b026b0091c20fc00e5011d81ef808440f9e017d03e28008c01420887044a834a4254a0ff7011c809040fc20821040e8057c21be0e45058e835cc001202a5015c402ee013612ed000c80074036e007700d6806c4001e10ed07b581f14004600a1047682254204207950108805dc023a078f02178082c000e07e7069480914048e00bb058e404762042079500bb808440ee20707037783dac112a03df04d9844442096038f067a8224406f2078703be80ae40f9e000901e380f3416460b1f059782c74164a015706af833c41d5a07e1009c8049c03ba09de804dc4bb40032001d00db801dc001e10ed07b581f14004600a104428220c110e08ed044a8243407c204db08e98460419ea102101c780e4412fa099b03ca80dcc06ee088d044980de40642031f00048084402ee078703ab802440e8a08f306f781f5411ba0b1d05fa834a406d6104b08138081c065a0e2901a984df200ef0f6b001181e64121a03e1026d837141fda09a103be81e3c23fa020b00018406a003b000f000c823b425da089507c881c74003a00a5004f801dc0146009d080382e6c0e1e027f038c83be405421101010881c5c12fa0007038d805dc00560713006a8242c013612ea806ac1b74110a088707a282c040e3a06c103da8220c112a070d0479835d4066a0040804dc00740146009f000784bb4200e0895000c823b4014a0b9b038c802740e1e02a104be81c6c02ee0f91077c81c5c000e021105bb844040e3a027f003b81b040e2206f3036e806bc0356009b0556809e4034e01a50101804740e2a01d104cc809bc13aa084105c081fd411e608f7062581c340e1601bd03ec803540f9a0b35009481edc10b20141009f804cc131a0a48808ec1c6c155a019b00d3809e40e3a01ab00d783e4404fe07170003805dc00560713015081b74110a088707a282c040d820711037981ed4110608ed044a8228c06e60d950085829741aea0b590385803dc0e1a0f4d001481f3413fa0141009f827ec03a6013304c6826641bda0111806a8292201370f91038e809fc0e2e0007038d81c6402ee002b0389808440dba0885044383d14160207b5044181f840222071500e88047404f201a501378049c02520379042c8026a023b071d038c804440e2a01d103f081fa40fce0f91013f81c5c000e071b00bb800ac0e260211036e82214110e0f45058081ed4110608ed044a80644248a009b044680de40216012703858056c005210d505914026e103a082103f481f9c0e3a01ab00d7805dc0135) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x12ed07b581f14004600a100078221411060887000c823b4112a02110113808c4048e096d06c082a14009207ed03fa843ac105a073103a280cb4114202cf008581df400ee017705568064c010e090d01f08136c17460c11050e805a41bde035d062681d5c085600d301fc824541a2a0787064980784192d0077800c823b4014212ed07b58360412da) (ReplayFast.packedGroup 0 0xbb81098089c046200490535831f414ca0744803bc0014003a))))
def a10 : List (Nat × Nat) := [(2,0x1fa0f8078032413208704001fc0f207003481600a0035), (14,0x3f41f00f0064826410e07902c014006a028), (25,0x2100a004f02200bc05a0240100050010005), (59,0x1fa0f8078032413208704001fc0f207002c015c0a0035), (67,0x3c01a808403c81c00c205802680d4048008), (76,0x9b82b007803001680a804800c), (77,0xfd07803a01c20c9060826410e08403c81c00c205802b81400900380120064028008), (93,0x7c03c01920c6054025810e08404001fc0f207003401600700370148090010006), (106,0x3f81e00c906082dc15009904381fc05c028), (136,0xfe07203501980c805a02100fc07402f011007002400a), (145,0x13405a01ec07603801a80c8048014), (146,0x2fc13407f02d010007f03b017807603801b80d4048014), (169,0x17e07f02000fe07602f00f807a03b), (173,0xd506082c015e0a604e023810e07f03901bc0cc06402d01500a604f02100b8044012), (205,0xee05802bc14c08e03f80fc06e02e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24b07844069e017a06690135405ee110a0883019380cbc065a0be903944044e00320ef901ef801f4003a0005041c806d40142000f04428220c11da12ed044a81eac0f5a07af03d88008c0f8a0d91084e82c0c0462019700fd808140412022700f8807bc14a2087108bc81ea415be0add056d838b402f611c7080c81d6414461389010d81e5c06ea0ef3099c82dbc00120e5b03bf806440f9e01130593405ee03e2088705ee82e3c03aa025b01088084c13460afb03a781d4c159a0bd507ba83bcc0f46018d020980a5c023b0aef0672401f6003a0005041c806d40142000f04428220c110e0019047684bb4112a007d03e48047402f60f7f07308243407c204db06e2826840852042701058294c00060f9d01f6828bc04860231012482f6c0286004500f8807bc14a208470436803cc01d6087505a98070c072a038f01bb810e4125201a300e883db418aa040700d2c328c095501a381b981ed413ae013307a5405ee023a001d003e81f24000a083900da80284001e088504418006411da12ed044a8008c1b22109d0000808c4040e020b011381e34121a03e1026d8371408520427037281ddc07da07cf077a82c9c0e5600f5019684194072a0bf1090a81e2c1126089104e180c7c042e12a8808ec007400fa07c90002820e4036a00a1000782214110e001909768225407be0fed038281dbc1efe002306c884274046201fb010380814041a020b01048089c03e201ef0528821c416a60b51008e81e6c09a60fdf00bd81d54063e02a1019c8495c09120ca9018c8132c0e5e0299024b8124c23de05890185405ee09a60fed04428220c179e021b03c984ce4082a040d051583b341fa9011d80da82ea416d20b8f09cf4026e27360754803ec0074000a083900da80284001e07b504428220c110e0019047684bb4112a007d07bf8243407c204db06e283fb4134204270194847f41f3a0e6101f180fb423620fc5007583bd404160a53014f80a8405460889051783e3404860231011e8092416be082903fb832f415120feb078f8041c03e20a5105ee82e3c02920025043983ddc03aa013305b38021e0d8a0960803ec0074000a083900da80284001e0019047684bb4112a0d91084e808c403f6020b0113807c400f2078d048680f8409b604270194846c417ba0b8f01088084c03aa02a109cc81d3a00f30019077c83fb416fa12c68002c00740142000f04428220c003208ed0976822541ed6002303e2801dc000a12bd03ce80004104a04d3004d80a3c023a078f0043816840416007d03ab801e4200a00510118801ec003e0a2905e384424054a019503ca8121c064203dd099c80d7c1952040d0097c0a5413890079805083dac00020077041280a3c0416007d03ab80a1c21da01b100d6806dc04420078803ec23b421d604d303e28008c063e125707e8830740e620331088481d140f9a007b003e84114167100798485840840f2a020b026983dac0002007700118028411da089505148442c00f207310884823dc1b361146808ec003c003208ed000281e7425da001d003b8026c051e10eb014380284257a082507b5800040f8a088504418225407be011d080280144003e02a5009781d5c1452079501ba827dc0772017b08b082dbc0f0e077d03e78283c0fb607d907aa81d141456019f8479835f202f712ed07b58007401420019003b80014257a000103ce81f1411da000f004d80a3c023a100500288220c110a082501438007c054a012f03ab828a40f2a007b0118843ac09a600230443822540b1a05c5036481df412160e4301b280fc402f60195010683bec1aba0731015881f341db6019d86de81d12032b0a390114405ee0f6a088703c38392c13ca130f04988418a025f007b0476843ac09a607c5001180284063e0339092b83f44183a07310198844240e8a07cd070480834141e0b5303ec8443424160786808ec0f7c00ee028701478134c104a0f6b000081f14004600a104428220c11da089508768088c036e111108258453c0f0e077d03e78047411660eed03ab804bc1452001f03ca80a9406ea0f5504fb835e4077203c505158443a025f04d3003c8385422120c8503a2404761ed6077d03e78134c000208ed044a8408419ea02f10596844241fa1009b897680064003a0077005080014257a082507b5800040f3a07c500118003c11da0895004d804bc21da01b7008e81e3c0b42020b0485840840f2a12cd03ab80c7c05420339092b81cc40f9a019500bd8091c032e0d29069d808641f8d017b819c8242c0f1e04d3041281ed4110a088306788254c03160c3d03c3805ec143a08a301b9836541b16120b066180e4c05a2039d05158467a032b0f6b01c8833d406e60b2500abc33c40f0d012f804d84bb41ed6001d00508006400ee0005095e800040f3a07c50007823b4025e079500a083604200901418412808c4032e12f28097c20940142131f03ab8495c0e620a850028808c4032e001f01138053c12a5011d81ef8134c00ee082507b580004004600a104428220c11da08950876806dc2096114f03be804740f2a0375015183d5420420d7904fb822bc237e03b901e280f0401820a2b050c843ca023b0895088881e1c209603df0269820941ed6000103e28008c11da0cb500ca8067401820a29000f80db419ea07570152835e41166031f019c8360c11260eed06ed80cc40636058700394026e25da0f6b000e8028400320077000284af40002079d00118026c07d203eb02d04026e0b9205af01f08243409a6082507b581f14110a08830476810ac244603fb01ff828ac0f2a0fd1004d81d5c0372131e8002c4bb40032001d003b80a040009007787b58008c0f32010f048680f841b8a09a103c781df404160007080d40016003a12ed07b58008c0142000f04428220c003208950002801dc0f2a03dd01ba80a8c01760757018f82db41862127903a2820b4213a0d910105808c40f1e0227014b80854267203d901e380ee4141a031701698043c03020c4304868172420c9010f87f681e6201770f6b03e281ed40175) (ReplayFast.packedGroup 2 0xcb7007d401fe1e3201250036801ac00c60085003f8204c04d600b7035281a9c049a013b00aa832dc0d46013880dec268c0042002500bd83d64035501bb847b81c82035f04db0542801141fd6002500bd806ac0cda040307fe406ae030204db05a9806a41926066b012980d7401a6026a80d4c06040f6a088504418069c06ba00d304e1809ac1822))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xef900d783f14048a023704bb81ed4001a09d705b780a441f3a02a300df848340355000d878c8084c0f6a0895003f804f41022029b00068266c19c20ce9007e8224425ca) (ReplayFast.packedGroup 0 0x1b04a30106806d4046208390025831f4112a))))
def a11 : List (Nat × Nat) := [(2,0x3f41f00f0064826410e07903801600a0035), (6,0x2fc17908003f81fa0fb07c03b01c20df06e03601aa0d006483041780a8050026411c08704202000fe07c03c81d80e206d03501980c205e02e816009c04001c00dc06a02c0148090030004), (59,0x7e83c01920c104c82100f2070030016006a029), (60,0x1fa0f806a832413208703c81dc0c005802800e006a018), (62,0x7e83e01e00c904c821c10007903001600a0035), (67,0x2b80e406a033019008402e011004800c004), (77,0x70035c192088043818006c02e), (93,0x1f00f00648318150096043821010007f03c81c00d005801c00dc052024), (135,0x3f41e00d506483040e0060), (137,0x1fa0f8078035419209904382000f205802800d4030005), (142,0x2f315f414409e04e0184044021), (151,0xff06d030417e0b504c825412408a), (160,0x9483fc1f00e006b832413208704001e40d006102c0140070019), (171,0x160078038019c08003801600ae020), (189,0x7e83841be0c105e821c09c02c), (202,0x2f013407c02d00f2074034016007003701a809002e014), (206,0x10007f83c01820b805001c008002e), (207,0x3fc1fa0c105e02bc140040), (209,0x32418e08703501980c80550298138084004), (210,0x4001fe0fd07a03b017809e04e024811407c), (211,0xbf03f81f60e106082000fe0760308178082037), (212,0xbf04001fc0fb070837c1a00c105e02c014008e044021c10007f03b01a80cc06403080dc058004), (215,0x2fc12807e83841be0d5068030416c0a8050023811008704001fc0ec06d03501a00cc06102700e006e03501800a4010004), (221,0xc105882b805c02c), (222,0x17e07f03f41c20df06a83401820a0044021c10007f03b01b40d4066030813806e03501700a404a004)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbdd063e80754134600fb001e804e427a5003d800e800340f92007d02ca8018a001b007d000e80014107201b500508003c25da000d001e8471c037b079107b68044e0416109c801ec0014003a01b5041c8003c001a01cb00f8801f4014200190976822540226003d05ee806f404c6025d0656826940462024703f48209c12da0a8500c88398402c6020b088a83e72039700a10124807ec14a601bf84b683982037b003d041c806d40142089500d481fa40f8a0ccd07308275c14a6104d0123809241f3a018d00f882e3c121601d504d1833440e9e0b6d02cb406a6107201b5005081ed40352078103a781ba40ed606cb03808082c14a6109d051780924168602d300f882e3c006f01cb001b406a6036a07b504428220c112a037300d4808c403f60a5305c781b341cae073f06ba81d42035308a30484820e4036a00a104b68315c1cc20a530124807c4171e01d509c1804ea007b083900da82254121a03e1004781d4414a6024900f882f74171e01d503a78268c06e6003d01d94044e001a007d000e80014107201b500508003c003212ed044a8084c26da0cad01188091c0492096d05d0807c417ba0e6100ea8268c022601bd05428011418ae01a90013831f4242200fb079e81d04065a08f704f781572037b01b509b6820e40142021306568092417ba09a300f880754047207b503f48265c199a104d04d28213c02ce09d707ce8060402fe090b01d981ba40ed606cb039e8165c1ef20b410618845541ae501a985428011418ae0027063e803ec0272072903c180cb402ee0f0d00e4404e601f601388089c0074000a01b509b6820e40142021306568092417ba09a300f8807540462007d00078221411060019047682254121a03e1026d8023c02260c57003183fac2422066d039e83f0c027b040302154044e112a001901f08023c09b6090d000e80014036a136d041c8028404260cad012482f74134601f100ea80034001e023104b68398417420247003e8221411060887047684bb40fd20113037481b2c0bee0afd047982c041bde013d021580f8c07da0bbf08d8404f60ed60ae5056d838b411e6018100c98058c1f3a010b044d81ca4144e0c7d017f8239c06660f708089c003c25da0fc503f48006409b603e1048680074000a01b509b6820e40142021306568092417ba09a300f782d4c03e201d501238003400fa08850441823b4112a0373062d833440766039101ca8064c084a040504958095c1456043902518248c2371008f847682de200c712ed000e8003c000a01b5041c8028404260cad01188315c18fa0045001282a1407c2090d09b68092417ba09a300f88072c03aa0a5100f782e8412da027d003e8221411060887000c823b4112a0feb06f78018c0dd2076b036582b940bee0729014482bf415b6033d05b38304402790063826d8243416a6037301da80ecc084a017b00d48129c0d0a01c301ca80e7c1f39000d803e800740142000f09768044c05d20113000c83be400fa001d0002806d40142000f09768003400c601bd03a78023c1212037300e6830e4037e08f3039a40736042a021103a9807060822133880dfc1d3c1146083900da80284195a0c3909ca809240e6a0f5704c8406f60df2088703a5838ac0f4e0af903d282b1415e206e3044284bb4110606c7057e82c0400fa001d0002820e4036a00a1000781ed4003208ed00e8805f412ba126b06b780924040201fb03f48357c044e0225066b82a14008a0feb010a808440412115f03918009c0ea6032d0757827bc26720a1107ce8104c2295008f844381d2c0df206e304428220c0d8e0afd0580838cc0f5203df00da80284112a074f0047806f40fd20fc5066684584111e138680dec20e4036a00a105178315c040a02090118807ec19ae01af8528845e2011f008f010884e84270d008f81b98228c1212083900da802840f6a0cad061c84e5404920b9f009d8073c03e100638006800641df203df003e80074000a083900da80284001e08850441823b425da089504868136c07d2042b001e81d3c12ba024900fd8089c044a0215010881d4c06ea02a3092983384080203d9014b828ac078e117708328270c1f8a065b07f580d72007b0839005084e1407fa0bae8006c00641df2007d000e80014107201b500508003c25da02130656808c4048e024900f8807bc001a003d013180634032207e904138095c150a1104801ec0034003a000500da84db4107200a10109832b404920bdd04d1807c403aa0231003e8003c25da003d00228012c0fd20c7d0666803ec01fa09d707948165a007b000d000e80014036a136d041c8028404260cad012482f74134601f100ea808c402260019077c801f4001e12ed0010800f418ae01ab063e80cb401fa0f2b0394400f6004a01b5041c8028404260cad0124807c403960bdd0528808c41742023901ef81ed4112a07e907e2800f4199a09a500bf809840126008f03fc8018c054a115508b081dac133d01ab84d182e8418ae0feb063e803ec035601398484804e20357088504418221c11da073d037481dac0d960ae5039480a240666033d057e82b6c1d5e013d883382c02027700fb009cc0dcc039900fd807d80604016d00fb844a80a8c25e100b7803780216084208cf020d40036000a001d041c806d40142021306568092417ba136d01ef801f4003208ed04868136c07d2042b0006819b4080603fb07c283fea001b03df04868006411da04db01f4810ac000a001d00da820e40142021306568092403e201cb05ee8294403de0237013e84db40226089504bb801f40f6a08850441806f4001a0327019780cc402f60be9075f8070400ff076b07a540036112a001904768007400fa0113010980014036a136d0050832b404fa08390124807bc14a20bdd00f88072c121a03df026d80fa4085601bd00c08091c001e0ef901188268c035e07e900c98095c25da0fc505a98128c08fe000d05e983e7416de104b01bb810e2001b02130050832b404fa03df0486823b409b603e902158060404ae0b5306498069c0019) (ReplayFast.packedGroup 2 0xa3505cf82e7414650063803e800340b92001902d780f84121a001d03e480014107201b500508003c0f6a12ed044a8018c1146037309c280e44072a02110495810e41262093305ea837ca00c704db047681d3c063e0dd7060e81ca40e7a0c810542400f600fa000d0412800740f920005041c806d4001e12ed09b682da40462024701248315c03e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1b500508003c0f6a001902d78172400c605d700be8257403f202490100807ec1e420de9066b82ea412da0ba1060a8315c0ac201cf0965837d418420a3280e7c1d2c0ea6) (ReplayFast.packedGroup 0 0x1cf88b084e540b9a055f099c8060418850063803e80034104a001d03e4800141072))))
def a12 : List (Nat × Nat) := [(6,0x7e83e01e00c904c821c10007902c014006a018), (27,0x24c0a603f81c40de036017009c044006), (30,0x1fc0fd07c03c019209904382000fe07902c014006e035), (49,0x1fa0f8078038419209904382000fe07902c014006c035), (63,0x6701c80d4066032013800c004), (66,0x1fc0e006f835819c05e), (71,0x3601820b704c822010e018), (91,0x7f03b81c00df06b032414c099047021c0bc04e), (125,0x1ae0c9053026411c087), (126,0x7f03b81c00df064829813208e04381fc0c204e), (137,0x7c02a010007903401600aa03801a80c0052005), (156,0x7f03b81c00cf064829813208e04381fc0c204e), (157,0xfe07703801a00cf064829813208e04381fc0c204e), (158,0x8003fc1c20dc06c034019e0a0), (212,0xfe07c03c01c00d406482a013208704001fc0f207103081600a004e01b00d4052008), (213,0x4a01fc0fd07703801aa0c906082f016c0a804c821c10807f034018409c03801b80d406002e01600a4010004), (215,0x1c0c2e00f004001c80e206803301900a0030), (222,0x1fc0f806a02a010808003f01e40d005801c00d4060029), (223,0x2500d4054021c0d005401c00d4060029), (224,0x7f83d81ae0cf064826410e056), (229,0xb883e01a80a804382000f206802c00d4060029), (230,0x1fe0cf06482d813208703f81e40ee036), (231,0x7c03c01c00d806b83541a00cf06483181500a704c825811008704202000fe07903881a00c205802b014007003601a80c0052019)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35d077980ae413aa007c8066c02740e3e0f9103da8221c112a08a3022b81164089e070d07538033413ca00fb003ec0a94260e0718801ec4bb4001e0005000c823f421da04d7069c8243c08ea0441021e800741f22070b0014841b412de071f03da8221411060887044a80f8426aa135308be8023c19ba0fc509ae804040d02070f00c08084c007a0715004881c3411420a6506f7803ec053e02930036c231c0831003d8387802740e3e0f9103da8225408ae03fd04f281c340e3202a5006684c1a003b0f9108368220c112a071b07d48003623f20f988002c003c110a088304438006411da12ed000e80284000a01b5041c8003409ba028d0145809fc007a123303e4801b400fa0f7f03aa8008c1b22125706ee83bb41fa20059003d81cbc115a033103e68332c17820c2504e0803fe16a60083880481dea00fb083904768243407c20dc5021483f9c18ea0c550479823dc1fa20735039183e1c0e9e12e103a6401b6000a000d013f80064003a00a1001e848cc0516028d026e820e4036a000f0443823b425da007d07bf8008c1b22000101188017c00f600ff04e08082c178e1109010d8085c190a079303a184ce4005a041103c2829cc068e008301af80c8400d900ff800e80014036a000f041c84bb4001a028b0443801f41efe0d9100fd801ec00be00590118809fc003200a1001e848cc0002002303e480a14051a04dd04428220c11da03df08e7847440e5e07cd059380db401fe01c305a9807140ef603f1074383cb4115a01c7010f8086c042e110903c98324c1a5a133880e3c2214110608ed05e3808a4041a119501e78125405620a7e80e1c1cbc107201f504b48075c06621000807fc0db407be0159044383dfc0f92089503c280dcc19ba039502e28164c0d9200ff03bd80fc4038e0e4b00e18072e002a079280e3c0f7c0f6a0887044a824c408ba1063021c82794125202ab01e74070e0f0a037304518392c0766079302e383efa00fb001d00028003404fe00190050800f4246607c9014580a34107201b5000782214110608ed09768243407c20dc507f683f9c1fd2135f063a823cc11ee12e3079e8085c002a00510118807ec003e0bc7064381e040e7e072b0034c075c00c701c500fa400f6000a000d013f80a2c051a0019026e80074107201b50007823b425da079b07b6838d4121a03e107f68109c004607c506c88406426be06e48006c0074000a083900da80284001e07b5000c801f4001a07c904128018c03a6003d00e1825b417420c150022801a41cc2002500e58294c209a01ef0528808bc048e0f1b05a9837a4187a01c705a283bf424ae074a80e1c20e4036a01fb05ae8075200d3003d00e98018c00fa000d0412800740f920005041c806d40142000f000c825b417420c1500228315c004e01c300fc809240406130308ed8089c044a095300c58083400d20a1d000f83c4c029e0f0a80e1c1ed403e201ef07ef821d403860f0509c1843d408e101c385a980774065a08f7092b80bbc13de074f0457822940e9a037300e180ecc082e0f1080eec1ed4112a07230394802360542008b816982792007b01d30031801f4001a0825000e81f24000a083900da80284001e001909768088403de0b5300ea825b4182a0045062b800f41cc2002700458000c209a022f000f842e4011a0feb076e8440a03ab01b5005080772007b001d0002820e4036a022100f782d4c0032000f003e800340f920825001e8018c03a601d5005084bb4182a0045062b8022c048e0223065a8495c22c60f0a8045c20940f9201b500508476c044e022500458083400d20d6b08834088e16a601b500508091c2206018b012b83c3a044301d30031801f4001a0825000e81f24000a083900da80284001e001901248080c03f6130308ed808941446018b010683c2c143a0f1300e540756107201b50050807c403de0a5107ab82d4c03aa01dd81188065c23b6022501068441a03ab07b504b682e8418ae10f704798484a03a7001900318134c007a007d000682094003a07c90002820e4036a00a1000782214110608ed048680f840b5e01d300ee810ac244601d501fd828ac1fa20c85039a83c141dd601fb00e581f541fd60fcc80eec134c110a0883047680f8c07d60fc307c2823dc1fa210ee80eac0f84121a04d304428220c11da042b091184d8c07f60a2b07e84074e00c6000d003e80074000a083900da80284001e001902ca8074c03aa01cb00f782d4c03ba023101138288c242a021982f28080607fe133880eec17a40b5e04d303e480284110a08830443823b412da0c15002283fac1cc2002707788481c1f86032d06a383214094e057f04a080b8203ab05e902d780f84121a04d303e4806d4014208850441823b407d2042b091180fec07fe0a2b064280754049201fb051183f9203ab07c9041c806d4014201ef078282d4c0e820ee705e7808c41e7901d38006801f40b2a001902d78018c09a6003d000e81f24000a083900da80284001e088504418073c07d203e301f6810941f8601cb04e283fac1eae04c7011881794044d01cf81f08243409a608ed02158488c080603fb01ff828ac0f060c8505e7831e40e790063801e801f4001a0825000e81f24000a083900da80284001e0019097683db40ee6070906c884274000210150028808c4032e01fb01028083404160209000f8089c03e20a51043882d4400c60953072d8053c0f2e0e0d099c4018e107201fb00f782d4c0f220f6d001181f2409b605c901f48128c065a138a801ec01f4001a0825000e80014107201b500508003c25da003d02f58333424d6006300d4807c4260601cb00e781e0a03530263012e8269200c70825010982da4134a02490934400f600fa000d0412800740f920005041c806d40142000f097682254007a00630666849ac035201cf03a78165c186202c680e7c0f7c01420825066681f24107201b503da82254039e075301508458413ca055f01658315c1902074080e7c228c121203df041c8209424d600a106668275c036a089501518073c25e1) (ReplayFast.packedGroup 3 0xcf089501f08194423a6039101c78266c2362037301bb822341126042b06f781f5411ba119b082580f2c00ce0292801ec1c6c1f5211fc800ec003c21da071f000c8001411fa04d7048784bb408ea0d390220810f4003a028109768003c000a0019047e843b409ae0d390487811d40882043d000e81c4c0886096f038f83e4411da0895001e801f40e1e031f05b683be4054202bb038c81c5c001201770105800aa00fb0f910385800a420da0713087681c7c11fa090f04428220c110e08ed044a802740426102d038b80f7c1df2102707e28040c020200cd038a805f403c21283004881c3411420def014983a6411ba))
def a13 : List (Nat × Nat) := [(2,0x1fa0f8078032413208703c81600a0035), (6,0xfd07883a01c80e106a03301920b0056026411408804382100c000c), (14,0x1fc0fd07c032413208703c81c00d205802800d4050018), (30,0x10007e83c41920a804c821c10806002400d4050018), (49,0x17007801c40dc068028013406002d), (51,0x10007e83c41d00e106803241820b00540288140099049022810e08403f81e40e2069030812006a018), (52,0x2e00f003881a00a004f02680c005e02d), (54,0x3f81be0d6067027813a05e), (65,0x7e83b01c00d506482300c004c), (69,0x67832416e096044021c04e006), (70,0x67832416e099044021c04e006), (102,0xfe07c03c41de0cf06482d815009904382100f206102c011006e0350140090018008), (127,0x7e83801aa0c904601b40c004c), (212,0xff07c038010007f03c81bc0d006102c0140070020), (225,0xb804b02000ff07e83c01c00c105602800e206c03401800a004f02000d405200c), (229,0x1c00d603000dc032017), (231,0x3fc1fa0f807083701920c1054026412408a04001e40d004e02000dc052019), (234,0x2520ff07e83e01d80e0060826410e08003c81c40c205802800d4052020), (238,0x6482b013208702700d8058027), (256,0x7f83d81c20d7064826410e056), (268,0x1fe0e106b832413208703b81840ac019)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7c3014084c7c0e32037505b4809f4042603df0443823b4112a059102e48468c27460b6f0832806040e2605bd00d981f3c1f9e0b1c8004c003c0e3e12ed000c80014121e04d7000e800fc050208fd04768225402aa0009038b8082c04420223838780c7c16da02a1015d81c64174e0177012380634104e0f3905ba80cbc15550221800784bb41f220009038b8001c04160155038f80064000a090f026b80074007e0281047e8221411060887047682254013a021305d6842f404fa02370123810fc1a7210d70884811dc086200cd06f78226c02d60719077982e6c0642119a80b5c05dc1a66128b00c8403360e3e08a1045181c34252607148004c0554001e071f097680064000a090f026b80074007e028107c8823f4110e089501ef83be40e1e009d01098089c048e00cd021f834e406ca03f1023b810b40862016b0385800240752093d070d811f404420719083280eec1f8a0ee901e940886121e0477038f80a04042602270120809f41392017703f082f840e1a0a6f022d81c54024e0d4d008bc0de416dd0009800784bb41f22070b03e680014003208fd026b834e4086210d70123808cc121e003f0443823b4022e071907798419400120fc5010fc03b416390117821f80a0411fa04d704e4805dc0fda019101018045c154d016b821f8243c113a021f01d140336001e071f097680064000a090f026b80074007e0281077c81c3c013a021301138091c046e027d044a80f7c11da097700aa822140dba0883036082c0c0de60f91047e8221c0e26021f0385800a4019a042d008381c6406ea02a3077984cc425360009014b8060402be016b009282bac1e76018c8083c3e440e160029038981c7c05020ef9038780274042602270123808e4046e027d0476825dc110a06dd044181b04160606f304438272402ee0821040e8064402be0107015c80024052e012507524041e1f22071303e781c3c110a06dd044181b0416060abd03798221c053e02a5044482bd41ae60def057b84a64052500cd800784bb41f22001900028243c09ae071f000e800fc02aa03df077c80a040e1e009d01098089c048e0713010f81c2c005207cf011e823f411da096f081383f1401da0107058e8033400120ef307634087e0e3e0281047e8135c121e088701968110408ea042d02188080c0322018100bb817e40e310203850e805a41c750155800781c7c25da001900028243c09ae001d001f80a041f2208fd04438225407c2008f038780274042611a30113808dc02aa0717085e8082c000e043f06b38435c22120431071d8194c0cd610be80aac003c0e3e12ed000c80014121e04d7000e800fc0502089501f08023c0e1e009d01098089c0466027d047684e8c030211a307c8823f4110e097700d981c2c0052015503e6810fc1ace0f670216810c417c2070d022d811341486127f01378386c13aa049b023e80d74095a13c701988094c0fda005280aac4bb4003208ed04438003c000a090f026b81c7c003a003f01408225407c2008f03878084c013a11a309d180604044e027d04bb806cc048e0f91047e822141106071303e7807bc02aa07e907e28064c0722016900b1810b4086201f5038a82fbc0e1a08a106f780a4c117e08c7046e807ee19c2041880fac220c110e08a3063184a5c0526047d046e807a607a2094f073a40556001e12ed07c881c4c0f9e001904768221c000a090f026b81c7c003a003f01408225407c2008f03878084c013a11a309d180604044e027d04bb806cc0e16002900f48055419c20009058e80db401da106480aac10c4085a090f047e83e440e2607cf00f781c2c00520245038f80604112a03e1004781c3c09ae088504418221c0e3201f501ca80db4163a000700048266c19d2029f0444805541bde0293046381064252e047d00fcc0efc07a101f58218810b41f2207cf011e8243c01da067d01c28041c163a0ec702a683244252d01ef84428220c110e08950446822441bde0f8f04cd407a6001e12ed07c881c4c0f9e001904768221c000a090f026b81c7c003a003f01408225407c2008f03878084c013a11a309d180604044e027d04bb806cc0e160029011e823f40f6a096f09aa84d4c204e0be1066e8041c0e1a00cd0450836941d8d01b3838f83e4411fa04d7048780cb40882128707b3810c417c20ec3071d81c340cd6063706478013e1932035c801fc3e44110a0895038d80f841b8a0fed04d081c4c0e2e020b0003803c4027e0243069e83e2c011e02a3038783d7c1a09001d800781c7c25da0f91000c8001411fa04d70487823b4112a10ed000e8028c0f86000100d9816cc0b96027f00f4808b40e320211001f8178c104a004f052f81c3c04f2031f04aa8275406b501b3800784bb41f22001d000081f0c21da00190002823f409ae090f023a825bc1a72043b022081c4c0e160029003e806cc03de071700f8c082c203d01ef841283e440e1600290836800040f8610ed047e8243c110608ed044a80f7c03de070f018f80a84195202970149822d40fb6088d0450833741a020b3c80f7c20940e3e028107c8800040f8610ed04878225403a603750810833740b2600cd05928075e1a6e071480e9c20941f22000103e18028c21da071900278040c268501b3838f80a04014608ed044a80f840b5e05e102e4840840722004f01b980ddc0e1e0c6b0230401f609ae08fd0487811d408820f91069c841b4087a0883044a81c6c1fda000c800ec003c21da071f097683e4400320005047e8135c121e08ed044a8007404fe01b300f4808b40e320211001e805dc00ce007d038b8082c000e002b03898435c03a600a5004f8027406b20f39038780cbc05420f6e80e9c1c7c02ee0211011584a9404fa023704138099c221201c784ea80d7200fb071f013f823f409ae090f04428220c110e08ed044a80f7c1df2111104d98412c071e070f038a80ddc1122037902288409c06d61281015c8024408f6032d075780f240796070d0226831341cf204ae8033c06cc21da08fd026b8243c110a08830443823b400cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2810476816bc27460c1d01ad82e9403020c5303868275407ee071500ef81c6403670211068a4055607be12ed000c8003c000a090f026b81c7c003a003f0004820941f22000103e18028c050207b5044a8084c16d2131f012381c640546015504d2834dc03020de7038a84ce4089e09e50189817e202ab00a304878135c0e3e003f041283e440002) (ReplayFast.packedGroup 1 0x122c0ee4078e0ba502cf80e520443071901ba80a8407be090f0443822540302017d06f384ce407b60715024581214078e044b070d810c4072d01df818f8028c0e3e))))
def a14 : List (Nat × Nat) := [(4,0xfe07e83e019209904381e40e005802800d4050018), (14,0x7f03f41f00c904c821c0f206902c014006a028), (31,0x10007e83e01a00c906082a013208704201fc0f2068030016006a028), (39,0x10007783b01820bc05c82c015e0ad052028008002c), (51,0x7e83c41c20c906082a013208704201fc0f2071034818406a018), (62,0x7e83c41d00c906082a013208704201c00c0028), (102,0x5f81fc0ef054023c10e08003b018406e028), (131,0x7f03e01c00d806a83401980c105802b0150099044021c10807903401840b005702800d4050018), (139,0x6c035419a0c9044021c090047), (170,0x1fc0fd07c035419209904381e40e005802800dc06a028), (181,0x5802000fd07883b01c80e006802f01600a204001fc0e006102c015c0aa050), (217,0x7f03e010007f03c81b80d005e02c015c07c038), (227,0x2000c105e02c01500a003f810007e028), (233,0x3e01ac0d006482a011008704202000f2069030816006e035014009003200c), (235,0x2c00e006702a010007f0308160050020), (239,0x4001fc0fd07c03841b00d006082dc1600a804e026412408a04201e40d006102c00d4050019), (244,0x8003f41e80f306e03601aa0cc056025011a08a04201f00a800c), (247,0xe106803301920c706082c0158099043821003000c), (248,0x35010807903081600aa04d01a8090010005), (250,0x2000fd07883981c80e106e03601aa0d006783301600ac04c822010e08403e01c00a800c), (252,0x7a03cc1b80d806a82500a8053), (253,0x7f03841be0da0670278132094044021c0bc018), (257,0x10007e83c41d80e406802f01600a203801840ba04d), (271,0x179042013409202400a0030010005), (272,0xf106a832416e0a804c825410e07f030817c0ac028), (273,0x8003f41f00f107003501920c105802a0140099044021c10808003f81e40e806803081600aa05001b00d4050018), (290,0x10007e837c1b00d706a834c1a00c906303041700b005002701320950490228110019)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdef011880d740faa0293054282a241206044100138351a004b000900f1801ac0142000500078221c003208ed097682254004a0f7f096381e340f8a020b008f81d54063e0b6d03c980844252202290397808c420060c8e808fc3dfc014208ed0109808a404621003079c804a2004b000900f1801ac014200190002823f409ae090f000781ed4110a08830443823b425da089501f08371413420429021380ca423fa0d4b004782f9407c611b107e28223c053e02a301528222408320def03ea80a4c08821287023b829bc085a043101d680ec408960e1b04358047c0e9a0751036381b8c0df2074b09c381cd401d6020b0108820b404520231011e808fc008a0c5706c8837dc1f42002509504047e0142021305fb81ce40d8a06e1037b81cec0e7e074100758082c0452023f07f783594023e0fa1000383f2a00d700a1000c8001411fa04d704878003c110a08830443823b425da08950876806dc036a0a1f04ac834e4204211fd03978110c087a077b03c981b440dda070503b783dfc15c612c703c6800840f9a11f9007880844160607c501058479c000e101b01c982cb4165e12c9079c801ac02da016101b980de4063e00a9072281e14197e075480f1c0024014200190002823f409ae000f0443823b425da0fa7003c83dfc258e002303e28007403c608390695832b203c712ed000c823b4001e0005026b823f40012001d07d383be40eaa00a10963801e4112a03df04bb8243c110e01290138808c418da0227011480a0c041a020b00ae80194087e0ced01b28077e07e209e9023b810b4086203d3049d83b2a02bb0fa703aa823f409ae090f03da8221411060887047682254065a044107578057406ba0c930251811d408ee02590482824ec07ca042d06268236c20c6130d023040196110e0fa707bf81dec0f9e0059004b81f1400460ef903aa80f7c11fa04d7048782214110608ed044a81cbc106601df02218014c14260331003282c9c0d92035d01b68034c072a1381044680ae41bde029701494077e0e5e0833044383dfc0ef607cf03e2823f409ae090f04428220c11da0895023a811dc0862105b0835822d41142074300f1831c202bb0fa7047e8135c121e08ed0196811041d5e035d06498128c08ea04770069824ec07ca042d0218831341c360743024d8078c04c9012987bf81f1411fa04d7048782a1414d61003039781d0c020f032d02208323c06ba0eb9023a403de08620a90800ec243c21da01b700da8287c1a7210268004c0064000a04d704878003c25da071f000e800fc05020009007b8028c104a05e302e5827240e3203dd01ba80a8c20ca102102368379c12a609a50123817b404260d3d01ec81c3c0e2e03c7093c403de0012000f038f84bb40032000504878135c003a003f0140823f411da0895008381c5c04160129007b8088a02ab032f08cd403de25da00190007800140e3e001d00048041c02520f91038b8001c0416090f026b800fc05020885036e8220c0d820b03044382254013a021305d6842f4048610d3007b8060402ee017d038c81c5413ae03dd015182dcc1bce0137822782eca01ef0f91047e8435c087e0247011b809f4000e071f037980634032207e703f48209c1042081d00ae82c741e7200f7009283a1c1d49012987c881c5c000e020b04878135c007e0281047e82214110608ed044a80f840ca206b103338023c0e1e009d05d6842f4234613a3011b810fc21ae069b0884827d406ba04a7044d8270a020f0009000781c7c25da001900028243c09ae001d001f80a041f2208fd04428220c110e08ed044a80f7c12ee0ef903878027404260227013e808cc02aa0107021f80d9407e210d7009480dd405460ef3072184194052e042d023681a2c0cbe067f033d82ecc1bce0ec50796829ec019a09130607820d40f9a08a503868313414d203310180818a400a90129838f80a040e1e009d01098089c048e02410119809f4155e0885036e8220c0d820b03047e8243c110e08ed044a81c6402ee0c1904e4806440e1a07e903f081fb41042081d0450837bc160a0dab044d82acc058a0aeb058682ad416260ab7055c82aec162a0b11009b829ec0252039501b980de413ba07148094c1c3411fa067700ef82c3c048a01e5022b804a40e2902458487811ec085a048f058382c2403ce0b0a80efc226c11fa008504898115c17320399020f80c04119a06290171404de0e1606f300af804dc18490107897680064001e0005000e8002402aa071f04878135c007e0281077c81c3c013a021301138091c0472027d01ef823b4112a0713008381c6406ea02a3077980a5c03be018106f3808862672093502fc4077e0e3e070f01098027405020885036e8220c0d820b03037981ed4110e018d00c88303c1042081d00af81c3415d60a6506f582d6400c2009380638024a020f0713038f80a041df2070f004e8084c044e0247013e822140dba0883036082c0c0de608fd026b8221c11da017704e48041c03220827041082074065a044107578287402be0169057580d74094e0deb04ea8093c04d50155838f8243c09ae003f014083be40e1e009d01098089c04fa03df047e82214110608870476822540d0611a309d181aa4181e070d0450837bc02aa043f01b281a6c16de0a7b01b98224c0d260913067b8388a02ab06a9033381ac40d06071f047e8135c110a0883047681144019a0e9901ae8129c13aa0d568066c23b4065a0eaf05fd40026001e071f097680064000a090f026b80074007e028107c8823f4110e08ed00048028c00020155038b842f404160bab021f834e421ae02370123811dc08621109006681c3c16ea05b90741838ea019b071f014082eac04fa082507c8800040f8600a3047e8243c110a08830443823b4112a0213098f803340e320def06d581f540e160b1d0774803dc20c90155897680064001e000504878135c0e3e001d001f80024104a00a30140823f4110a088304768225407be0155038780c7c05420ca9014b8077c1392071901ba80884134a0215099c8091407b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x37701bc81e4c0f0a0def041982cac16460e4f00c180784052600530435820240152114c8012c00240142000500078221c003212ed00f1801ac004a083900b083dfc258e078d04b6809fc1e9d01618050823f409ae090f04428220c110e08ed044a80f841b8a04270194847f41a96008f01f1846c404fe0fc5032f80a7c05460889090a82d7c1456) (ReplayFast.packedGroup 1 0x2db01b700da8334c143e0959096f834e41366102108888453c0e5e044301b681dec20da))))
def a15 : List (Nat × Nat) := [(4,0x3f81fa0f8064826410e07902c014006a028), (14,0x4001fa0f106a83241600a8050026410e08403c81a4052018), (18,0x7f03f41f00c904c821c0f206002c014006a018), (50,0x9483f41e20d506603241820ac054026410e08403f81f00ec07503801800a004001c00d4052018), (53,0x1fa0f806a032413208703c81a40c005802800d4052018), (73,0x13605b01fc0ec03b01c00dc064026), (102,0x2000fd076037c1b80d506082c015a09904902280f8040), (123,0x1e20e906482d01500a5051021006a029), (131,0x4001fa0f106803241820b405802bc15a0a8051028010807002000d4058029), (143,0x7e83e01e20e006483041500a204c82100fe07903a01c00d006002c00dc06a029), (148,0x2500fd07883801920c105a02a01440a004201c00d006001c00dc06a029), (155,0xfe07c03c41de0de06c035c19e0c605b02580ec056), (170,0x7e83501820bd05a0254108035), (174,0x2fc0fe07e83d01e20d5064830416c0ad054026410e08404081fc0f80760380180080029), (176,0x3f41f00f107083501920c1054026410e08403c81c40d006002c00d4052018), (182,0x4001fa0f107403801b00d506803241820b0051026412408a044021c10807f03c81a40cc064030014006a0290120050010005), (239,0x10007e83d01e20ec07483601aa0d006683241880b005101f00e0054), (272,0xfe07c03bc1bc0d806b832416c09904381fc0f2056)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8500f081f7c1f8a0127012cc0de40729004984438135c11fa03e9021f82254121e03df0476810ac06ca04770127805b4065a028100c28084c17c200488127c220c0d0a069f01ca829ec06e6093d0489809360d2a0e228024c23f409ae0d390218810b4121e043f023b80d9407be08ed01f4810ac110a08830443805b4064e032f05f48012414f6093d04898386c1c46047d034880f4c01b3094f02564012606ca043f014080f7c121e08ed026b80fa40856018500508221c112a0679034c80e5404de0891034e80ae413d21195014d811f422120e1b0010811340e41001b8123808cc0462027d001280a0425da001904768003c000a04d7047e80024003a0ef9044a80f7c12ee090f01f4810ac030a00a103da8221c21720049036381b8c0df2074b01268093c08860441021e83a740e460251041980084150a0d350029807bc12da07df03f483f14066200a90059840cc1682019301ae810b402be08e707278292c08fa00d9059f812a4054a001b024d8095e0422026a8127c1b8c0d8e0231085c8091c07be090f04768135c07d2042b00c2823f4110a08830443822541ac20477021882a4404a200cd039182a140fd20c4500c982c0402d20203082d80c9c065e08b5044f83cfa019b03e9047e8135c11da032d00668375c06ba0637032b8239c19360bfd06a3409361df203e9047e8135c121e0887044a819ac0162016d0221811041f76072280b6c243c1ac20431071d402c6110608ed07684012604720231001280a0425da001904768003c000a04d7047e80024003a0ef9044a80f7c12ee090f01f4810ac030a00a104418221c042600490058805b408760441021e83a7404a2024d0462822fc118e032f014b8395406ba099b06708229401a6088f0152810641a2a034b05c28341c08be0303021680b8c0c5e062b00fa40936121e08fd02208225411da0ef9011880f7c12ee0887074e8094403de043d0221842e4048e0233013e8135c07d2042b00c28220c052608b504448227c114208a307ff80ae419fe07e907e28064c2066039500b4810b407960e4f01aa812a406620969091082fbc0e41016d844380f7c121e08ed026b80fa40856018500588084c0462027d0140823f4003a0ef9044a825dc0142088504418358408ee042d021882f841522024d01288093c065e035d00b6838ea04a706ab061a4094611fa07d503f283ffc1169024f84768135c11fa001d01188028421720247077c80f7c121e03e902158220c112a01ef0149822d4111208a1045183ffc134602b909dd81fa41f8a0a17049d80e5402d210768126c061407d208ed01968033406ba016d83558195c186900b18109809f40476028101f4823f409ae090f0335802f4034e127f050d819940162096f07b3812a4085a0e968024c23b409ae08fd000e808c4014210b9012380f7c121e03e90215806140f6a088504418221c112a002303e2836440f9e00490542829ac0fda0837063e8064c02c60169005c807bc0e4208a10532837bc01f6029f01498231c08320a6f0683810f4085a01f4805cc23f409ae0441006640096001200a100028003c110e001909768009402da00b907bf81e6c0f1a00010098834f40462024b80f1820e4186d013183c68082c014208fd026b8243c11da08950876806d4143e095908f3834e40e5e044303bd808f4056612c8805cc05b4004a000900028243c003212ed01f083714134200b907b684d7c096500b9897680064000a04d7047e8009407c2090f04768109c01e208950004805b41b8a023d01f18352c085200a100078221411060be5005c816cc04fe0c770156804c404620d3d0099c2da40ea1013182d9820e40f9208fd026b8243c0f6a088504418221c11da089500228315c004e056307ff827941bde00fb05f5402e625da001900028135c11fa002501f08243c11da04270078822540012016d06e2808f407c60d4b021482684001e0245005c803ce1a7a07508078c0f84110a0895018f80a841fb20ca902c58467201730be5044a8135c11fa03e1011e80284121e07b504428220c110e08ed013e8090c04620241085c803c41cc2020b00018050c027e00eb03fd8212401e6106501ca82f0c06e6037906f7810640faa0293047380cb408820a4501ae811dc063e028302dc816c40d8e06f903a981d3c26ae0cd905a380844026601310521809bc017205b70128403c604620c1503e4800041d0a0c370078820dc105a12cb03a84091617ca0895026b823f407c2023d01f181f240142090f04428220c11da02130122834f416d20e6103bb80a0c0046000103e78092c02b206e50593803d420ca039503c580de41551024b83e48305414d6072b093a81cfa048b0895026b823f4047a00a1048782214110608870476809f404860231085c803b41cc2020b0001804fc01d600f3083280e541786037306f7810640faa0293047380cb40882035d023b80a0c0b62127e8076c08c4045e07c9000083a14186e00f50076803c4193a106503c5408f6121e0959096f80876087a11f880b6c0024004a07c9005080014121e000f04438006425da0fa707bf81e6c0046000100b68088c002a083902e5809fc186e0231059382e340b7e106503c9400561f4e088707bf8088c0002002301ef81f24014208fd026b8243c110a088304768225403c60231069e82c9c06da001503aa80c7c05420ca9014b808f4043a02150108808940f26020d083282e242672059f05d2408f6014208fd026b8089c0452028306628083416ea0c8f050680cc40e5e03e5070480f4c0886091708ca40056110e0fa707bf80004004600a100f181f2404460b270118834f418da0159047e8135c04260b69008f808340029022383ea81f340f9e077b00efc39a42011001581ef83e9c121e088701b68005401da077b021f8077c19d90015844a84194072a079301b980de4002a0bcd03c24078e1efe08fd026b823b4182a1003039783ce4065a012900c1c2dd40ea9016d844383e9c1efe002301ef823f409ae090f04428220c112a10ed00d8806b402d9) (ReplayFast.packedGroup 2 0xa104428220c110e0895000d831b4044e021501088084c0ea60375015183bcc24a6040101ec828ac077603c700b68393c085a0396800dc4bb4003208ed00078001409ae08fd0004800741df2002501ef8243c07d2042b00c280284110a088304438225404fa0231011b809040036043f01b2811dc049e016d019380cbc065a0be9002481c8c0e9e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe99077f822d4114207208024c199c0d6208fd026b8324c06ba06af032a809aa00370025014084bb4003208ed00078001409ae08fd0004800741df203df048780fa40856) (ReplayFast.packedGroup 0 0x93027d0140823f4110602130607801240662))))
def a16 : List (Nat × Nat) := [(10,0x3f41f00f106a83241820a804c821c10807f03c81c00d006002c00d4052019), (13,0x3f81fa0f8070835419209904381fc0f207002c014006a018), (18,0x3f81fa0f8064826410e07903001600a0035), (36,0x17909603f81fa0f107603841aa0d006603041580a0044021c10807f03c81c40c205e02680dc06a029), (88,0xfd06a83401980c105e82c01320880438210082018), (92,0x7e83c41be0dc06a830415a09904902280f8040), (102,0x1fc0fd07883bc1d80e9070837c1aa0c105b02b414809904902280c2040), (108,0x8003f41e80f307603701a607c), (118,0xbc83501a00c9054026410e08403c81a009a03701a80a4032005), (120,0x2000fd07083741920c105b82c0132087042018006a019), (121,0x2f00f806a02d80fe07903400d806a019), (152,0x7e83c41c00d4064830415009904201e40d206001a80a4032014), (153,0x5e01f00d405b02000fe07903401600a8019), (182,0x8003f41e20ec07083701920bc05802880f8070), (193,0x10007003041780b00500180080036), (239,0x7e83c41aa0cd064823009802c), (241,0x12807e83c41c00c906082a014409904201c00d006001c00d4052019), (270,0x3f41e20ed06a033018a084), (273,0x7e83c41c00d5064818001a005), (286,0x10007e83c41b00d4066032416008804201e40d2029), (290,0xfe07e83e01e20e106f83741a80cc064830415009c04c821c10807f03c81c00b805801b80d4052019), (293,0x12807e83c41c00c906082a014409904201a00c003801a80a4032005), (294,0xfd07503841b40ce06582280fa061), (295,0x3f41de0ec070837c1b80d806803341920c4044021c0fa061), (296,0x9403f41e20d006082d81500a4050022010e06801c00d405200d), (297,0x5f81fc0fd07783840fe07d03b01840bc03e), (299,0x17e07f02000fe07a03c81780ae03e), (300,0x6c03401920c4044021c090047)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89501ef825dc003600a10487822141106088701098096c04c2042d0218811b4152200c7013180d7401a6026500c8806ac04cf016906494099602ee017d04eb817e40766078280d5c084c0032032d0004820e4001e12ed04768001409ae08fd000e808c41b22027d001280a041df2001b005082694181e0d15013581fa403a2063900d54098e0882032d026b819bc1e460633029b8324a04c302130002811040032032d0004820e4004a0281000d80f7c014208fd026b8243c001e08ed09768225408f601e505338324c04c2035d00698345412aa026d00be81a2413ae03908130c20e40502090f04438197c27260e530941840841c25025b814080604134a019104138287402d200b880e2c0094050212ed000c823b4001e0005026b823f40012001d077c80f7c0142090f044382254038a02270112808540422021303a980dd405460ef301ec80eec078e03c301cb810b408620e4f070d811dc1276119480e2c0094050212ed000c823b4001e0005026b823f40012001d077c8006c07be00a10487808c404720247085c800dc009601c5039182a140fd20fc500fdc2724204e07530216817e2038b12ed000780024004a001b000c83be411da0005026b823f4003a0231011c8091c014210b9001b8012c04660281044a80f7c12ee090f03da822141106088701098071408860e9d0128807ec085a04690063837bc05260e99040480a5c1de602b9044880a941ae6025b01ae8034c1bfe025d00c6806440fd207ed040e8057c150a0d91085a4097602ee017d066881e0a04b7028100508209c1f7609c90396407ee0426028104768135c11fa001d077c80284121e088504418221c12de102707e282a141f0e0fff022b8116c1bde0729074c805f4250601f781ae8034c1a2901c589768003c00120025000d800641df208ed00028135c11fa001d0118808e4048e00a1085c800dc00960281044a80f7c12ee090f04428220c110e04750216810c4244e02510063837bc05260e99082d80a5c04060cc107798265c1e1500c7801280a0425da001904768003c000a04d7047e80024003a0ef9000d80f7c014208a307ff81fa4139205f909e94018611fa04d70443836dc016202028025c0a04014207b5044a80604031a019103f481fb41042081d00af82a1418ae0f8706c882e84216a0723063e8228400c200c70109803ec270209e50042400de004a028109768006411da000f00028135c11fa0009000e83be4112a03df04bb8006c0142090f044380cb408820475023b810b408620a9101018364c03160db700c881fa4191e035d00c0805dc150a0ccf064d817e4211d001b81ef80094001200190002823f409ae090f00078221411060887047684bb407d2042b000d81f24104a05e302d7817a40b9205db005c8012c038a003703bf83db40e6607d300118000410660c1505938283c00a2036d03ed841941bde079700fac3a641452012785ba81d62006f12ed000c8003c000a000900128006c0bc605e902e48176c1106088501f480f7c121e08ed026b810ac0b5e00b9047e8012c038a07c900508221c112a0281001b8049c044e0b8d01128085403ea044300fb80dd4054603d9081080eec085a0e4e80fbc23b41e16072d03bc81d4c00b212c280fac083411fa04d704878358408ee016d08ca8337c085a032f074c8245412760be907a484eea038b03e901ef823f409ae090f04428220c110e08ed044a843b412b209b308a780ddc1bde118b00c4c393c0faa047d00f44049e07d203df047e8135c121e088504418221c11da089505b48374421da09590106826cc229e037706f78462c1c9e10550066c253c07a1003781408135c11fa03df0487823b407d2042b002582094030a0247001b8064a009705c902f180fa407be090f044182254087e036502ea82dbc08ee0a7b01b98174c127a0e5c801bc09040462027d04418221407d203df0487823b409ae042b02f4816bc0172082503e480614014208fd001b8012c182a10b9039180c7c25960b750629805ec1c1607d904b54012e1106088501f480f7c121e08ed026b810ac0bd205af005c817240bc608fd044a843b423a6004b08108453c2316021105e4832ca006f0231013e80a041106088501f480f7c121e08ed026b810ac0bd205af005c816440bc607c900c28028411fa0887044a8084c0b2a0037074e8012c1f0e025107ff837bc1d32035d02cd8290c04d6096f02f3810b41ce1004b81408220c110a03e901ef8243c11da04d70215817a40b5e00b902e48061411fa0887044a843b419a6114f02f0837bc04ce0e9902cd80d72006f00a104878220c110e095900b683e1c1d320bb0800dc0094001200a1000c8001411fa04d70007823b425da0ef9000e8006c1eda101903ac84e24006e083901458012614620d90801bc006c20320019077c81d6427120009097683db40f8a08ed00078001409ae08fd000e8225407be097700128243c07d2042b00c280284110a08830443800dc04620a750113808a4051e018901068082c01720733041981f34141e07db06f780124087e0ced01b2827a408ee042d021880f4c1b120eca8024c0f7c121e03e902158220c112a1027082a80a4c085a0431048a822fc052e01f500fd400de1eda07c501ef8243c11da04d701f4810ac014208fd076b82a140e6604410943811dc08620a9100664006e00320ef901ef80094001200a100028243c001e08ed09768006c0d060037065681ab404220213087e81d4a006f0883044280fa407be090f04768135c085606b10333802e40d060281077c80614014208fd044a809f4046e0241001b810fc06ca069b082582dbc20ca0a7b023680dcc111a0893044880de40d260913015c8388c0832054f04a1824fc11ce0c9308ca80c1c2212128900108303c0e410037841c8028411da04d7047e8007404620ba104b6809241106088501f480f7c121e042b03588199c01720683014083be4030a07b5044a842e408a20049036381b8c0e96072305a180084038a004b0693807dc0c0200368024c08cc0091) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x181047382844031901ab8004820e4004a028109768006411da000f00028135c11fa001d077c8006c07be090f04428220c110e047b00f28299c192601ab01ae8270c120a101301a2825540442075280d5c20e4121e0887032f84e4c204207528069c001408820019019680924048e0231013e80094050212ed04768003c09ae08fd0004800741df2) (ReplayFast.packedGroup 1 0xb4c1d2c0dc60afd071582c040f4e0af903d282b1415e201ab0216810c408da0a91013180d7403ca00c7013280634032207e9050e805a4150a0221829b8129a03cb))))
def a17 : List (Nat × Nat) := [(13,0x7f03f41f00e106a832413208703c81600a0035), (27,0x2c012807f03f41f00d506482b413208703f81e40e0058028013406a018), (36,0x7c02a010007903b01a00b003801a80c0052005), (37,0x2c013609403f81c00df06482d81580a804c821c10807f03c81a00c2058028013406a029), (48,0x2c00fd07883b01c80e006a83401980c104c822010e08403c81c00c20580280134082018), (99,0x5802500fe07e83e01cc0de06a8324148099047821c0fe07902c014006a018), (102,0x7d83d01e60dc06c0354128054), (105,0x2f20fe07e83e01aa0c9056826410e07f03c81c40b005002680dc06a018), (147,0x10007f03041780b005001f8080036), (180,0x5f82e016009404001fc0fd07c03c41d80e006c03541a00c906082f016c0b405802b41500a20500270132092045021c10808003f81e40e206803081600a004d01c00d806a0290110060014004), (196,0x10007e83c41da0e606e03601aa0cc056028812808d04502100f8054), (226,0x3f81fa0f806a833019209904381fc0f207002c014006a018), (250,0x4602000fe06603041600ac050023411408403f01840b005702000a4032014), (251,0x2000fe07c03041780b005002000fe07903b01b80d005e02c0100070037), (253,0xfe07c03c41c00de06c03541a00cc06482d81600ac050026410e08404001fc0f206803081600a004801c00d8040018), (272,0x8003f41d80e607203701780ad05202880f802c), (302,0x7703581a00c604701fc0c205f), (306,0x7f03e01dc0e606f03601a00c905b026411c08703f81e40c205f), (307,0x10007e83e81d80d505e01840ba04d)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x227072d8363c029e0395014881e5c0b9a0e068124c002401420025001b820940f9212ed007383db40002001904438003c000a015900fa80144003e02a501188322c032e001b026b823b4112a032d022083abc049208390145842740316020d06464092609ae0c93047e8243c0f6a088504418221c08ea04770216810c412760e1b071d812641e460c4d05ba8365c20c609e480fac3db411fa04d7047683b5c182a0127879c81ccc0096032d0093405661eda000103e480f7c11fa04d70487822141106088704768225421da01b700da8287c12b212df069c83814229e036d083681e5c1bde0fb50663807d201cf0037000d80094001200a1000c8001411fa04d7000782214110608ed097680a04020e015905c6831b416d20227011280854041a00e30196811041d5e02490649816cc16ea035d03a98270c267100e3810a80a04104a03df0050823f409ae090f04428220c11da0895012d8039c032e0953069b8062c0302025f04eb828742672072d03a984f4c1066031f01508228c076e08b5065481f5401c6029705044038e041a04a308ca80cbc066200e3048c82fe204b7028103e480f7c01420885044182254182a0f0b039180dd405461339018f849e4186203d900c080a5c19fe09110621828341f8d024981ef823f409ae090f04428220c110e08ed0196811041d5e0c93023a811dc0946093b0216810c407ca0e1b01aa8253c053e021b094f81d4a0437037501ec405660032000f000280024004a001b001b8041c0502082501ef8028411fa04d704878221411060887047684bb4112a10ed00db806d4143e09590653801841a72114f0810810f406ee089106f78386c0faa0e9901498238c052e02bd018f805641ba212a680acc11f4041600cd08bb4041e0502082503e480f7c014204d704878221c112a023101238254c155a0d3700c58060413ae0a1d003083054022a032d02208041c107205cb02f780114072a039106498009c1256042d029b404560f6a0895078581ca405460f7504f28115c1f0e0cff07314041e143a03df047e8135c121e0887044a80cb40882047502188080c1c7610b902e782dba00c310ed00db826ca006f03df001280024014200190002823f409ae090f00078221c11da12ed044a825dc1df2001d001b840640eb2004b01188041c05160025000c823b4000a090f00048028425da000f026b823f4003a0037080c83be40eb20887044a80f7c12ee004b01188041c050e0159002c8065c1eda07c500118006c110a0883003081ccc106607cd0845807ec1bde021b044d810fc19da036501f882dbc21fe042d0218838ec06e6089101bc8363c0f2e033101a681e2405720085010b825a405360229065f82c9c232a02bf008a8389c14f5021b87b681ccc0f9a0059009081f14004603df04878220c110e089503bf8409c23ba042d021880a4c20b608e3014b8393c210e047d0066407ee07be08950444822340572039500e2c0a6c2111010781ef8089c1446021b087e81e5a00c303df0487823b4112a006109e882dba00c304d7047e8243c088204750218810b408ee032d047683abc1df20759000e81ed4110a08830443822540efe0061010180d74020e0287071d8324c07ca0905049d8313411b60d97083184c32020f022705118064404360797005cc396c2671004b87b681f14004600a1047e8135c121e0ed7002282a1414d6083903998041c0e8d003789768006411da000f00028135c11fa0009000e83be407be002500508243c0f6a088504418221c112a0281005c810fc06ca03f1001b831b414a602270112808440426020d08ca81d4c094603d305c480dd41c861065019880cb407760a2b0216810c41f8a072305c58386c150a10630226824fc00b20477077f80ea2006f00b901b280014087e0025014084bb4003208ed00078135c11fa0009000e83be4003603df00508243c110a08830443808c4048e0037041c8012c018e0fc5033d8315c1f0e0e8702ff8228402be00fb0069c27241e1500c781408221411060887044a84194072a0373044684f4c1bde089b00af4012e006e00b901f880014087e00d30797400de048e0231005c80d94000a043f001280a0425da001904768003c09ae08fd0004800741df2001b01ef80284121e088504418221c112a0d390216800dc00960e8700af82724031a0d3704eb8060416de05f907e283c2a00970037000780024112a001901ef823b412ee12ed04438001411fa04d7005c834e408620a9102168091c04720231001280a04003a0ef9000d80284121e088504418012c018e0def044d80e8402be09c9069b817e413ae01ab81db81e0a02bf00a103f481fb41042081d05428364417420df1036181b7c17fd00378123808c4017203f10002810fc006e0f2e805cc0094050212ed000c823b4001e0005026b823f40012001d077c80f7c0142090f04428220c112a01c500af8476c195a0225010a808440426020d03a981d3406ea02a3077984ce407b203c701e184194072e0fc5032f811bc017204a30391805a606620ed880afc0714004a028109768006411da000f00028135c11fa0009000e83be4003603df00508243c046202390123842e401a6004b00af81c8c00420a85054481fa403f5015f89768003c00120025000d800641df208ed00028135c11fa001d0118808e4048e00a1085c8071401a6004b041c82e841b220281044a80f7c12ee090f03da82214110608870109806ac204e042d02368489c04a200c706f7809940526018d00c882024052e07e9040e8057c05720a8500b440796054a0d7280d5c084c107200a104768135c11fa001d05d08364421720281077c80f7c121e07b504428220c110e089507e282a241e7a0c5705428009c114202cf0128837bc01f60293039682024052e0ccd053e80ae4103a015f00b4c0a941ae610b48069c00241072000f005084bb4003208ed00028135c11fa001d011882e841b2202490123809f4004a0281077c8225407be0977000d8243c110a0883044380cb408820eaf006981b1c02d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x36d0570836340f52088503788220c0daa0b03038481dcc07be090f04438110c087e0e0903bf80a4c015200b3036484774118e08e3014b8391420ca0d7f064881e5c026a0e1e812dc3db40e6607cd0507801ec07be08fd026b8243c08ea04770216810c41b120e1b0835811f407e209e902518253c06620ccb01e94053e054a03df03da8225412a6) (ReplayFast.packedGroup 1 0x54c08c4032e001f0645809240e66083303e68283c164e07db040a80db41bde014f014783ce40152028b012d402a61eda0023039981f34164e))))
def a18 : List (Nat × Nat) := [(27,0x7f03f41f00d5064826410e07902c014006a018), (37,0x12807f03f41e20c906082d01500a205002100fc07903400dc06a029), (48,0xd5068032418c0a804401e40d2029), (84,0x25211807f03f41f00f107003541a00c906082c01500a204c824811408704201f80f206803081600a003801a80a404802000c8050010005), (92,0x1fc0f606b832413208703f01840be056), (99,0xb004a01c00d806803341920c406082c01580a804c821c10807f03c81a00c2058028012006a029), (105,0x12807c03801ac0ac05402000fe07903401840b005001c00d4040008), (113,0xfd07883801aa0c906082b015009904382100fe07c03c81dc0ea06803081600ac05001b00d4052019), (115,0x7f03f41f00d5064826410e07f03c81600a0035), (131,0x2f20fd07883801aa0c906082a013208703f81e40c205802800d4052019), (138,0x9403c41bc0c905602a0132087034015809c03801a80b0052008), (147,0x9404001fc0fd07883241820b0054028814009904201f80f206802000d4058029), (172,0x1fc0fd07883541920c1054026410e08403f01e40d206102c00d4052019), (175,0x2500ac054028813809204502100f206803080d4052021), (180,0xfd06082f41580a803881a009a03801a80b4052008), (213,0x6f03581a00ca06302380ac04e), (226,0x4a41aa0c9062826412a0840120030010005), (242,0x4d816c09904b821c0fe07601d80e006e035), (250,0x9403f81fa0f106483041500a204c82100fc07903400d4052019), (253,0x4a41aa0d0064828013208f043821009002400c0030010005), (269,0x7b03601ae0d2064825810e056)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a105ba80aec1d06064b0239809220233089509768006411da000f00028243c09ae08fd000480094006e001b0140802cc0462000b00ac8039c04c6020b008c805ac087e0839012380284110a08830443806441e720165069b8063403160c3d08268275c02fe0a1d00b38129c094609f504a38226c090213bd0496810c4251e039280b2c0284110a0883044381fa402ca015e80c8c225425da001904768003c000a090f026b823f400120025001b8006c050200b301188002c02b200e701318082c0232016b0123808dc047600a103378198c1d06064b085581cb42462075280b5c20e40142088504418221c199a139303f48057c16ea016587c38226c17610119821f823f409ae090f047680f840ca2066701f58046406b900e780078002400360037000c80094050200b301188002c04c602470050800142172016300c88056400320009000d800940502003700598002c000a08fd048784bb40d0600e7021e8468201cf002500ac80014003208fd04768135c0cce035d032a8225407c2008f03288003c0012001b001b80a040166023100058098c014210b900b1820e404160247011f809f4121e0885044184bb401ce011901f180fb423620c4d01518423c0e5a0a2703a940566001e0009000d800dc003200250140802cc0462000b01318091c01420005047e8135c121e0887047684bb402b2043f069c811dc0862016500b5806fc1e72035d09138099416ea07e9012f4099603160c3d0945406fe087e08270741830f41c750165847e8135c1a720431021f80284121e088504418221c11da089501f080fac011e042b071d806140ca6016500c98489c0fd2015f07ff8226c1bdd015980078002400360037000c80094050200b301188002c04c6024700508001425da10b900ac8058c032301bf0826806440fd2018100be82a1402290263873081cac04c3083306c8408461ca610c680dfc091c046202810050805dc1392019103f68058c037d01598118802842172023f013e80a0411fa04d70487823b4112a03e10047805641e72035d00548084403ea09550130811d426a6021d01cb40986112a03e10047823f4121e08870476810c4244e11f90128807bc072a0fc5012fc3e1c1e160fff017e803ea0423089501f08023c217208fd04878221c11da096f07b3810c4244e11f90128807bc072a0fc5054281cac01d60f7c80fac1164253901598123808c40502090f032d8209c218e016306e78285c02ee09d701c880e540862102a8059c0284112a0a530113808440426078b05b681d42001700190196800dc004a0281000d8002401420005047e8243c001e08ed097682254046202470059820e412da0e6101058056403ea0dab044e82224113e08a104518002c07ba13d303f482a1404b700450129c009c13dd000b847e8135c110a08ed004780ae4056e000b019080a741a1a08c5012480d740152034a8124c19bc0cc609f480fac4bb40032000500128006c016600090007800dc046200a1041c825b41cc2020b00ac8091c0882032d0140823f409ae090f0476842e421420163082683ce416ea019103f4805dc02fa0a8500228315c13ae002707ff80bbc1132119b077981e0c03c3108f022b8097202b304410196823f409ae090f04768225407c2068303288199c06ba011908d882244029f039101ca810c4267d01198358810ac094e04a3035782414122a0fa5060d4039e0d62068301f080a04121e08950108805dc12aa019301358079c0fce06af008c8129c0cea11b28059c08c4000a0441000c80cb4006e001b001280024014208fd026b8243c001e0887047684bb4112a0475023b810c4016600e7050e8080c1c7610b900b2836ac1cc208a106c8804d6105a073e8073c00140862042d0123808c4088200190196800dc004a028100048028411fa04d700078221c11da12ed00c5806441b260db703f48060402ee0f39064782dd406ba0a85066782a441932108f006dc0f740bf100b3826b823f4121e0441023a810c408ee023101968028411060887044a80f84011e00db00598039c23f203eb044e838ec0ca6063705488325201cf04d7047e8243c08820475021880cb4110e08950073804d40546106508d881a141c750135844a80f84011e08fd04768135c065a035d00548243c088204750218811dc0472027d00508221c0ea60213009a810ac1c7601850129404d6112a03e1004781d4c110a0883047680f8c07da11b1062680a94170a07408073c0f840882032d047e8135c121e0887044a819ac0cb611b300b64036e08820887050e8080c1c7610b90329818dc152209ee8059c05dc048e0231013e81104065a02810050823f409ae08ed00c98373c0fd20f3901ae82a14152200a906a3825540c5a0da0801bc00940502001b000480064000a08fd026b8243c001e088504418221c11da12ed044a843b4036e01b506698287c12b20d390810810f4047a11f901f080e4c06e6088d06f783a64006e0825015984f4c06b20363013c816c401b60955096281e2a006f0895097680014003204d7047e80024003601b50007843b41a72023d01f08243c036e0959021e847e40726037308108220c143e08850443822341bde07d50149822fc118e042302948329c1c2e0515046e8138c11c608c5074c8224409ca0893027580ddc1c9e037902878147c088605350289814c419a6002501408028409da08ed027380aec0642031f027e83a7409d20037005981e2c1b8e0bca8059c14040a4a05050288814640a5a0517027a80a040a3a00a10281815240a96053f0290836cc04220177029d808ac040e020d0105845dc0a8a053903a881cac0f02049b04a88253c252a01e100488150409f6051b028480d740a660461027b8138405f604f0801bc0de406e60281047e809f40482024709e980eac0fc2035d005480d2c006e045b067c8275a01530341001d400de05020955022d80d2a0037002500048028400320005047e8243c001e088504418221c25da001b001b81f24104a00e707b68008c0002015900fa801440151) (ReplayFast.packedGroup 2 0x99b004780ad40856088f014f80a94069a018505f4810642026019304078084c02ce0b8506b9803441a2a01f507b380744051100d18068802241066002106378289a023300a104418225421720e9907cf8413201cf000f00048006c006e0019001280a040166023100058098c041602470002823f409ae090f047684bb4112a0159007380464063e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x250140800dc003600b301188002c04c600e7019580cbc2336088704418221402be0119021f83bcc01420331078180c9c04160247011c808dc09ae07b5044a80f8407d6) (ReplayFast.packedGroup 0 0x718421801c201a3000509768006411da000f0487823f40012))))
def a19 : List (Nat × Nat) := [(5,0x2f20fe07e83e01920ad04c821c0fe07902c014006a018), (13,0x3f81fa0f806a832413208703c81600a0035), (27,0x7f03f41f00c904c821c0fe07903481600a0035), (56,0x13405a01d007803b01c00d4056024), (84,0xc105f82d80fe03f), (89,0x2f00f806a032418209904001fc0f206802c00d4052018), (104,0xfe07e83e01c20c904c821c0fe07902c014006a018), (109,0x7f03e01cc0de06b832416c09904381fc0f2056), (115,0xfe07e83e01920bc04c821c0fe07902c014006a018), (140,0x12807c03401980c905e82c01580a8050026412808704202000f206803081600aa05001a80a4040018), (154,0xd40570150062029), (167,0x7e83c41c20dd06c03501a00c90630220108048), (223,0x5802000fd07883901c00d006682f01600a204001e40e006102c01540a0041), (240,0xf106b034019e0c605b02380fe06102f8158052027), (250,0x7883bc0fe06f), (264,0x4a01f00e006a02a010808003c81a00c20580280134082035), (297,0xfd06682f01600ad01a80b0052025), (301,0x2500fd06682f01600ad05401a007003501800b0052008), (304,0x9402a00f206801a80b4052005), (305,0x2500d405602a010e079034015006a029), (306,0x5802000fd07883b01c80e006802f01600a204001e40e006102c01540a0020)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb00038002400320005047e8135c121e000f047680f7c1df20065014080094190a035d067f81314096e04bd01a383ac4085611770112808c4046a0f8703ef81fa4035209c9099c81d04211e005c8032c01ac0142000b00038002400320005047e8003c110e08ed097683e9c00f20f7f039781f14150a129101188081c044e0cad0141848941d8200648035c002c000e0009000c8001411fa04d704878003c11da12ed07c8800fc0e160281003581c5c0156035d04de8130c014a107f021f8424c0d6e04768055c082c0502009f03368193c24ca11c9005584aea00d7000f097683e440016070b03e6800a40032000504878135c000e003f01408002411fa0887047683be40e1e009d01098089c04660025064280d741a0204c3025b83ac4006e068d035b83b0420f5003784878221c08ee096f0221810b400a600b5075940096000e000900028006425da066d0330819cc215e10a88005c002400320005047e8135c121e08ed019681104001605f102dd8034408ed000b800480014110e001904768243c065a00e7075e810c408820007047e8135c001e0883097680094006e02810005802cc04620247003580d7409860fb7041c81adc0d660d910760841e41f39006b8140823f409ae066d0413819c404ca10c68005c4bb40032000f000280024000e0025001b80284110e08ed048780cb401ce0ebd02188110411fa04d7044a80f7c12ee0c9305488002a006f00a10443823b4121e032d007383af411fa04d7001b8019c06ba04c307db820e402c2027f035b818ec1efe11af084e4019e09ae066108fe847aa006f08ed048780cb401ce0ebd092b8110409ae0fa7064981d540d6e0207008f40096000a001904768243c0012032d0073810c424ae044100038135c001e08870976800fc0e1e0281004e8084c044e0247001281c5c217a0037033881adc212500378140823f409ae0477026180d740cda01be8012c006400121257000781c3c013a12ed00028243c09ae0007001f83e44110e08ed01968039c1d7a04310220823f4112a03df04bb8324c1d86000b835a81a3c0ce610c1031e827ba000f0009000c8001411fa04d704878003c110608ed09768225421da000700db806d419a60a1f069c8130c001605bb01ae828841d3202b3000dc269c1169000b800c8001409ae090f00038287c001212b5067f823f412b2043d06698130c001e10ed00da8391c1a7201b700d6806c40142088504418221c11da12ed044a8007400d6002508fc80e4c111a0def074c80d742072102e8003c003c21da0009000c8001411fa04d704878221c11da12ed044a83e4400160281000380cb4003600a302f8816ec0ba205f302f5834e408ea122508118127c2049001b800784bb41f220019000380cb40e160029019880cbc065600050004843b400160281047e8135c121e08ed044a8006c0e2e119b010583bcc0e320177001b8019c0ce20eed086c802740e1d0037838b8082c00160281047e8135c121e08850441823b41a7204750076819842175001b87c881c2c0f9a090f002281a3408ea0a83001b8110c1a020dc88003c4bb40032000f00028002421da000b014083e4411fa04d70487823b4112a00d308108039c0e16002903e68001c03a605bb079a4001e11da090f08768039c001600d3081081c6402ee028107c8823f409ae001b038b8082c000e00ed0033819c40d6e002b084981c4a01db0f91038b8001c11fa04d70487834e408ea0713021e845f4005500e7847e8135c0882103b023d819c401a1001b84878006c008900d3847e8135c121e0661066a803460986035c8022c412c204d00378487834e41c8e0a83081381c540e1a010106b14009600120005000c84bb40d66068708c04006e0882103b023d81adc1d9d000b847e8243c110a0883047681c6c00fa03e1033883f9a001300190002823f409ae090f00078221c11da12ed044a8002401420025000d8002c1eda0791001181f14000e020b080f81dfc087e095900098051c0462007b0529808a42212028b014780a1c19da0b75021881d641c760217050e81e5c027e03dd01ba80da4004f00ef01ca4004e1eda07c50050823f409ae08ed076b82a14024d000b800d8009400120019097680a04006e000b006880cac065e119b0009808c41a7a0ba905b481e2c24f207508009c4bb4003200d101958006c065e119b019880114004a000b0412800240f920037014080284000a090f000782214110608ed044a8305404c606df03618082c00060d3d0781808bc046e0afd000f82f5c160202a500138004c063e127906598034a00270003060a81bd4104a08870391809440026098506f84034600160037001280a0400360009005080064000a08fd026b823b401a2023100cb834f41752022705b481e2c042a075101ee80a8c24e205af05ba40346008a0025000582094001207c9001b80a04003600a100028003c110a0883044380064182a02630001834f4045e0247000f8034413920953069b80604022900d1860a820940f9200a1047e8135c121e08ed044a80f840bc605af02f48262c16ea035d015883e1c0e460ce9019980cf40e5a0b5f0215805b407fa12848022c002c006e002501408006c001200a1000c8001409ae032d022080114046201970636834f417520227011281e2c042a020d01ee80a8c2672127102128128a008b0019019680024001607c9001b8006c004a00a10002823f409ae090f0007822141106088709768305401a200e7085c827bc004e0045041c820dc1a720f39007b4039e104a028104768413404220e6105ba81d4401da0b688068c1104065a08fd026b8243c11da05e302d7817a40b220475023b80d7402da043101f180fb415220c4d06a3815fc12060d868005c00dc004a0281000d800240142000f03da8221411060887000c823b425da00b30118808cc046e024700058098c041600e7019580cbc0662119b00af83c0c1de600d105568063403160703039683c2c0eda06cf0375805cc02fe01670419800840fca0a4b002ac01c400a9) (ReplayFast.packedGroup 2 0x12ed000c801ac00ca0007000280024001600b50140802cc046204d7047e80284048e0263006883bb411da0c8507c383f140d6611988068c0a0411fa04d70443819b40ce606710729836dc244a10b9050e810fc094d00b58050823f409ae090f0443823b400ce0eed01ae81314144a00a583aa83dfc0f1a072f010981f14041612908032c01ac0142))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7000480064000a08fd026b8003c11da12ed00358028400ca00b50140802cc046202470131803441dda0c8501ae83e1c096e07e9006984144187a0ec1085c4034e001e) (ReplayFast.packedGroup 0 0x960032000504878135c000e003f07c880024004a00ab038b401960016))))
def a20 : List (Nat × Nat) := [(3,0x3f41f00c904c821c0fe07903481600a0035), (4,0x1fc0fd07c032413208703c81600a0035), (5,0x3f41f00c9056826410e07f03c81600a0035), (9,0x4a01fc0fd07883241820a8051026410807e03c81a006a029), (13,0x1d00d806803241600a0046022010e048), (18,0x7e83e01920a804c821c10807f03c81600a004101a80b4050018), (19,0xd8068032418c0c4044015408a005), (27,0x4b02000ff07e83c41dc0dc06a83241780b0056021c0e003501800b404800c), (34,0x7403541a00c905802b01400990438210090018), (42,0x13409602d015807401e00ec07003501800b404800c), (50,0x7e83e01920bc04c821c0fe07902c014006a018), (51,0x1fe0fd07c03c41a80c9060826410e08403f81e40c005802080e006a018), (82,0x7c03801a80b605602a014408403f81e40d006002c00e006a029)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd3901f0808f20053088700028006411fa000909768001c23da05b30059848940b72059f000581f24014604d704878003c110a0883047682254007e00290052806e40862126f0737811f420aa08b50450802d408d200c7025480cbc06ae034f091483a2c242d00c7847e8135c110e0eb10791848a4032e0f86805ac23f409ae0887075b8324a014b08fd044384894007e04d704878221411060895069c8397c229e047d082a837ba0053083702d98208c0b72059f03e48028c09ae090f044383e9c1efe0023000080b7403c60faf027f80096257207428005c0024003212ed0003847b401460005047e8135c121e000f04428220c1f22000103e18002c1dda070f001282094014a07170105800a40b96028b096681c6407ba03750151808b420ca09f705d5841fc06d205d90900400a6001e00a5038b8082c0012001909768001c23da0883044280014121e08fd000580094104a04d7077681c3c1e720f9103e180004014608870476802cc016a09e7021883b0c24de0927006881c2c005207cd080f81c4c1f2a043f095c81c341a0200c68068c221c11fa00b3044182214121e002504128135c1dda070f04768481c1f2207c303da82254065a044106478340c190a02ad038a81c341d4e0a610452803ec0522071901bc84d2a016b08fd026b834e4217604748052c0024003212ed0003847b411060885000780014121e08fd000580094104a04d7077681c3c1f2207c300008028c112a03df0052802d40b96028b02f7842c4263e071901ba80a8c2042106504fb811bc078a03c10256402d6001e12ed07c880064000a00090003847b4001600530385800a4014a088304428243c11fa0025041281f0c000200a3026b8221c112a12250068802d4087e03f10846846540c3a0c8a805ac3e440e1607cd047e8135c110608ed082b83a64016a0d0109bc40346110e0005000c823f4001200b309128003c25da0f910003847b400160053038581f34005200a5044182214121e002504128135c1dda070f079c81f0c000200a303da823b4112a0c8501ae826f40e1a0d01075880ab422ee0ea704f281c54018f07d9059982cc416720195000f402ce121e092302168397a00cb03df047e8135c121e088701f4802ac0bd2006500b6810b41d650053847e8135c121e0887047680cb40882005301ae83bdc085a0431075e83ac40bde0cf309374029607be0009000c84bb4000e11ed044182214001e00050487823f40016002504128135c1dda070f07c881f0c0002089508768014c0e16002903e68029403da022d00e9402961f22090f069c8391c15060713038a81c340fb20d9f00818019e01ea038e8032c23f409ae08ed01f4802ac0bc6042b01ae812fc12dd0053847e81104207605ef077b4009600f2071a8005c0024003212ed0003847b4001e0f9103e18000401460005047e8135c121e088702cf816e4104605b30932848940016028f02d78009413ce042d0218849bc00a610a5038b810fc21ae020b05b1818741d010053847e8221c244a0f91026b8243c110608ed044a80f7c1cde047d038981f3c007e070b082a800a4116a07db0446842141679003f826b80cb408820c928012c243c2076102104b7834e408ea0e470221840d200170f91047e8135c121e08ed038d801f4070603e107f68109c248609e7012181c5c01e20f5f05e34001e001200190002823f409ae090f00078220c25da0007000580094014605f102dd83bb4007e00530140820940bd609c900328019c013b12b9021f8415a00cf07c9005183e1c1d52014103c54019625da00190007800140012000700058009400a6028104128028c0bd609c904878135c11fa05bb0776800fc0be6010701138089416d200e28029c243c09ae08fd02dd83bb4007e05f104428220c110e0015004e400fe0ba200a307c8800fc0e16070f000081f0c05020825001481f3416d2131f058e81c640b8210648012c002c000e0009000c8001411fa04d704878003c110a08830443823b425da0895003280cac065e033100128028400a60eed00338466c013a02810059808c4048e026300af83c0c023200a5061e84242014b12ed000c8221c11060885000780014121e08fd00048001c0016002500298135c1dda0067004e802840d66068708cc40276014200a5003cc23b407c20fe68033c00940142006500058001c001200190002823f4121e000f0443823b425da089501ef802ac00ce0079034681adc20f60045085880d9408620e7301188091c018d0079803380064000a0009003280f7c0156005300128028400160007026b8243c001e12ed003c81a3c094210c3095c8340200f3028101ef802ac09ae08fd0776802840662032f01938243c110a08830443823b4112a108d082b83a64209e0cff045a8110c113e08a3003c8404c042602270118808cc048e015f069b8488200f3089501ef822240572029b02218243c004607c504b6841b403f60e090364839a200cf001900028002400ca03df00558014c004a00a101988002c000e08fd04878003c110608870976801e41efe072f08ec8008c0f8a096d011184a441c12023101038110c195a108d08274014e004a00a1000c8019406620007000480014121e000f0976822540506067303388014c235a0067050d819b4104e13208029c23f4110e108d00584009600320065019880cbc0656000b000380024000a08fd026b8243c001e0887047684bb4112a0f91001f81c2c0502002903e6800941dda070f004e8084c212e022701ef808cc048200d1034681adc106a107b061282dbc00a6043f01b280fc406e6037900f3829ec0e2a069700be804aa01a3001900028002400ca032b0976823b40016032f000783e44000e04d7047e800941dda0331038780274212e03df00558243c007e028101098089c0466070b00148221c016a043f084684ae40d1e0d010861402d61f22070b03e680cc411fa04d704418221c0e261057074c8340400a60a97022183ada015704d7047680fa400d70a8707c2400960016000f038584bb40049) (ReplayFast.packedGroup 3 0x34e072a088d05dd837ba01a3090f047680f8409ae0429062a8109c11fa05b30912816e412e212b9023b810c408920e3f0068812ac129600d28071c16cc0b1600a307bf81e340e5e01e3003d8472201a703e1021483144097e09728068c15f405c900c78443823f40b6600b30912820dc1046058b02dc8167c0f9200a3026b8243c110608ed044a80cb40882125702c0840ec1a060a47095c8129c095610630218811541c7e05ab04a282a4405de0d4704f781f54114a089902be847e401f60d8706d08236406c604c901fa80acc0812135f01ca80de4018e134704eb847fc0e8100c783a7847fc0e6900b5844a843b423e2))
def a21 : List (Nat × Nat) := [(3,0x1fa0f8064826410e07f03c81600a0035), (5,0x1fa0f8064826410e07902c014006a028), (18,0x10007f83c41d80e006801c00c002e), (20,0x3f41f00d5064826410e07902c0140082035), (31,0x3f41f40f106a830415a07c), (41,0x3fc1fa0f106a83241820ad04c821c080019), (50,0xff07e83c41c20d506483041320870380184080019), (51,0xe806c0340192088026812008a005), (53,0x8003fc1fa0f107083701b00c105e8280132087), (60,0x7f83f41c20d0064830416009904902280c0040), (78,0x4001fe0fd07883401820b005782b013208a04382100e0040), (82,0xff07e83c41d00d5064830413208704201f00e0048), (85,0x1fe0fd07883841b00d506082f4132087), (89,0x7f83f41e20e706482c0144070), (90,0x10007f83f41e20d406482c015009904201e40e006903001600a004802080e006a029), (99,0x7f83f41e20d4064830415a0a804c821c10807e03c81800b005002080d4052019), (104,0x3fc1fa0f107603841920c105602881320920450180082019), (105,0xd806803301920c406082c01580a204e026412408a044021c108048), (113,0x1fa0f107003501920c105602a014409904201e40d006002080d4052019)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32d02208424c03aa1081083c842e2000307c90050823f4121e08ed04408221411060887003c83dfc0f1a00010011825b423ba020b003d81dec22121092800fc002c000601b5041c8002400520019044080284000e11e100028172c0f920a8f026b8003c112a005301ef842c4003e082502f180a2c008e023100cb80754044e09530235817b40bbe04cc8023c2a141f0e00470391800b611420021822984842003f03df02f7806d4107205cb03e48028409ae090f047682204110e089504b183dfc0eaa072f00008008c12da0223011880164164e05bf083280e3c0f26046f05e78324c03d60d308001c002c00120029000c822040142000708f081f24000a0a8f026b823f4121e000f044180134005a00b5002f80174087e043d08fc8415c1f0e01470118801ec01d60e6107ce8082c00060bc7092e841941d42002108848002c00120029000c822040142000708f081f24001e0005001680174016a0a8f026b8243c11fa0883002f810fc20ae0f870118803ac1cc20bc700268209400a20003000f8082c028e0f9d00b18050c029a043d08fc8497420ca088700598393c0906019708318489411da07b5044a80d64055a02b304f28028c031e038f023483d440f0500eb80058002400520019044080284000e11e103e48003c000a002d002e802d4151e04d70487823f41106005f021f8415c1f0e043d021d8110c009a08ed00008008c20e2106d0837839fc164d00a380058002400520019044080284000e11e103e48003c000a002d002e802d4151e04d70487823f41106005f021f8415c1f0e00590090808c419fe043d08fc8221c01660e4f0435810ec0886004d0412848940f6a088507e18172422ee107108328089404520e6107ce83a84030e07d300108046c25ba0a15082f821f420b10081804081e841b5e0e2e8039c2afc158a07a5056a8028c01d600730579403ae158e00e785678038e0f4e00cb856c82b6c15ba0adf03d4838ac10c6085b042f8219c22f10081856b82b4c15960ac300408032c15d900d3840081b64100607fd006881e7c0dae06e704028391201a307ad03d981ae40d760c2c8051c028c0f520adf056e82b6c0dfa0e2c8065c36c40f3e0abd06da82b0415920ad1037e838ba01470865042e8218410d211788040c34bc0f3e0abd06da82b0415920ad1037f838ba00e70d2103d482b7c15ba0adb037f838b200bf00b5097680064001e000500048001c23da000b0014800b400ba004d04128135c11fa0eed079c81f240146090f095c811dc15460cff07c38115400a20231002f801ec019603310039839840416000305e383614003e0021092f401ce0f9200a30011800041996001f003981d44010210728035c23f409ae08850441823b407c20fc300354032e25da00190007800140012000708f68002c0052002d002e801340f9200a3005a8135c11fa0eed048784ae41f0e023106458051c08ee0455067f825c408620aa304128221c244a08850441823b406ba109307c1812ac094e0347083580834143a1073083682f6c1f3a00eb0830402d625da00190007800140012000708f68002c0052002d002e80134104a04d7047e83bb40f9200a30487823b4065a0d0305238321406ba045501a3841cc016a05e90143836ea016b00190002823f4001212ed0003847b4065a04410487840ec005208ed064780ab4110e04d70776802cc0016000f06428418c1e72043105488025c005a0a47022a8028c0f920d03002e80d74068e1073010580d0c0892004d09128481c21260f830253847e4143a107508344025e0f6a089502c180e0405de08a501484017611fa04d70487822141106088704768225421da01b7050f825641a72043d08fc808f4072602b3044683a8c1379002d80048006425da000708f680134104a08870002823f4016612250476800a4240e04d707768002c0f9200a304878003c110a0883044a8014c00ca005d005a810ec087e0e4f082b811f419fe0f870028808c4012e0de9064584154116a07db044f8228c141e07cb083683e7415fa07d303e882c040dea0727039081c8c0e520e2b001683a6c0f4e0acf05738031c065e0a2b07d183dc414e200cb06df837f2018f08fd026b8221c1d6a035c805ac028c09ae08fd07768209400a60065002e8221c244a07c904878220c12e212b9021883e1c04620c8b07398413a00bb08fd026b8243c110a088304438225421da01b704ac834e41c8e102108a78029408860def010380a1c0faa12a3069a808cc0332022b050c83d82009b0005000c800a41e72000909768001c23da000b03e48028c11fa090f000782214110608870476801e41efe11d9001180004009a078d00988082c1b0a01e3084e80954066211de8026c221c110608850487823f400f20f7f00008008c23b204d7077681d540166122503e48028c112a03df00298088c0e5e005d0221810fc20ae077b03a1800b4009a0121002c82c9c0d920d3501b68475425be11d6802ec014c110e088304428243c11fa007907bf80004004611d9026b83bb40eaa1225079c8028c11da095904b884ae408ee0aa300f1810c40e86045503c28017c00f6002d03ec80174068e035d01988295c1cde104e8014c0024003212ed0003847b4001607c90002823f4121e000f04428220c110e089502cf8208c0b6608370014802d4051e05af00688034c0886043d021f847e4018e1065087684ad425820e4701c98169c111a019906f781f541f7a103e8069c034425da00190007800140012000708f68002c005200b5047e8221c0b661225041b816e40f9200a3026b8243c12b20971095c811dc086204490063842b41d020f3d07c38315c06ae034f0150838e41f8d00c780048006425da000708f68003c000a000b0014802d40b5e00c68068c0024003212ed0003847b4001e00050005800a4016a05af047e8221c0b66122502dc8135c121e032d02208287c1d0200c7885284282016b05b302cf8028c11fa04d704878221411060887044a802d4018e00e301f0837141a9600d1021e847e401a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe1010280824047602750113809ac24fe0cef04378041410f20cfa8000c22040032000500048002c000e0029000782a3c014211e103e48000c107201b502f78007c000205e301458008c008e023100a08485200470003000c800140012000b00148003c110200a1000384784107201b502f78007c0002028b02f182094151e04d7047e823b41106) (ReplayFast.packedGroup 1 0x789ad81e5406ea0c3105b781d140f1e0ee3054e40016054202c9044a84d24071d000383b38027c0f3a028303b881c1c0fe207ef0109802f424e6))))
def a22 : List (Nat × Nat) := [(0,0xfd07c032413208703c81600a0035), (1,0x1fc0f807803241800a903c81c00bc05802880dc06a028), (2,0xe806c03401920b7054828013208702400d4050005), (3,0x1f00f0073037c1b00cd064830016e0a904c822010e08003f81e40e006802c012008203801b00d4040019), (16,0x7f83c41820af04700dc052027), (22,0x7f83c41820af04380dc052027), (46,0x7f83f41e20d4064830415009904382100f20700348100052019), (53,0x1fe0fd07883841920c105e826410e040), (57,0x5c1), (64,0xce0647), (75,0xec07483241780b0056829814809904b021c092019), (99,0x7f83f41e20ed07303541820bc050021c0f8040), (101,0x64f), (104,0xad0013), (105,0xddc013), (113,0x63b), (115,0x613)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0xb03e104778347417ca000303ab8304c22a607870425821340efa11cd0002845ec000d
def a23 : List (Nat × Nat) := [(2,0xfe07e83e01e00e106803241800a904c822010e08003f81e40e006002c014408203801a80a0040005)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2550 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2550 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2550 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2550 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 56, outRef (256+i.val) < 2550 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 312) : outRef (i) < 2550 ∧ newAt (outRef (i)) = (i) := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 312 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 312 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 312 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 312 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 312 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 312 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 312 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 312 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 312 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 312 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 312 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 312 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 312 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 312 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 312 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 312 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 312 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 312 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 312 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 312 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 312 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 312 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 312 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 312 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 312 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 312 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 312 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 312 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 312 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 312 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 312 → wantedMask (newAt (1920+i.val)) = get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 312 → wantedMask (newAt (1984+i.val)) = get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 312 → wantedMask (newAt (2048+i.val)) = get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 312 → wantedMask (newAt (2112+i.val)) = get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 312 → wantedMask (newAt (2176+i.val)) = get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 312 → wantedMask (newAt (2240+i.val)) = get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 312 → wantedMask (newAt (2304+i.val)) = get4 s24 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val) < 312 → wantedMask (newAt (2368+i.val)) = get4 s24 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val) < 312 → wantedMask (newAt (2432+i.val)) = get4 s24 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 54, newAt (2496+i.val) < 312 → wantedMask (newAt (2496+i.val)) = get4 s24 (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2550) : newAt (i) < 312 → wantedMask (newAt (i)) = get4 s24 (i) := by
  by_cases hp0_20 : i < 1280
  · by_cases hp0_10 : i < 640
    · by_cases hp0_5 : i < 320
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
          · by_cases hp3_4 : i < 256
            · have h := newPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := newPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases hp5_7 : i < 448
        · by_cases hp5_6 : i < 384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
        · by_cases hp7_8 : i < 512
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases hp8_9 : i < 576
            · have h := newPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := newPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
    · by_cases hp10_15 : i < 960
      · by_cases hp10_12 : i < 768
        · by_cases hp10_11 : i < 704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
        · by_cases hp12_13 : i < 832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · by_cases hp13_14 : i < 896
            · have h := newPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := newPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
      · by_cases hp15_17 : i < 1088
        · by_cases hp15_16 : i < 1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
        · by_cases hp17_18 : i < 1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · by_cases hp18_19 : i < 1216
            · have h := newPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := newPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
  · by_cases hp20_30 : i < 1920
    · by_cases hp20_25 : i < 1600
      · by_cases hp20_22 : i < 1408
        · by_cases hp20_21 : i < 1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases hp22_23 : i < 1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · by_cases hp23_24 : i < 1536
            · have h := newPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := newPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
      · by_cases hp25_27 : i < 1728
        · by_cases hp25_26 : i < 1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases hp27_28 : i < 1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · by_cases hp28_29 : i < 1856
            · have h := newPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := newPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
    · by_cases hp30_35 : i < 2240
      · by_cases hp30_32 : i < 2048
        · by_cases hp30_31 : i < 1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases hp32_33 : i < 2112
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases hp33_34 : i < 2176
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
      · by_cases hp35_37 : i < 2368
        · by_cases hp35_36 : i < 2304
          · have h := newPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · have h := newPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
        · by_cases hp37_38 : i < 2432
          · have h := newPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases hp38_39 : i < 2496
            · have h := newPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := newPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi
  by_cases he : i < 7228
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-7228 < 312 := by omega
    have rr := routeEq (i-7228) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 7228+(i-7228) by omega]
    change Replay.Sat f (wantedMask (i-7228))
    rw [ne]
    exact good _
