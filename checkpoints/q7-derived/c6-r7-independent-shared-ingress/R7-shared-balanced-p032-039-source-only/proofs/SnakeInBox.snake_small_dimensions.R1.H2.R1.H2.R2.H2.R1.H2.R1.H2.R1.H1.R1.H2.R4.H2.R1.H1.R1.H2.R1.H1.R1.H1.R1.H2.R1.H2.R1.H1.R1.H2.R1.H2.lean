import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x35dd89b112844b119845532d09c527003e40ff43ea25b042d2d0442f25a89692d14b402cf0b3b2ce82fc24ec2fe0c003170c1c3692ac096626f89bc26d895c256c95a62081a206989c326ec9b826d49b426cc06425b813004b812d258412b0b6c35d1aa851a162419a162c51c03fc0f7 else 0x2354efd3bf0f661f64cb61fbceaa1fc4c9e32747ed32ace9f326cf621fd0cb21fb8ea61fc0c9c3c6ccaa3a798953cd07a91e9cbf82fdc7bb3c64bf462505c41b58eff1c88aeb3a747122b84e9b62dd89d3a7099d157855827485971658ea92740595168c9cf1650e9a16889ce35d8d78) else (if page < 3 then 0x16a90b349a58ba62885021424503141c540421853c420853b49890814991260497d25e63ad8e563658b9628509311d848711f84a0128d0a963918d8102841b10484350ec515d455d8d7627c3530dd10a642b50ae428417d05f017805d507562e18ad627885721a485f2168f00234cd4f else 0x5018b952e18c0d3064c1630613f94fb8b242c1d3f62c791382c6d3c92c713d563fd8fb63d58ee63718cf62f18b2629188f22b524822cc8af23888e44d7922e48887f84881225487935d48b07f948ad2fa1fed2f8487d22447047c54acd1b94ac18f463b58e7636d8ce62ed09b15ec577)) else (if page < 6 then (if page < 5 then 0x62d18a662453103bd8ee43bb0ee93c20f066424e683b04eb83aed30052b8ec04c113db4c0949036593cd4ae149d4aed3cc4ae590364018fc63d98ef63a58dd62f58b3629589034c8d4734f0d374fdd3ea4fad411333d23b3334cca48ccccb48d923a333142e337923748c93d73371235 else 0x5a6169659f05b957115c3570968114345455a0967e59f4422074503051ed0384ec903d51e14ba40fd3b851e54b86431908641590263f98f863818d262fcf484d30f523d40f4f3d38f2e3cc13433cc53445060f324d1549f638cf0f3c80f1f641990464058fd63dd8f063a98de63458be) else (if page < 7 then 0x3a117345cd8db036acda95a216875a297215a196895c8178935b0d6d5e297885e1d6523198c6731cccec5cc574e5cc0bca2f196445904b355d2574857dca642998a7129acb2a5c509ac278d5d227895d157415cf57395cd2544953262171e261d71a5c5d5ef1a046851a4868b1e0077d else (if page < 8 then 0x440910a441514a45197e65f8d1435f497d142fd5d957610905f597d45b9cff74119045411cf593df96d25b50f7b5dad6d05db579f5da4f845b58f7d5db96d13e017a05b4d76a5eb576c5e78f395b1175c3ced6c65d797973ce97965eb0ef93c356b15abd6b55add6b43a04e873a08e85 else 0x507d765603d8566039863500d4005d117425fd57f64f196ed4e853a04ef534f4d493504d9936d5b718324dbd6de5b6d83360ed33a4d256c94d2d6cc602d82b60298394c9d6bc5ae96bb60d12de4b7d2e14a692985a3568b608527646b51a046991a3592964959217d845d917557e5101)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x5519544550d54255257c255398495f1984a61b97c55ed950a54215075419504541550e53294cb60f54cd533d7b460fd877529d4a552cd7a252d14b55e917a55e9983652817985e654a25e694895de946f51b147f520977e520d77f5215780617d42350d14395de1774616d7766195761 else 0x1b1054214dc5366201559552150c61f187a52a5878526987051dd86d50a185e61393ad4d5d8404cf131360c1829607581046c515444517e05f3d0705f290005f04f5d3ca97a95e70e8f36d97855d997585d1cb395cf0a8026b571325646a25a48511644d55a5f2d7cc613d7ce6145872) else (if page < 12 then 0x40cd02e402d00a402500740190053db4f2f3ae4eb43608b522d44b502c98b192c60b092c18afc2b90a9e2a0ca82275c7761dd47741dc47701db476c1dac7691d947571d587541d4c7521d4074d1d0073f1cec7381cdc7341cc872e1cb07271c707131bdc6f01bbc6ea1b886e01b606c8 else 0x2e50b902e2cb802ddcb6e2d98a472904a3728cca3028a4a262860a1628389f927cc9ed24dc93424c092f24b492a24a0927249492424844d713544d413484cf13304c913204c613103c90f1c3c60f143c30efc3bc0eec3ba0edd47c4ed53b44ecd3b04bf52b744fd13240f103b40dd034)) else (if page < 15 then (if page < 14 then 0x4de93744b2d2c74b152834a0127c49e11f047b51e547811d84645186460517d45e5067418d05f417905b3f0cfb73eccfa63e84f993e58f8939d0e6d39b0e6a399ce653990e623984d9e366cd9a3664d973654d943648d91363cc4f3128c433100c3c30e8c3130bcc2c308cc212e90b9e else 0x23606ae1aac0001ed46a31fb07eb1a905901f0042b4cdcf2220007c93c787f31f1d25735988eb23748d10de036d0d8443410b04a812744940d6842712ac49b124843d10c842803ac0e90f043670d700dc03680d804cc0fb03a00db03640d60a4816e04880ef037594664d192d64a1447) else (if page < 16 then 0x56f15ba57315c056d956949cd4913611271523d48e2d50b5b45c5170501cb5945bc9d9277d0bc4f6498242249814f2d3ca525140c4f3916b49b51634cbd16849ad32e494512046d921b486511946c8b4e35f0f1c2d34f1a2d2cf18355cab12abcbe72f98a883268c992a64bdd248091f else (if page < 17 then 0x61658585c917df5f797dd614d867615d8556149825600183c609183a600582360e17f45fcd7f05d3d7ae5df17415d0175b5d697685d9d73e5d656ad5ab16a55aa56d75a1163c58457af5b556cb5b055e25df56f05bbd647590166a598965a58ed5bd56ed64658f55fb574d5c657155be else 0x23f885c5878ff052c03d00f451093ff44712230c371a4133e23fc6862840a0f3468d1b11c110b30ad47a1ee0ffe576c6933a0d040363869407541d4540c9ae1a605631a3546b51b4f3e0e446894e780245ab8d2c2c88f441d757905e4d8285e4582661d17535d5975561998625ce985c))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x13a94fc06b0d3000308d00e1d2312908ecd1f94ef032fc3160c5499220d1624138d38a3a60b1f3bb4da64d08aee226930d5fe54ff1e6c2a0519561a0fb04e829d92e04d18eb028794e01418a563518f3d0dd94d313a51dc111ca1111815ec0d8c903287c88a3d954fb53e96155874a73 else 0x48552164ead3ac551d944650d942650593f64f993864cd93264bd92c649d92564919236489921647d91c646955832e13a25b902a53978a5d32b82a620dd4f823dca7c117ca755bb96ec3d31462244102215e854f11845763ba899a23d522720b16e20c291130cb161734941d842713f1) else (if page < 21 then 0x240439d0e603970e5839500c402f00ac02635a0d6935a914c2ccc43f11003d502202aa0a882a90aac2a7026409b02480900268094027008f027524c492d06f3be8d4d4c493e7231c29914402d70ea44bd017148d51d93c24f0d3c83a348ed29f87d4247091a24647e91ec8f162f5532d else 0x3d581100b590ce4e99365327c1860280a98466cc1129212ab4d38c6055908f823e4cbd3130e6f2590ee206413951b792a924881c104d0676571ccd31c841d75af8f133fc801e48746742594fed1a695c11a64a6f1a5c8551060edc3a216230cb49b027805b85279402508090c2420907)) else (if page < 24 then (if page < 23 then 0x13901c5312145752eca6e061c74245e8fec3f908ce274ccce1540d13233048c3f2caab12087c429b51af4689387589cd2e56dc3571af435651d04392298f05339d66332a40e50624fd43d015b200cc3a81b3c6d006bc1a411a09180214ff634cc9d84e1067a36a0ca4328cc2436c4c04 else 0xf3137d3d680b900811553b443ab2ba07281134037197962a27a0fb43578d4e3594a5f31dc173227d60931a0c6e28545a64a908e71f3c67042350972ba47252c8d4560a4c31a20608171a554754f3d3d22644453340489d57c450e2ba8e860b855f00ad82bc3400d090ebd6142c4ce79) else (if page < 25 then 0x1b08feb067901e0e2879d1e4587361f90ff57b42b33dd896702e830d3f642b531395324d6922943c4bce651cb375b98fe729001954264fa50dc4d4053983da0128e911e6429e330d4703d90e7d3429622121485d506d3942f2c0b80a6946722848a0000d2420b1d60f0cbc30b2c542d1 else (if page < 26 then 0x4aa94405bd52263c38f8d244d055414cf873e2162653b525a49657000d512c407240d20b097274bad5b130895f3317834633555fc1f347ce33849f4153054b1e4cfff31c96e50bac2ef3ff051434acdae1f992ac593c41a4e4ceb24c381a516114c90614bfa3fa16e320b4edd228c413 else 0x12d4b22458082020147119f844e407437e46204502910d5b2224eee349d6515138f9d54ad524358c04c266414c3dd4b8333203f019f46770ae113a18cc8be2a6913b5bd94dd5754b9f55945ca54f88c03d8502039c4c904b3cb89220807d514d6e84d6c4845c102b74b6c78f5bd1703)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0x54a81714260880038448a441c8bb22e93ff35544df420c0f301fd5d655890f526f40ed56cd0f62ca54d551700c528e960505b02ff43e119001cce9451ccf9a3e295ff350cfd827353900dd4fc715b12282da145d4e09076118d38e4e4807a19714db019c2e5572007e448d25c0ff95b9 else 0x51488103564ed63d9cbc451456b322916ea4fc0fb25a987a45e10890406d24127c08c45bcca5e51108b6513d6a815f85014bfd44143790df559cea3265cc3e33f93fe1938ae243590f31009620422d0db537cd4851293ed4f053bf11b85d139988a72238e922f9000d2954d241fd5239) else (if page < 30 then 0x6d75acf70c5c126dc5bde6f75b647075be06d6db3b6cf5b0d7061c1a6dedc206d85bbd6ce9ad06d7dc2c6d89b826b9db426f95bea6d29c176be5a7e6a05a2668d59ad69499fc68399ee69e59b06a2d99c68d1a86683d539222c57c3f280174138fa0517881e42f4ead3ab0e934fd484f else (if page < 31 then 0x7235d67754dd0d7581d6c7285d557321d6b715dc6674c5d5973edd0c7281cc0727dcb37561cae72d1d48723dca97439d347441c6e75a5ca371edd257275cb07499ca77469cef72b5cf8736db456fe5ac7709db41703db4e6e25b056d45bac6b75b556f65ba26ffdba66f99b0a6c2dbbf else 0x7b45f187711de3772ddd376e9d8077b1d827bd5dd77749e6179e5dd179d9e957a41daa7bc9ef37a69efd7c01f01792dda178adef477d9e8f787dee97885eca7b25eef7841e9176ede2f7b9dec07b35ec277c9d787291d2c7575d1975a1c607491d5b745dd4b737dd467571cde743dc96))) else (if page < 34 then (if page < 33 then 0x7709e0f7859e6f78c5e2d7a0de157b89e827661e307b51e077645e1b75fde087665edb7819d8b7731ea8799dda978b9e04773de007829dc77a19e057719d8f7c5deaf7795ed276b1d8c7871d7a7611e7d7b85d897659e4a770deb27b61eb67861d8577a1df97bfde5f79fddd87ab5e7c else 0x7f41fcc7f4a02481fa033822a09480c9f327d09f31820208e823df65829df5e8162038801e0488221ff17db1ff081ae0a17f2e02e80bdf857cd5f377fc9fb67f7603580b1f6882cdfc37d6209c7de1f417de5f447ce5f4677d5dfb7655efc79ddda57a05dad7a01e197ab9df47bb9e64) else (if page < 35 then 0x7c7dfb27e91fe67ed603a811201e82120047d260058036046804e0157d220418226022814e08682660677e51f917d160987d4df637e41f92804a0117d81f8e7c95f83806e08b7fda0167d9209782960687ec1f4081960627e25f8c8181fb17d3e03d7eae01d7eee0107f21fea805e049 else (if page < 36 then 0x80b5fee7f65fbf7d0df287ca5f5f7e19fe780de0767eb1f62808e0297fa5f5d7fbdf847f71f957d4a07a7f9604c7f3a0287f620857f51fe87f8a0347ee5fcd809dfd57d9a09182060317dae083818dfa3803e0147cd9f477cb9fda81c1f767dddf2c7e05f9e7d51f2f7e85f967cfdf70 else 0x82d60267e0a02a81b604d7f91fb38061fd77f8dfd68096087))))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0x260420ad0b01cd01524c01601401908100e0e306202302503d02d04b71e0c70d28fb0a512690d6e57420c67910226000321d31e41351740da0c800c05810f18162808608200016915a01e16e11068e05a2470a700952d4b60210172871ac029 else 0xdd1f806001009806a07d14b0de1a604418b03f0461ea0aa0890246570205c50110af71b06e06c1a106900d0a904f0d11bd0910590c906f04903e14603300b05202809c0137452251530fd10114d15f01a28f14416c90e1a702712b035215070) else (if page < 3 then 0x5f00415501805300a00509d0f603803a0651ba07c52801f63220a0400032e801b11850b6026b11610850615ff56f0bb09712913402b47e19601d24f25018410a0b916b0f815e13024a01c0ac10c27a0b60121312ed2c61805c70d60685712c4 else (if page < 4 then 0x54e18d2630ce0c522e2392911560881ae29619d03003906d02a3b80362762941bf27872b77d1a202f6c66142122562661281e115024b00605400f1700d709a1980670080bd0e427915100100729d18a13a0d411c08a08009e093037002087152 else 0x1be06322127b24519f07612c6511402e902e79809f1b188555b1ca)))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x399645f12892d5e2b661bb485122b87e24f272c185d124e3bc0054220fc606e18884086c58039328e551286cbc018e0743729224d47c6c8d0c6182b2e80ed366b6d72be563099c11 else 0x89448f2b28944a25128942e25128944a24402d99de066891e8c8826a4496912880c9467d5fc4a251289028ba178944a24da5d956251230c4a251216c48b512891ca2475890fa24ad) else (if page < 3 then 0x89449a5125044929128922a25128944a243c34c487a8d891c0c5120444851128944a25128231570538935a247b4fc4a251262448bd128944a25128931cdef66084d4912890486ac6 else 0x894489d128944a2492892de25128944a25128944a25128944a25128944a24d119c4a2512891dcff128906a25126ba0e24c9890a8c112893f2251289448b8191588df7128944a2512)) else (if page < 6 then (if page < 5 then 0x8944a25128932a251289448389d8944910908944a250a21c493cdf8909e25128944a25128944a24c88944a24a98944a25128944a240c0b44a248c8925625128944a2512894489b12 else 0x8944a25128944a25128944a241b8944a24d889036244749c4821128944a2512894494b1225a4625128903e2512893dd7b1227b019edd8944899123c44a25128916224488944a2508) else (if page < 7 then 0x75444bf12892ce25128944a25128944a0712893d624018944a2512229da251289398cb1286449e7128944a24d58926a25128944a251289449fd123a32e25128944a2496894482a85 else (if page < 8 then 0x8944a25128944a247e8944a25128944a25128944a2512891c625128944a241d89449bd128944a25128944a25128944a25120f44a25128944877128940225128944a25128944a2512 else 0x8944a251289449f3128944a25128944a2512893ea25128944a251289448a1128944a1f128944a25128944a25128944883128938a25128944a2512892ba25128944a25128944a2512)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x8944a25128722da0e9893b225128944a25128944a25128944a25128938225127ec4a25128944a25128944a25128938625128944a24974c44a24396e23e251204c4a1b128944a2512 else 0x8944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944999128944a2512893d224eb89449f11224c4a25128944a25120144a25128944a2512) else (if page < 12 then 0x8944a25128944a25128944a25128944a2512894490f128944a0eab8944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128921a24808944a2512 else 0x8944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a2512)) else (if page < 15 then (if page < 14 then 0x8944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a2512 else 0x8944a25128944a24ee8944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a2512) else (if page < 16 then 0x8944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a2512 else (if page < 17 then 0x8944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a2512 else 0x8926e25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a2512))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x8944a25128944a25128901625128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a2512 else 0x8944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a2512) else (if page < 21 then 0x8944a25128944a25128944a25128944a2512894480d128944a24b18944a25128944a25128944a25128944a25128944a25128944a25128944a25125444a25128944a25128944a2512 else 0x8944a25128944a25128944a251289449031250c4a25128944a25128944a25128944a25128944a251280c4a25128944a25128944a2512893fe25128944a25128944a25128944a2512)) else (if page < 24 then (if page < 23 then 0x8944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a2512 else 0x5144a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a251242448d7128944a2512) else (if page < 25 then 0x8944a25128944a25128944a2512892be25128944a25128944a24148944a25128944a25128944a25128944a25128944a24e38944a25128944a25128944a25128944a25128929e2420 else (if page < 26 then 0x8944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a251236c4a25128944a13128944a25128944a25128944a25128944a2512 else 0x8944a25128944a25128944a2512894494d128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128902e25128944a25128944a25128944a2512)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0x8944a25128944a25128944a25128944a25128944a25128944a2512894484b128944a25128944a25128944a25128944a25128944a25128944a25128944a25128939225128944a2512 else 0x8944a25128944a25128944a25128944a25128944a25127444a25128944a25128944a2512890b225123444a25128944a25128944a25128944a25128944a25128944a25128944a2512) else (if page < 30 then 0x89449cf128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a251289448a312890922512 else (if page < 31 then 0x8944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25058944a25128944845128944a25128944a25128944a25128944a2512 else 0x8944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a2512))) else (if page < 34 then (if page < 33 then 0x8944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a2512 else 0x8944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a2512) else (if page < 35 then 0x8944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a05128944a2512 else (if page < 36 then 0x8944a251214c4a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a25128944a2512 else 0x1184d128944a25128944a25128944a2512))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x3980ec06e0339784a65c0ae01f00c005e02a013003a5c0ae03700c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003abc0de03f017ef01f80bc04ff80bc0560279602b007803001680a804800c9602b00d803c01800b405400c9602b00d803c01800b404800cda03d0168097d016809401bb407a02d015fa02d0158037680b4056025f405a02b012d580ec05e02bab01d80b40575602f01680af580bc05a02bec05e02d015ca015003801800a404c0240044a015006801c00c00520260124a015006801800a404c0240044a015006801c00a404c0240044a015006801c00c00520260044a015006801c00c00520240045481a4052009a903480c4053520690148096a40d2029013d480e4052027d2031014809ea4052027012e9014809c04bc80a404e02593845e4c0a603300b8050027011001a4c0a603300d8050027011001b380dc05e027a701b80a404f9c06e029013d380bc052027ce02f014809f701780a404f24052019006802c01280880094a06501680969405a025002d280a404a005ca02901280169405a029012da02901280163005801c008003201600a002264072019004cc80e40420199901c806402b3202100c805e2c09601b0078030017009001ab80dc0320179904a806402b2a05500a8016a806402a005,0xf2a0efc0ee60e820e1e0dba0d560d270cf90ccc0c680c040ba00b720b450b170aea0abc0a8f0a600a310a0209d409a7094308df087b081707b3074f072006f106c2069306640636060705d905ac0596053204ce04a004710443041403e603b90355032602f702c8029a026b023e01da01ab017c014d011e00ba008c005d002e0000) else (0x18204101e80870408203f01cc101f80f4073820bf02080fe7c0be02000fc074036017007afc0fe03f017ff01f80bc03f7e07f01f80dff80fc06e01fbf01f80dc05ffc07e037017fe037017807ff80fc07602ffe03f01d80dff01d80dc05f7e07f02080fff810407e01ffe04101f80be080fc05e01ffe04101f80de080fc06e01f8203f01b80bff810407e03b8203f01d80be080fc0760379e849ff417a07d01ecf017807c02000f407403400e4f017807c01e80e806802c00e5e810407a02dfa04101e80b6080f405a01dfa04101e80ee080f407602d9c849e700b802000e406c0340140063c80e4052019b903c8104073e408203900cf902080e40537207901c80dfc80e406e019f203901b80a7c81040720379b84be6e129f207701c80de6c0b603b00f8070037019009a6c0b603b00f8070037013005a6c0b603b00f806e032013005adc0ee037013db80dc04e017ee037013805edc0ee03f01bf701f80dc04ff80dc04e017b701c80dc02f6e03901b809f901b809c02f6e03f01c80dff01c80dc02ff80e406e027fc072037019d980ec06e033,0xca50c760c470c190bea0b860b570b290afa0acc0a9d0a6f0a420a1409e609b9098a095c092e090008d208a408760848081a07ec07d607a7074306df06b006820654062605f805e2057e0550052104f304c504960468043a040c03f603e003b2034e02ea02860257022801fa01cb019d01700141011200e500b60089005c002f0000)) else (if page < 3 then (0x57029811c02fdc0ae053023f702f815c0a755097d542535406a01700b005502901100295406a01d00b805802a81480295406a01d00b005502901100295406a01d00b805802a8110029d40ba05500af502e815408bd40aa05300af502a814c08b740aa05300af502e81540a7740aa053022e981cc0aa053d302b81540a7cc0ae055029db02b81540a74f0a6d3c2934f0a0d3c25f4f094d3819c06e02f014009e04a02353819c05e028013c09404600753819c06e02f014009e04a00753819c06e02f014009e0460076f027811c01fbc09e04b007ef027812c08f4d0a4d342834c06601700a004d02501100194c06601b00b805002681280194c06601b00b805002681100197409a04b006d2819406a02d013009604200565816c09e04bd604f026812e92141a484a69006802c01400920460220023240d2049004e481a4092047be057027811f3815c09e047ae04f024811f140aa045002e502a811400b5409a045002d5024811400b5409a049022d0425f41096d0425340040010407c03c01c00c004140060020008203e01e00c004140060020008203e01c00c004140060020008203c01c00c00418208102080e704082039010e08104072031,0xdcf0da10d730d450d2f0d190cb50c510bed0b890b5b0b2d0aff0ad10aa30a750a470a1809e909bb098d09770961094b0935091f08bb085707f3078f07610733070506ef06d90675061105ad057f051b04ec04be04a80492042e03ff03d003a203740346031702e902bb028d025f02490233021d01b9015500f1008d005e002f0000) else (0x3f81c40de06bb603b00f807003681a80c802cb603b00f806d035019009802ce206d02680b7e81c40da02de206d03280b7881b40d602df107481c40d30207903881a7a40f2069014f90348124053d207903881a7c81c40d2029f20710348127c81a40ca029f20710348197c81a40ce029f2071034819ec2157b08556c214fb08536c2141b084dec212fb084b6c2129b08466c008003081780b80580280082c00e004001840bc05c02c0142c00e004001840bc0580280082c00e004001840b80580280083840c205d010f081840be021e106f81840bfbe07f02f813f7c0be057027df02b813c03ffc0be057027ff02f816c09f7c0b6057027ef81fc0c205fdf030817c09f840be04f00fff030817c09fbe06102f815f0817c0ae01ffe06102f815f0817c0ae04fc205f02d813fe81840ba04dc205d02a8077e81840ba055c205d02a8137081740b6055ab853eae14dab8526ae141ab84deae12fab03580ec05e02c015c0a4046ab03580ec05e02c015c0a4016ab03580ec05e02c015c08c016,0xbf20bc40b600afc0ace0aa00a720a440a1509e609b70989095a092c08fe08d008a2087408460830081a080407ee07d807c207ac07960780076a070606a2063e05da05ab057c054d051e04ef04c1049304650437040803d903ab037d034e032002f202c402960268023a020c01de01b0019a0184016e01580142012c00c800640000))) else (if page < 6 then (if page < 5 then (0x5e425b79094de42337807c02000f207603a01a00b17807c02000f207603a01600717807c01e40ec07403401600717807c02000f207603401600717807c02000f207403401600710207903480e7c81d40d2039bb85d6ec0f603f01dc0e406602b00dbdc0f207701bf903b815c06fe40ee06701bf903b819c0afee07f03c81dff81e40ee037fe07903b815ff81e40ee067f2077039815ff81e40ee073ba03d00f807503901900a8034f503c81d40cbe40ea06502afa81f40f2075fa07903a8157e81e40ea065f20750398156e2161b8855ee2155b8853ee214db88526e2141b884bee212db884a6e2119b802000e206e03601a00a0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030f104081c40d3e207103681a7c40e206f034c081c40de06def037813c05fde07f037813ff81bc09e02fde06702780bff81bc0ce04fde06b02780bff81bc0d604fef03881bc09fc40de04f017f781fc0e206ffe07103780bff81c40de04fe206f033813ff81c40de067e206f03580bf881bc0d604f,0xc770c610c4b0c350bd10b6d0b090aa50a410a1209e409ce096a093b090d08df08b108820854082607f807ca079c0738070906db06ac067e06500622060c05f605e005ca05b4059e05880572055c0546053004cc0468040403a003710342031302e402b502860258022a01fc01ce01a001710143011400e600b8008a005c002e0000) else (0x1b20b904c825f6414209904bec826412e0959904b821c02fae09904b821edc132097043cf826412e087b905a826412ba80b404e025412408400a5a826412a015d505a826412baa09d04c8256d413a09904ae602b013808d04502100198c0a604b02381100870034081e40c20418082040f20718103c81c4083020790388186040fa079020c081f40f20718082040fe0798103f81e40830207f03c8186040fe079038c081fc0fa079bf85e6fe171bf8586fe157bf8556fe14fbf8506fe137bf84befc08003f81e80ec06e02f00fafc0fe04001fc0f4076037017afc0fe04001fc0f407603700fafc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fbf40fa05d01efe81f40da03dfd03e81b40bbfa07d03a80f7f40fa07502efe81f40ea06dfd03e81ec07bfa07d03d8177f40fa07b03adec28f7a07d01f00f60720350168075f607f03d80eff81ec0e603bbc85c6f2161bc855ef2155bc853ef214dbc8526f2141bc84def212f,0xbb50b860b570b280af90aca0a9b0a6c0a3d09e709b80989095a092b08d5087f0850082007f107c2079307640734070506d606a706780662064c06360620060a05f405de05c805b2054e04ea0486042203be035a032b02fc02cd029e026f0240021101e201b3019d0139010a00dc00c600b0009a0084006e00580042002c00160000)) else (if page < 7 then (0x3d817c0b7059029812c036f705b82cc14fee0b905b829fd01780b805a82c8148034f405e02e016a0b204a00d3d01780b805a8290128034f505a829412b7a0b50528257d416a0b304afa82d41660a5b5059829412b7a0b50598256f416a0b3052de82e416a0b3f205d02d01660a204900cbc81740b60598288124032f305d82d4167e60b705a82ceec16e0b5059f702f81600af055029811d7c0b005782a814c08e0177702c015e0aa053023805ddc0be05802bc14c08e0175f82bc14e02fef05f82bc14fde0bf05782afbc15e0ab053f602f01600ad0550290059d80bc05802b415408c0165e82b415608dad055829411bd40ba05602ac14408a0157582bc15a0abbb05782b4157d00b805802a414c0a40445c02c01520a60520220051d00b805482981480880147402e01600a90530220051d00b805802a414808801454829c14a029b1054829c14bcc0b605702a014e0a20135b829c10e027e705b829c10f5e0a7043809f9c15e0a7043db82bc14e087e7054829c10f6e0a9053821ebc1520a7043f202b01500a50510210049c80b405602941440840125a82b414a025e505a82b414b6a0a905280979416a0a9052da82b41520a5d805c028013209604a0222e014009904b0250110018d805c026412c0940440063601700a004c8258110018d805c02801320940440062e414209900cec826412a019,0xfb60f600f310f020eac0e560e000dd10da20d730d440d150ce60cb70c880c320bdc0bad0b7e0b4f0af90aa30a4d09f709c80999096a093b08e5088f0860083107db07ac077d072706d1067b062505cf05a00571051b04ec04bd048e045f0430040103d203a3034d02f702c80299026a023b020c01b60160010a00b4005e002f0000) else (if page < 8 then (0x7403401920c60620220091d00d8068032418c0880247403601a00c90620220091d20d90648127641920c7024f483641920c7d9068832418f920c70628127a41920c7062ec832418e0c5c9063821c08fce0c9063821f5c1920c7043f2832418a045e506a832418bca0cd0648316000c105f02f01700b00504001820be05e02e0140040c105e82e4083820bf05881070417e0b9020ff030017e0ba057027807dfe0bf05780fffc17e0af04fff82fc16e09fbf05b82bc07ffe0bf05b82befc16e0af04fff82fc1760afff05f82ec16f7e0bb05b82bffc1820bf01fff830417e09fc105f82bc07ffe0c105f82bf0417e0af04fe082fc16e03fff06082fc16f820bf05b827f0417e0b7057ff830417e0bbc105f82ec15f820bf05d82dff417a0b501efe82f416a09dfd05e82d415bfa0c105e80f7f41820bd04efe830417a0adfd06082f416bfa0bd05d80f7f417a0bb05afe830417a0bbf806002e416c0b405400e30417209901ce082e4152099b905a82a4133820b905a8267041720b704cdc82dc16a099be05c02dc1640a604b00dbd817c0b805b82c812c036f605c02dc1640a604b00dbd817c0b805b829812c036,0xd6f0d190cc30c6d0c3e0c0f0be00bb10b820b530b240af50ac60a970a680a390a0a09b3095c092d08fe08cf0879084a081b07ec07bd078e075f0730070106d206a306740645061605e705b80589055a052b04fc04cd049e046f0440041103e203b303840355032602f702c802720243021401e501b601870158010200ac00560000) else (0x3f41e20ed036fe83c41da0adfd07883b419bfa0f10768397f41da0eb066fe83c41da0ebfa07703b01d60ca05501aba41920a9034f883a41920a9e90728324153e20e90728327c41d20e7064fa03b01d00e506202900c90007083781b80d80680282000e106f03601a00a00304001c20dc06c0340140060e106f83740c3c00df06d035819c09e02f7f03801be0da06702780bdfc0df06d035819c09e02f7f837c13e05fff06f835c0bffe0df06b827ffc1be0db06bff83841be05fff070837c13fc20df06b827ffc1c20df06bff83841be0dbe006e83681a80cc04e0173f41ba0cd02efe837419a09dfd07083740bbfa0e106e8277f41c20dd066fe83841ba0d5fd06e836c19bfa0e106e836fe81bc0dc06d834819405ae106c8324133b20d50648267641ae0c904cff83dc1be0d7de06c035c1a40c604b015bd81b00d7069031812c056f606f03601ae0c604b015bd01b80d806a8348128054f406e03601aa0c404a0153d41aa0c504aea834c18a095f306d835c1a7e60d5069814fb01b80d0066832818804cec06803341940c40460133b01b80d0066832811804cec06e034019a0c40460133b419a0c5046ee833418a08dcd065831411bba0cd0658317ac19a0cb025ed833419604be806c03401920c60620223601a00c90630310110048,0xef60ec70e980e690e3a0e0b0ddc0d860d570d280cf90cca0c9b0c450bee0b970b400b110abb0a650a0f09e009b109820953092408f508c608970868081207e307b407850756072706f806c9069a0644061505e605b70588053204dc0486043003da03ab037c034d031e02c80272021c01c6019701680139010a00db00ac00560000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x8003fc1f40f607703780fd0007f83e81ec0ee05f01fa000ff07d03d81bc0be03f4001fe0fa077037817c07eff06f82fc0fffe0ef06f82fffc1ee0df03fff83dc1de0dfff07d83bc17ffe0fb077837ffc1f60f7077c041fe0df05fc001fa0fa07a03b01b80bc8003f41f40f407603700f90007e83e81e80ec05e01f2000fd07d03d01b80bc03e4001fa0fa076037017807cfd07d03d01d80dc05e01f2000fd07a03b01b80bc03e7e83b417a07dfd07d82ec0f7fa0fb06d81eff41f60eb06dfe83ec1e607bff07e83ec0f7fe0fd07d82effc1fa0fb06dff83f41f60f3fe07c03dc1e40e606b01dbf81f00f7073035816c076f706b82dc0efee0e706b82dffc1ee0b703bff83dc1ae077ff07b835c16ffe0f707382dffc1ee0f305bff83dc1e60d7fd07a82d40ebfa0f506a82d7f41ea0e505afe83d41e6075fd07a83cc16bf40f607a03cc1a40b20394001e20ee07603a01a00b08003c41dc0ec06802c00e10007883b01d00d005801c3c41d20b1038f883b41d2071f107683a4163e20ef07481c7c41de0e9058f883bc1da071f107783b4163e20ef07683a7f81de0ea073033815c06ef107782bc0dffe0f107781bffc1e20ef057f883bc1ce0afff07883bc1cfe20ef07582bffc1e20ef075fe83b419a0ad,0xe8c0e350dde0d870d300d010cd20ca30c740c450c160be70bb70b600b090ab20a5b0a0409ae0957092808f908ca089b086c083d080e07df07b0075a070406d506a606770648061905ea05bb058c055d052e04ff04d004a1044b03f4039d0346031702e802b9028a025b022c01fd01ce01780149011a00eb00bc008d005e002f0000) else (0x30414e099020809c033e20e104a81c40c2015f106082540e204100af0830412a061020805601080402080ff81fbfa07cfd83ebf20f8fb81dbea0f4fa81d3e20f0f881c3de0eef781bbd20e8f08383c2060ef817bba0dcee8173b2058eb835baa0d4e9834b9e0cee681339604ae481238e0c6e283138a044e0830382040df82fb7e03ede80f3720b8db82db6e036da80d3660b2d782bb5a0acd582ab5602ad482a352028d3809b4a0a4d2809332018cb825b2a0148003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1b80db06d03641ae0d606a83501a60d2066032c1948083f41820818083f41c20c18083f41e20c18083f41e20e18083fc1fa0c18083fc1fa0e18083fc1fa0f1,0x8e6089d0854080b07c207ab0794077e07680752073c0726071006fa06e406ce06b806a2068c06760660064a0634061e060805f205dc05c605b0059a0584056e05580542052c0516050004ea04d404be04a80492047c04660450043a0424040e03f803e203cc03b603a0038a0374035e03480150012000f000c00090006000300000)) else (if page < 12 then (0xfd07083040fa061020f883841820710308107f41920c103e8124083f60c906081ec092041f106483040e2049020f0832418206102481077c1920c102f8124083ae0c9060815c092041f107082fc0e206101ff8838417a07103080f7c41c20b7038818406fe20c105b81c4082037fb07882cc0f6071019f8832415607102480afc41820ab0388104057c20c1055818408202bfd07882a40fa071014fe838415207d03080a7c41c20a90388184053e20c905481c4092029e106482a40c2049014fe830415207d02080a7c416e0a903880dc053e20af05481c405e029f105582a40e202b014e682ac15204d01580a7c41820a7038810404ffe0f104c81fc0e2019fd07882640fa07100cfd83c413207b0388067fc1c209903f8184033fa0e104c81f40c2019f507082640ea06100cf883841320710308067bc1c20990378184033e20df04c81c40be019e106b82640c205700cfd832c13207b025806784196099030812c033fa0c904c81f4092019f706482640ee04900cf883241320710248067841920990308124033ae0c904c815c092019ff06082640fe04100cfe830413207d0208067c41820990388104033c20c104c8184082019df06082640be04100ceb830413205702080674c1820990298104033920c104c8124082019c5060826408a04100cf082f413206101e80678416e09903080dc033820b704c810406e019f105982640e203300cf882bc13207101780678415e09903080bc033920ad04c812405a019f105482640e202900cf082a413206101480670415209902080a4033c20a704c818404e019,0x124011f711ae1165111c10d3108a10410ff80faf0f660f1d0ed40e8b0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x3801580600166b02b00ac02cce0560138059800ac02000b2d81580360165a02b006802cae05600b8059fc0a803f00a3c01500700147002a00c0028d60540158051a80a802a00a33815004e0146602a0098028a802180a3001500400145b02a006c028b405400d00515c0a801700a2b015002c0147f01f8047e0070011f00180047ac056011e7013804780040011db00d804768034011d700b80475802c011d400a0047fc07e009f801c0027c0060009eb01580279c04e009e001000276c036009da00d00275c02e009d400a0027fc07e005f801c0017c0060005eb01580179c04e005e001000176c036005da00d00175c02e005d400a0017fe0fd07881fc0fa071ff07883840fe071030fe83c41c207d0388187ec1e20e103d81c40c3ea0f107081d40e2061f1070835c0e206102bfe83841aa07d0308157f41e20c903e81c4093e20e106481c40c2049ff07883040fe071020fe83c418207d0388107dc1e20c103b81c4083fe0e106081fc0c2041,0xb720b430b140ae50ab60a870a580a2909fa09cb099c096d093e090f08e008be088f08600831080207d307b1078f076d074b0729070706e506c306a1067f065d063b061905f705d505b30591056f054d052b050904e704c504a30481045f043d041b03f903d703b5036c032302da0291024801ff01b6016d012400db009200490000))) else (if page < 15 then (if page < 14 then (0x7f03800fc060f007001c00c1fc0d603f015bc01ac07002b7003580c0056fe06a01f80a9e00d40380153801a806002a6b03500ac054fe06701f809de00ce038013b8019c0600276b03380ac04ed4067015009dfc0cc03f0133c01980700267003300c004cd606601580999c0cc0270133f80fc043f0038010f800c0043d602b010f3809c043fe06001f8081e00c00380103801800600206b03000ac040d406001500819c0c002701033018004c02060010c081fc0b603f00dbc016c07001b7002d80c0036d605b015806da80b602a00db3816c04e01b6602d8098036b602180db0016c04001b7f02d00fc034f005a01c0069c00b403000d35816805601a6a02d00a8034ce05a0138069980b402600d2d0086034c005a01000696c0b401b00d3f815c07e0177802b80e002ee0057018005dac0ae02b00bb5015c0540176702b809c02ecc057013005d5c0430176002b808002eb605700d805d680ae01a00bbf815807e0167802b00e002c,0xb4b0b1c0aed0abe0a8f0a600a310a0209d309a409750946091708e808b9088a085b082c07fd07ce07ac078a07680746072406f506c6069706680639060a05db05b9058a055b052c04fd04ce049f0470044e041f03f003c1039203630334030502d602b402850256022701f801c9019a016b013c010d00eb00bc008d005e002f0000) else (0xc2041010e10108066080840338404201d8202100ec201d00ce1010807e0808403f0807c033f807c02f7407a01dba01d006ed816eec0773e01f9d00edb01df601fb601dd1028d880c6840434404388086880271004c2009c401b080368803f1007c200ff004f80363c01f3c05e00f9e01f007c68036680b401b6807401b3401a005b401a0059600b92029004d2019004c90048016900480172009002c50128016500a8016500680162802400b2802400b500480161c00f0c00b180166005b002f02377e24308dfa2f3da62c9ff03c00fc070,0x68c066b064a0629060805e705c705a60585056505450524050304ee04d904c404af049b04880474045f044a04350421040e03fa03e703d403c103ae039a0387037403630352033d031c02fb02e602c502a5028402640250022f020f01ee01ce01af018e016e014e012d010d00ee00d900c500b200a0008f0077005f0047002f0000)) else (if page < 16 then (0xa7047821e5c11e087a3043c9821e2c10f0e085f6073029fb03b81cfa81cc067d40e6053f6075039f703a81cf5812c057ec0d602bf606b025ef035812fd81bc0d7b40d602bda06b025e7023809fb819c04fdc0ce047ee06f033f50328097a819408bb40ca025ea06d032f50348197cc0e7d606be5032fb02d812fd816c0a76c0a604bf605d02ddd02d812ee816c0a77c0ba05be2061028e102881270814409bc40a204fc2051027d102781268813c09bec07602bf603b019fb01f80eff01d80afd80f4077e80ec057f80f4077c4082031e2031014c101880a7880c405b0406202dc405a029e2031017c101880bf101780a7101780b67011ca023,0x7cc07aa07880773075e07490734071306f206d106b0068f066e064d062c060b05ea05c905a80587056605450524050304e204c104a0047f045e04490434041f03fe03dd03bc039b037a03590338031702f602d502b40293027202510230020f01ee01ce01ad018d016d014c012b010a00e900c800a8008700660046002600130000) else (if page < 17 then (0x1ee0e9073f783a41cfca0c5052fa839418bda0e5062f4839418bda0e9072f983afcc1cbd60e5e7072fd836c1a7b60d3065fd837c1b7be0db069fd83741b7ba0db065ee836c1a7be0dd06df88344193c20d1064e88334193760b3055fd82fc177e20c1058f882c4153820b1054f882c415b820b1056f882c415f820b1057d882bc153620af056f08284133820a104cd082741334209f04cef82fc13f7a09d04ace825411bb40ba04f027012408adb05ddd827f6c13b3e09dd0058028011c08c0446882c744143620a1b1046d082374411f6208fa1047c78236bc11e0879f047821f3415a08dad04e823724132089c7053821f1c12e087a704b821f1c11e087,0x7f107cf07ad078b076907470725070306ee06d906c406af068d066b06490627060505e305c1059f057d055b0539051704f504d304b1048f046d044b0429040703e503c303a1037f035d033b031902f702d5028c02770262024d023801ef01da01c501b0019b01860171015c01470132011000ee00cc00aa00880066004400220000) else (0x11703c81d40e406a0330154084022f806002000f2076034016008203e01c00c0041f60df05f827012408aff06082f01700b00500103f81ee0d603c81df8010006102c01540a003c010007402800ce004001840b805802800f004001d00a0033a01aa0d00648318110048fd07083041700b50580103f819c08003f81d80e205e028013c08c03e0077c038010007903b01a00c205e02c01400700208f043813805d700b5059829414009904b0220031fa0e106c034018206002ec5c0e406a0330190084022e1064826412c0940440062fc0fe06b02a0100079037018407c028bf03f815008003c81b80c205701f00a3f81e008003f81d80e206e034015c0a004f01f00c3f81e008003f81d80e206e03401780a003e0187f033810007f03b01b80bc050027811807c00ee806c035419a0c90440122c41520400177083701b00d005002040f2071d906482a013205d0140077f41c20c105e02e0160040ff07e83ec1cc0e4043ea83241700b504c8258110018ff05c02dc1640a604b00dbc01c008103c8106e415209901b00d3841920b804c8258110018e906c83241620a604b022010e006c6058829812c088043801bf41e80ec07583701b60bc03e53821006c028013ec03541820b50500264110018fe05b02000fe07602f013c07003701780a402db00d705b82d41320940440063fc1e20ec0740340160070fd07883b81d00d005801c2fc0fe04001fc0ec06e030813c07d1702d00e803c01c009002b6016e0a004c8250110018fd07883841b00d506802800c1c80d406603201080440120050018009d00c105802a414c0a404cdc01e008003f81c40d004f0184001e20ec06802c00f2069014df81fc08003f81e40dc06102b80fac00e004001e40c205e0280067cc1a60b3fb07982cfec1e60d3f507982cfd41e60d3f707a83cfac1960abfb07582afbc1d60abfb07783afbc1da0ebef073829fdc1de0e7,0x15bd154c14b5146c141613da135012c61270121a118310ec10bd104d0ff70fa00f4a0ecc0e4e0daa0d130c7c0c260bf70b940b3e0ae80a9f0a3c09e609aa096e091808a8085207ef07b3075006b90656060005aa053904e2048c042903ad035702f3028f021e01ba0198017601540132011000ee00cc00aa00880066004400220000)))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then (0x7003500fa07903081600aa05002200800290007e83e81d80dc05a81f24c0c0033010006c02e013801ae00f004001c40d606802800c2d010807402200f007002400a00300125c0ae03d81ac07c02f010f203501980c805a02100e804401e00e0048015c00df06b033813a061027e082c40e0028a0030010004101f00f0071fe0e105f028013e099043807af00ff07b835c10007903401600714e06701c40bc050027811805ff00a804001e40ec06802c00e00600290130023e015008003c81d00d005801c00c00520260047802b8100071036014009e03e01800bc04de00e004001c40d806102c015c09e0300178083f41b40c105e827812408a8c01840b005701b80a40320148003841bc0d00648280132060bc03e010007903401840ae03801bc001fa0f106802b40f2069014de01fa0f505a82000f206802c00e3f41700b50590290128034fd06e81840bb4003c818408203e01e00a6c007f03c81840b8058028013c0416007002000c205e02e0163e81bc0dc06d83481950007e83e81e20db06682f00f96f8b2609e04e00780392902800c004000e0060022000fd07883b81a00cd05801c3681820bf05b827012408ab083c015808003881ac0a00300168090019c00d404001840b605802b81540a00440100053c41ca0b805a82a4110028ff06c035c1a40c604b015a000fd07d03d01b60bc03e0176f00f804001e40d005802b810406fd00d506803241700b0054822010e0480144001fe0fd07a03981c80dc05e021c0f9f00d404001e40ec07403401700b005502200539c1920b805802a41100870145341e008003881b80d80500185f81fc0e004001d80e206002b813c07d6007002000f206102b813c013fa0f807a03c01d80e006e030017808003e70035010007403081700b00550280110040014c9063821c0ac04ee006702000dc06102f01600a004f023008001d820bf05401fc07e0289702b80dc06d03580c005e0260076683241600ad05002381117009703c015c08003881b807a02f01680980133303901a80cc064021008ba01b00d006482e01600a9044021c090028f807002000fe07903401840b005702800e00410007e83041700b5058028008203f8003f41f40f307602f016a07c8003fc1fa0ec06e02ec16a07c8003fc1fa0da06082e016a0b0050027012408aff06d030417e09c049022ba01700b505682a4110028,0x1b031a791a2219be195a18de188717f1179b176c171516b2164115dd154614af1425138e133812d4127011ff119b112a10d410a5104e0fdd0f860f3d0ed90e8d0e360dd20d7c0cf10c5a0c040bae0b4a0ad90a4f09d1093a08d7087307f50791070706700634059d055404e3048d03f5039e0314027d020c01a8014400ac00560000) else (0x6c634e833809da7c19c04ee046ed07001837783800c1dac1fc07eddc6c7dd86c5d8c69fd8869dd3c677d38675c94623c445fbc405f9c205e9bf05d1b4857d9d44c398449b8b84358143e38103e1f80773b20cf73c18aceb0800202e00f003f81c40d005002080bffc1fa0e106d8340140060ff07883041780b8057828282050018008001c00c0047f83d81700b7053025807e036bf05c02dc16a0b305802a412a0880147f033810007f03b01780a004f02300f805f4f02800c004000e0060022800c004001fc0820380178083fc1fa0f407882ec15a07cf603f01dc0e406a03301900ac04201b008bc41920b805482980512e05701fc0dc04101800bc04c00ee805c02dc15e0a904400a2000ff07883841b80db06c0282000ff07083701b60d80680282920fe04001fc0ec06e02f00fa000ff07883a01a00af0385ec0e406a0330190084022b803c010007103601a00a0041ab03580ec06102c015c09e04900b70035810007603081780b005702801180400169702b80fe07101b80bc04c00ea483580ec05e02c015c08c016bc03e00fa07903b01a00b00389702b80e204f01f00bc04de807c03a81c80d406603201500840340115f81fc08003f81e80ec06b02f013e800c004001f40820380168082000ff06082f01700b00578282e20a803400e00600290120023a01b00c906303100912805401a007003701780a4011b40c105f82bc1380920455c00fe07d03881b80d005002680c32418c0af053025810e006ab03580fe07302f01600ae05502368032418c0c404401e40e2069,0x11df11ad118811561131110c10f410dc10c410ac1094107c1064104c1034101c10040fec0fd40fbc0fa40f8c0f740f5d0f460f2f0f0a0ea60e500dfa0da30d400cc30c390be20b7e0b280a9e0a5509e4098e092a08c60862080b07b4075006df064805e40580051c04c5043b03ca03660302029e025501f1019b012a00d400630000)) else (if page < 21 then (0x9381c80d406603201080457b02d00e803c01c009002a9605a01d00780380120054fc0b403a00f007002400a9e816807401e00e00480153902d00e803c01c009002aee04201100480140060025b4084022009002800c004a58108044012005001800925021008802400a0030012ae0f203d01d80e807302900caf20f203d01d80e807302900cafe0f203d01d80e807302900ca520da03d01780b805b029012afe0ba03d00f807803b01900aac209e02f00f804001f00b003af209e02f00f804001f00b003ac209c02e00f004001d00a0032100a004401800900400140070030010005b8814006002000700300112f02800c004000e0060022c2050018008001c00c0045e40a00300100038018008aa81400600200070030011570420110048014006002000b710420110048014006002000b2f0420110048014006002000b290420110048014006002000b610420110048014006002000b370420110048014006002000b790420110048014006002000b190420110048014006002000b7f0420110048014006002000b0d08160d002843220483400a1f10ee4188044ee071e0b801c71c36505800c22e10cc1b005893445d07401a33c18982800418a025811c08c044005801c00c0046242d504a0052d4047022001c008af80920450048015648ad20920095680450210014004e860f203974307801c38183a81cc0e403501980c9d08e060e607201980c9c58dda0e403264c31182d806d7a0b7a0a805100a0045798ba20a80145d02d2828813c02200f5e82df8288045798b7a0a20115d02d382880456f0b4e09e00f5a62be8270039930c460ba01d5fa2e882b0059b1c1b405a,0x130412ad125611ff11a8115110fa10a3104c0ff50f9e0f3a0ed60e720e0e0daa0d460ce20c7e0bf40b9d0b460aef0a980a4109dd0979091508b1084d07e90785072106bd068b0659062805f705c605940562053104bf048e0450041103df03a0037b035602fd02b1027f024d020101cf01830151011f00ed00bb0089005700250000) else (0x3f81800bf05b82d41660ae04f00faa80d403a01700b0055026806400b5c0a803f81b80d003801b80c005e0290070022000fd07d03e01e00d806803241880bc05402200f80680247e83841b00d006683040c1c20df03f817efc0fe04001fc0ec05e02780dc05f2c05601c80d806a033010807802d014808802400c005001af208402200b4052014006002000bc80ac054029410e02d014f6034019a0c405d027813809204602280997007802000fa071034014005bfc0e907383240fc028bc03e00fa07903b01c40d005802aff037c1b40d6047821c0bddc0da06082c015e0a604e024811c08a0176602b013808d0450213e80f807b03901980c805a0258108074022fa03e01ec0e406a03301900b404201d008a9c0ce03f81b80ae050027811805ffc0f0073033817c0b0057829811c07f03880bae016e0b205302580fe07903b80dad816a0a501b00a404b7807c02000f2074034015c071c80d406602100b40520250110048014006fd07083541a00c906082800c17807c02000fe079034015c052019bc03e010007f03c81d00d005702aca015006801c00c0052023a3035c19206602b012008e0420034a015006801800b4052026002eb83241700a004c822010e018d706482bc152099043dc01e008003f81c40d0050017de01f008003f81e40d005701c00675c18c0a604f822010e006b7859304f02732617ec17403afd06082f81700b00500102ac0d606301fc0e606602f01600ae0550270120084022009002800c004fe07b03801b00d7067031813c09603f815809fb00b805b828013208804380638016a0a503000a404b0006082f016e0b00500103601ae0c105b8264110018c906302bc152096043eb83241820b704c8220031820b505682a414c0880146a83241820b50500264110018a0030010004101e00dc060020a603f41c20dd036014009a0440065e010007903981a00b005702a80e3fc1ec0bb05c02dc16a09601b7e83841ba0ba04f02481152805401a008203701780a40114e084014009ea414e084013cc825c108017f505a81e40ebe20e9034fe83b40db6d03901a80cc064021008a9607203501980c804201151c0e406a0330190084022,0x18de186e17fd176616a71651162215b114f21481142b13a1133d12f41283122d11a3115a10d010460fd50f3e0ece0e850e210d980d350cc40c530bfc0b8b0b270ac40a7b0a1709a60950091e08ec089607b0071906b6066d061605c00577052104cb046804040393032202bf0269020501d601a7017801490127010500ae00570000))) else (if page < 24 then (if page < 23 then (0x4600f205701b80c4032014c9057829812c087023801a000f107702c015e0ad05302340e002e8003c41d60d005802bc15a070fe07c03dc1cc0d605981e6dc16a0ad05482981100288c0260108056025011007002400d005001bc81820ba05b02cc1440990490104033980c105f81c40de04f0264001fe0c105e02bc140040c105f02dc16a0ad05001025c0ae03f81c407602f01680869c108037013c001fe0f1074034016006f02780bf5819c07603701780b00570278118042016f807802000f207603881b80d005802800e00615c0a803f81b807003701780a4048021a703380f606e02f016c0a004f0074001b40c105c02c014009e04a8248114040b803c00fe079038813c060029a703fc1e20ef06701780a004f023003b801a805d0268077c41920b80548290110028fd07603ac1b60d00668310099d80db068033418808c0267f83f41c20df068030417a0920450183fc1fa0e106f83741740920455c01e008003f81c40d804f0186802c014e0a0046021eb4022805200a004f002a010007903401840bc05001c00c005202600cd6804500640140098003c41dc0ec07401c2c00e004001e40c20570278036c00e004001f40f206102a8140041700b0054829811007103480e7a81740af05602ac14408a017c001820be05e02e011ff00f004001fc0f207603881a00b005001c00be980cc03601700aa050026803000bc80d4066032010805a02200900340140068003f41c20dd06082dc16a0920450102fc0fe04001fc0e206702f015c07dae0c905b82bc110087b240920450048014006002592049022810802d014809402400aae05401fc0d004f01b80bc0520199402a00d003701780a40338c0b704b0238110087013801a980e406a0330190084036014009c0440069702b80fe06e01d80c005e02d00764a2c982e814409c0114a015007203501a00cc04201c00c005a0290110048014006002c001fa0c105f02dc16a0a00204a41e007103701b00d005001851819208702b012008e042013c001fa0e106c03401740a004f0248114060d805b82a41400990438063d01780b705a8290128034bf03f810007f03c81c40bc037017df81fc08003f81d80e205e01b80bff81dc0c005b02c015e0a604f02380fe0370177e83d01760b805b82d4148034a603300e205c028013408802d,0x1a631a0c19b6193818d4187e1828179e172116cb1674161e15ba158b151a149013f9137c130b1280121c119e1162110c10a910530fd60f730f0f0ec60e870de30da40d5a0cf60c850c220bbf0b750ade0a6d09e4096608f508ac085307e00770071906b6062c05bb056f04a3043f03db037702ec0296024001cf015e00c700640000) else (0xa0813c092030010006401c00cfe07e83e01c20de06c03401800a00400183f81800bf05e82b813c03e9402a00d003801800a401a008002e501a80b404c02581080440120050018009fa0ec06d834019a08c026012ff81f008003f81e40ec06e03401780b003e01c5501c80d4066032010807402c01580880157807c02000f20760308124070029fe07002000fe07903b01b80c204f01f00665c0ae01d80dc06002f016809801dc80d4066032010806600a0030012fc1700a705002641280880420063bc1740ae05602ac14408ae805c02c01520a204400d005c02c0147c03c018008103081033815c0ac02700c6d815c0ac01b00c7f41e00c005400c6d415a0a90530264110028eb06582c015e0a604700bbc01d00d80680324110070024011400b60078038010007002c015c09e020da05d02841320920457f82c015e0aa053023805dfe0f105b82c015e0a604700bb0016e0af0520264080028e1064826412808802b80dc02f64c1a8054b7857d04f02700c2021c9857d06d828808203d016808803dc20d704c825011008700c7403601a00c9063022008b4e06701b80d605e027813408d7807c02000fe0790338160070029c005b01e4072019fd07883b81a00b003c81a4053fa0f10770324152070ad0128054022810806801c00c005200d0050022500f107483240700300148098011f00e003f81e40e206102b80e0052020f807002000fe079030815c0920380148082c915f41b00b80500258110018e060f003871707801c80e006a03374238b83cc0d4066ce05701b80bc050027811807c030017809a5c0ae03580f806002f013003b8010006102c015c09e04101f00f0070030b0038010006102c015c09e020e106482e013209604a0223741a80b404a8248108014bc03e00fe07903b01c40b0038014ff83bc1be0b805b829812c0368c01e40ae03801b80800320140046c030417009904b025011141027812406002f010003001141038813c06002f0100030011f00c003c81a00c205702080f806e030a003000f206102080f8070030ad0128054029411406801c00dc0600290057f83f41f609e04e02481157807c02000fe07d03c81600ae055014fb03041700b7057825810e036,0x193818d4184a17f4178316f9169615ff15751504147a1409139a132a12d41257120e11d21196115a110410ae10310fc00f770f210ebe0e680e050de00d940d210ccb0c750c110ba00b640b010ab80a1e09ad093008a60840081b07cf0790070606a2061805b4055e05080497043403c3036d030902a5022801c4013700e100630000)) else (if page < 25 then (0x13605b01e40ae03e01c00dc04c0198003fc1820b805782800811605b826406c01e00c005c00d6007001e40c205c02c0140083bb8afa0da0510278138092045016804401e00e00480156f0afa0db00f00732515f41740a201d008803c01cf483c7da0fdf106c032418c0a90440123c41a00cd056828011c088d005802b813c09204401800bc04000c0047f030417e0b603f00fff815a0a503f00a404b0805002200bc05a024010005001c008002ca015007902481040520240044001820bc05a82c0132040ce03881780a004f02300c005e0200060023f81dc0b0055029811c07e0177f03bc1d40e606702b80fdfc0c9063821c0fc06102fff03580fc06102f813fa01aa0d006483041700b504c822010e048f107582f01600af0568290059da8e07de0ba05702ac14408a0157f83f41820bc05c02dc1600a0ff07e83041780b00578280081e00e805c02c014c08803800a2b4031816e0af04c822811000a00378038019c08003881b80d006102f01600a004f0237b03781b00c9060026410e056020600124080009b803f41da0cd04001c40d00500184001fa0f407603701b40b504f024811407cbc835819807602f01700b605802b814009a04400b0033000800060025e01f00f006001e40d006102b8100070037b260c002000780399c06e02f014009e046018008001c00c00453819c07f030814009e046017fe83c41d80e807082c00e10007e830416e0b5058028008203fdf05c02dc1640a604f825806d6106001e40c204101f00e0061fa0da05e82b413c09204553819c06e02f015c09e0490077f030010007f03b01b80bc04101f00e00600208003f41e80dc05e01f00dbfa0f1070836013a060ec05e02b41540a40164a015003801800a404c00d0040016a00a003801800a404c02401000380180088003f41e20e806682c00e16007002000fe06102c013c0416007002000c205e02c013c0412e05701b80b404201800bc04c02200f007002400e00500180096007001fc0fa06102b81540a129030814006002d00e8038011f40de06e03481940ba04f027012408a9402a00f206801b80bc052008bc82a00d003801800a4048008bc03e010007903b01d00b0029a0814009a030016808001c008,0x195518e4188d182917c5171116d2166c1656164015ea1594150b14c2147913ef138b133412aa124711f1119b115210c81065104d0ff70f940f310ece0e5b0db70d470d180ca70c1c0b6a0b3b0ab00a7109e70983092d08bc085907f5079f073b06a4064d060405bb054a04c00469040503a102d50271020d0190012c00c800640000) else (if page < 26 then (0x3681ac0d406982480ae0558003f41e20ec07203701a00bc05802880f8070ff07b83a81c80b705175036819c0cb045016c09fbb8c4605a02100ebf81f00f006081a00c0050024010377164c144042011676326810b3a192c0859d8c960c00210103268300084040e805c02c01520a6052028812408a8003f41f40e6072036c19a0bc05a82880f9e40da06a034c124052f206b03501a60920297903a81cc0e405153c0d0058028012408c0440047f03d81c00d806302dc15208804381800adfc0f607003601ae0ce063029812c08804381fc0ac04f0035200f205802b81540a004f02480a4010005ac05401b00d003c01c00b40520240060023d81dc0e8073831814d9341ac056d706a83041700b504c822010f520a704380d805dae0c906082e016e09904a0223b81820b705802bc10e02ea401e40b005002481180880290045f81fc08003f81e80f206102b80bf401820b0051026412408e046022ad382a014405a01d00a004401eb4e0db0540288074028011007bc41d00cd05681fc0de02fa7033815007f030814008c02f0145840fe05e017808003e016b0817807c02f010007c02d5007203501980c805a01d00a003c01c8003fc1fa0c105b82d4081fe0f105d82c015e0a604700bbfc1fa0c105b82d41600a0a004a01800a804001a008203801b80c005202000b8022c2050027813405e02d0148080011fa0e106082e015a040ab03580ec07502f01600ae05500b0056c20f004001fc0e206802780c3f41e80b805a829013a09901a7f837816e0a004f825811c01ebc03e010007f03c81cc0d005802aef02f816e0a004f826411d560a6035819807603a81b00bc05802b81540a004d0230033fc1e20e106b82640c17807c01fc0f207402c010406f7107002000c205e02e01624c08403300d8050027011001ae014009904a022010801800bfe83ec1820bf05b827012408a03dcb0158072036019808403c01780b4056029011004801800a0034001820b805802800fa03d016e082f01700b705782800810006082f01700b70578283c010007103401840bc05802a814009a02d0105e01f00f504001e40ec05802a80e3e00fe07d03c81a00c205802b81540a0020b083300d805c028013408800c,0x194e18f81860181717c11782171216d316ae1689164a161815a8151d14d4148b144f13eb136112a31218118e1145112010bd1081101e0fc80f570ee60e760e100daa0d540ce30c8c0c350bb80b610afe0aa809f60985093c08be085a07f70794072306cd060e05c50561050a04a6044303d3030702a3024d01f6015f00ee00640000) else (0x2f00f806b02d810007903901a80d006603201600820060024001fe0fa07983b817c07e03be4c2c982e814409e04e008bf810807e0027802100e0004fd07883b81d80e105801c3681740b804c825812809204502200312e057010407603001780b404c00eb003fc1fa0dc06482640f206102e01600a0041e406a03301900b404201780b405602200f007002400ad606602d80f20770266002b80f206e030810407c03801800bc04c00ed605b02a00f20770147802b0082031f8070037c10007903b01a00c2058028013c070020bc03fc1f00f705b82000f206802c00e2e00ff07803bc100071034014009c030ff06b830413e0990477f83f41e40f107783401600a905101c2e00fd076833418008003881a00a00408003fc1f40ee075039017c0b705101fa000ff07e83b81ae0be04f027012408a03f5702b00e2031ce03901a80cc064027010800c004f005702000e2068028013c07c02f0137601f00e406d03501980c804c0160017fc16e0a904c821c0ee03fbc03e01ac0b605602000f206802c01040597007802000e2068028013c05fe00ac04001c40d806802800f005a0240066a830416e09904380635c1920a004c825010e018f004001c40d005002780c005e0200060023c01500790348127e01b00c005a02a014009904a0220070018b003fc1fa0fb060827013208704001840b00500104b815c071027810406e02f014c001fa0f106682c00f2069024ff83f41f60f107483241450007f83f41e20ed07303701aa0bc051021c0f9fe0fd06e83541820bf043eb02d815807903b80b33017a0ac04682281090007403541820b0054826410e08402000a00310007f83e81dc0d705f01fac00ff06f835c10006102c0140041fc0bf03f010407f6007e837419a07903081600a0041f706b02d80f207701b7c03000f2068030815c08203701800bffc1bc0d706482dc13208702b7e83c41da04c0167c038010007903401840b0057028013c0700370106a021c0a8004ff07e83c81e20e806802c01440708003f41c20de06c034019a0a0fe06f81f80c205fa483380dc05e02b813c09200efd07903c41da0e60517002000c205802b814009e0300178080018008ff079835c1aa0c604c82580adbb8afa0a202d010807402200f0073f41ea0ea07302d4145fe0f207883bc1c80a2,0x1a461987192318ca189b186c181617991728169015e01597150014b7148813e4136612e8129f122211a41126109b106c0ffc0f7f0f020eac0e210dbd0d330cea0c940c0a0bce0b440a9f0a3b09d7098108e90893084a08010769071206a1066505f405ab052e04cb048f03eb03bc034c02e802ac024801ff01680105009200490000))))) else (if page < 32 then (if page < 29 then (if page < 28 then (0x2000ff07e83d81c80de05f029c14407eab03a01ac0d0064822010e07602f01740b005702a812008a005f0070033810007103701a00c205802b814009e046ff07c03c01c00c9060021c0f206803081600ae05002000e006e020f8070035819a0c9044021c10808003c81d00e206903081600ae05502780e006e02400a003000b4e06701c40da06902f01740a004f026803ba01ca0d0066832418c0880245801fe0fd07a03b01c00c104c821c10007c03081600a0020b003fc1fa0f4076037018209904382000f806102c0140041d20c905401e40d3fe0fd07803041500a002000c7fc1fa0c105b82641100870420100030014ab03581a00cd064822010e07903b01c40d205e02e81600ae055022d501a807403081600aa04d00a0017c015008403c81a4009fe0fd07d839819a0c9062821f401980bd05802b014008e0450220109fe0fd07d83c41b00d5064822010e048d605b02b80ac029013e602b001a005d006383041600a204c824811808a043eb83401920c404c821c091cc0b605702a014e0a204200a6000fd07d03d01aa0cc056023411408403e7f83f41e20e806802b40e1c008003081600ae05002780c005e02d010002000be20b7054826411008703480a3fc1fa0fb05082701320920457403901a00cc06303001100480200016f20e005402000c205802b813c0700290130090011d00d706803241320870247f03f41c20c405681f8099740b60510278138092045021006c004f807002000f207403081700b005702780e006f0007f83f41e20eb07401c3fc1800b705802a411c071037813c0814808003f41c20c004c81a00c005802a81400920460206f036817c0ba05b828013809904902381157007f83c01de08003881a00a00308003fc1820bc05b8280132040f605f02e016e09604380d804f0007f83841ae0d004c8182a0108049004ff83f41c20dd06082c0132092045021c0815606b01e40bc05802b811806e016ff070037c0c005f027f882c405c02cff07e83c41dc0d005681c2000fd07083401920ba05002781320920450183581a80cc02b012408b4e07f83c41de0a802f014008c0280074001fa0e106a8340132060fd07883841aa099030660210098004d005f82e01600a7050027413208804382100310007f83f41e80ef07603841780a004c821c0f9500840140012f210007e83841a80d004c81d00d006002c01540a00490220050011fe0fd07083681820bd04c821f80144084030001338198051024ff83f41f60d606982480a54c07e83c41da06102a814008802c0067f83ec1de0a004f826411c087,0x1d5a1cdc1c101b6c1a94196118d6187317b416f516b9165615cc14f31482143913d6135912dc1293126411e71191112e10a3104d0fa90f460ee30e660dc10d6b0d150c980c010baa0b2d0a7b09f10980091c08b90862083307a9073806ef06c0066a05d20589050b04b4046b043c03a5030d02de020501a20166013700e100630000) else (0x4001fe0fd07903c41cc0e406802c0144070f007001fc0f2071030816009e0300148083fc1fa0f106802a0082031a003fc1800bf04001c40c204101c7f82fc08203ffd07882f015a0a404600b3fc1fa0f707883901ae0d005802880e1fe0fd06082dc15a099b004001fa0fa07a03b01c008003c81840b00550280082000fd070836c1b00d70680283241820b8054829011007903881a7fc1fa0d706483001320600207f835c17c0af050027c133bb0afa0a202100e804401c8003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e6072038c1c40e006f83781b80db06d035c1ac0d506a034c1a40cc06583280b2a083e01c00ce05b02000f207403081600ae0380105801c00ce06602000f206102c015c0aa050020d801c0080030816c0b005702a8143a01800b805b82a411004001700a2c00e006b035019c08003081600a80208003f41e40f107703a01cc0d0058028ba01820a905202641100288003fc1fa0f1077032417c0b705802880fc070b004001fe0fd078835c1920be058028810007e03801840b00500107f83f41f60f106482c01440708003fc1c20dc068032414009f04cd581ac076030816c0b005702a805af015407c035010007903a01600ae0550238110070014e0607903b81c80d406402bff83f41e20ec07083541920b005101f00e1b00d40680330192097044021c108048d806a03401980c90630220108048e406a033018a084ff0788380152087030010407e0379702b80e204f02080dc05e026e006482a4132087030015805dc00c0054829c108080038818009e04101e00e006e030fd07883b81a00b805802a414c08803c81a7a01aa0d006482e014009904381200312e08003fc1e20ec0700340160070030010406e0298003f41c20c906082a013209704902100f20690247383601a00c9054822010e048f006602000e206b028013c09a0440180032000ff07e83841b60d806802e814009e049022bc01980c504201c008b0007f83f41f60e806e03601a00c905e022010e07c0244001fe0fd07603981b80c505e021c0f97007e83c01da08003881b80a0030fd07883a01c20b0056028012a08e0450220108070f007483240f2070034f0303901a80cc064e060e403901a80cc064b805381e00ce04001c40d605e028013c06000ee806082dc15208804380a00317007802d815c08003881a00a004f01b5801fe0d706482dc13208704001840b00560280082820ff07c03801ae0c904c821c10007903401840b005001c0082520ff07c03c01c00c904c821c0f207003401840b005002080e006f7007802000e206b028013c06002db003800f206102c01540a004202080fc05e02200e00480140060027402dc1600a904c822010e028b803c0100071035814009e04d0185b02b808203f00fdf02c015e0a604701c40de04f,0x203b1fb01f261ed01e5f1e301dda1d5d1d141c621bfe1b8e1b2b1ad51a7c188417df174716d6166615e8156a1514147c13a3134012cf125e11ac115310c9104c0fdc0fa00f300ecc0e690db80d2e0cb10c0c0b670b040a7a09e2099908e7086907f80754070b06cc068005e8058505070462039602bd024c01730110009f00630000)) else (if page < 30 then (0x3c41b00d406603241520880438210090028d603c81780b005702300e006e02000c8050011fa0e4070837418a084fd078832415207f037813fa01ae0d006482dc15209904380a7f81f00ef06b02f816e0a9053026410e07f03c80daf81700b705302580fe07903b80dbc015c08003881a00a004f02080dc05e029f606f035c192099043815bf81f00f007003241800a904c821c0fe07903401600a004001c00dfa01920c0054826410e07f03c81dc080028b883fc1f00e0064830013208704001e40d0058028013c0800380107f83e01e00e006483001600af054826410807903401600a004001c0083a01c00c906002a413208404001600a004001b00c005e02800cff03e01cc0de06b832418c0b604c82580ec056fe07c03981bc0c906302d813209603f01e40ad920b6054826410e05601b00bbf81c00df069833813c05ee806302dc152099044021c051fe0f8070030010007f03c81a00c20580280104070030ff07c038010007f03c81a00c205802800fc070020f804001e40d005701c00dc04001900a0023fc1ae0c905c02a413208704201e40e206902b00a3501980c50528213a01700af054828812408a04380a3f81dc0c005b02c015e0a604c825c11c08703f80dc05dfc0f0070033810007f03881840b0057028013c09a03701800bc01d7107f83e01c00d7064826410e08003c81a00c205802800e00417e07f03bc10007f02b813c082037f807803801ae0d006482a413208704001fc0f207603001600a0038c005701e40dc061027810407c03801800bc04dfe0fd07883bc1d00d7064831818a0b0051026412c084038015b801ac0c704001d80c205802b814009e02000b6b83401920a904c821c0f2071034ff03c01d00d7068032413208403f01e40d3e00cc04001c40d005c028013408802df007002000e206803081700b0057028013c05ff00d604001e40ec07403401780b0057023005abe85801c00da060028813c09c04001700b005702a8140081fa0e106f83681ac0d0060827013209204501f80c00560147883601a00c906202200f2069014e4c2de836c14403a0117e83e01c20de06c03401800a00400182ac0d603f81d80b605802b815402d0007f83e81ec0ee06d030413809204501fab815007f03701a006e02f014806401df00f004001fc0f207103401600a003801b80be000ff07883b01a00af0387f83f41e20d005781e40d20298003fc1f40ee06f02dc0fdf00e004001fc0f207403081600ae05001c0082c20d603b01780b0057029005a000fd07083601ae0d006082e01600a004f025412408a020720330190096042015808802400a00300132696f8b260da05d8270085fa0f106002640c00540207e83c41d00e105681c2c00fd07883b419c0ac03f81e40c205802a8140058020e806c035c1a00c904401a408ffc0ef07001fc0f206102c013c082037fe07001fc0f206e030816009e04101bfc03000fe07903881a00c205802080e006fb00c906303100f2071034fc03000fe07903881a00b004101c00dc060020,0x225e21d4213d20f4209e202e1f8a1f1a1e901e3a1d621cd81bff1b1a1a4f19b8192118be18681805175416b016261582154614d61425134d12811210113810a10fd60f3f0ecf0e450dc80d310c9a0bd90b1b0aab0a5f09e2097108e6086907d2077b071806c1062a05c60507047e042503cf038602d4027101f4017700ed00970000) else (if page < 31 then (0x1b00c105b826411008700c6b832414c099047021ff81c00df06b03380bd7e07f03ec1c20c104001fc0ec06102f010406f0007f83f41e80ec05e027813809204501f3fc1b40c105f82d4132095049022a520ff07c03801ae0c904c821c10007903401840b005001c0067f41e00d506483040e0060fe07803241820b7054026410e07f01700a3341920c1056828011c088e006a02000e806102f01600aa050026805000bc008003881840b0057028013c05e0200060022fe0f007003380fe07903881a40c205802b814009e04dd7068032415009904381e40e2069fe06702000fe07602f014009e04601b80bff81c007f03c81c40c2058027810406f7107c03c01c00d8067032416e0ae04382000fe07903881a00c205802b0140070019b082b80fe04f01f00c005e026b003e01e00e006c03381920b7057021c10007f03c81c40d006102c01580a003800cff03e01e00e006702b810007903881a00c205802b8140070020d706a032418c0a9052826410e08403c81c40d3e00e004001c40d006102c015c0a004f0178083e01e00e006b033815c08003f81e40e206803081600a00380107f03e01cc0de06c035c1920b604c821c0fe07902b70033816c0ae03f81e40e206102b814007c0380130066c00fe07e83b01c00d0062030417e0b0056029811a08704202000fc07103781840b405802b813005c01cfe07c03c019c0ae04001fc0f207103401840b005702800f80716007f03b81c00d606a03301920a604c823810e08003081780b00500277c03c01c00d606a03381980ae04001fc0f207103401840b005001c7203881b40d406602d010807402d01100780380120057e83ec1e609e04e021ff81f00f007303801b00d7067032418c0c105b02b813208704001e40e206803081600a004100cd841e00cc04201c008802400c8052c00e006b035019c0cc04001e40c205802b8140083f00e006c035c1a40c6060826412c08003c81a00c205802b014008203800cfc03c01c00d606702000fe07903881a00c205802800e0060020fe07c03801ac0ce05b02000fc07903401840b0041e407082d01580a5051026410806100cfe83841920c1054826412406002077033817c0b0053021c09c02efe06002000fe07a03881780820380178083fc1e20b7057829811c02efd078834018007f03c81bc0d204f02000a6c00e006b033810007f03c81840b00500105581ac07602f016c0b005702a811b2418a0c0022810000dde0ea073037c19c0ae03fd041f00e006b832413208704001fc0f206803081600a00380104001c20d806802800be057027d3821c06c029013eb83241800b7044021c08002ef807083241800b6054026410e05601c00d80314e08701b00b804ffc0ce04001fc0ec05e028013c08c041017de029c0f806702000f206e03401600ae05002780e002e00efe07c03c01c20df064830015209904381fc0f207103401600a004001c00dc05c028fe06482a413208703f013806ddc0be05782a414c0870176c03501a00cc06483181520880420123b817c0af054829811c02ebf03f819c0ae04001fc0ec07102f015c082037fd07883a01c20c9058029c13208704201c0031fa0f107403841920c7058026410e0840380063f81ac0c9063830016c08703f81e40e206102b0104070030,0x254124eb24a2245923c1233622c621fa21a4211a20c4202d1f961ee41e741dea1d6d1c601bfc1aef1a24198d18f6182b178716d6158814bd13d712ff124f120610d310620fbd0ecb0e000d5c0cdf0c6f0c0c0b820b2c0aa20a1709a6095d0907083b07d7079b073806a1066505db051c041003ad035702da028401ec015500be0000) else (0x2f00f804001e40e606802c015c0abfa0cd05a82741335406a01d00e605802b8154088014ddc6212be830014405a0200072f40ff07e83580fc07c03b01d00e605e02d01600ae05501d00c802d2f06b03501700b5050026411008403b01d00bc05802b81540a404400c7802b810007103701ac0a004f01800bc05a02600770307c03c01c00d606683241700b5057028013208703c81d00e206903081780b005702a813c07003701800bc05a02600c003800b2e078038015c08003881840b005702780f807a03001780b4041700b5050026411008402a805c02a0058003f41f40f405e01f00dbc20c905a826412c018b0055825c0e006483001700ae04c821c10007f03b01d40dc06102c01540a004001b00c004c02100c7f03c010007f03b01c40d005e02800dc06002fd8054028013208804381e408203901b00d2ac0d603b01d40bc05d02c015c0aa016f807803601800b5054828013208804382000fe07903881a00b005002000dc063fc0f006b033015c0ac05402000f20710340178072037d805a82a0140099044021c0f204101c80da500b7054029c10e06801c00c0052008d0066032418c0c105c02a411008403c81c40d3b00d0064831815208803c81c40d37807c03801bc0c904c821c10007903401800b004101bff0300102079038ff035816c07903bfe83b01d40e607203701780b5051027813808703e5c01e008003881a009a02df805402000f207603401600700300148090011fa0e106082e016a031014f803601a00c906302a0110079034eee2be82880b404202080e8044021fd07c032413208703c816006bfa0f1068032415009903001300510007e83841a00cd06482640c10007e83381920a804c81800a2028ce06601840a3c00ce06601800a3fc0c004081e40c3800ae03f81e40dc061028810407002f0137f03e01de0d605b82a414c09904381fc0f204101f80db0015c07f03c81b80c204101c00c005e0260074001fa0f106803301920c605802a011008403c81a40900298003f41e20d806a03301920c1054026410e07903801a40c1e20d806a03401980c90630220108048ff07e83c01c20c904c81c00a3aa0cd0648318132048a0030016c0ae04001fc08203801b0082a010804401c00c00520260120050018008002f603a41920bc05802b414c0a404c825810e04900cff83f41e20e806a832418209904382100f80700247f83f41e20e706482c0144070ff07e83841a00c906082c01320920450180081fe0fd07883841b00d506082f4132087d8068032418c0c4044015408a005b004001fa0f107203801a00cd05e02c014408003c81c00c205802a8140083e20ef03f81bf0417e0b603f80ffd81b00d7069032412c08702b6a83401920c605402200f2069014ff03d81ae0c904c821c0fc06102f815a000fd07883b01c20dc06482f01600a203e01c2000fd07883601a80cc06482c011008403c81a4053fc0f804001fc0f206e03401780b005701f00e3fc1fa0f807083701920c1054026412408a04001e40d004e02000dc052019,0x2282221121d5216420fe20251f3f1e9b1cfd1c311bb41b5d1b1419d3193c18b218341735168415fa157c14e5147513c31387134b12a7125011b9116310f31080101d0fad0f490ed80ea90e6d0e310da70cf60c5f0ba00ae10a640a0109b8093a08a307ff075b06f8066105e4057404810452041603b3034302c6022e018900f20000)))) else (if page < 34 then (if page < 33 then (0x1fa0f305a81f00f6072035016807403401980880257f06002b810006e02080f807002f0137883241700a904381a404ffc0c003f81e40dc06102b810407c0380187f83781ae0c905b02b8150099047021c0ac029bc03e010007903401840ae037014fe835018a0bc05c02d413a09904200d2f015607c035810007903401840b0057029013c06e0278003f41f40f405e01f00c205dfd06a033018a0bc05c02d412808401a7803801ac0c906082b81500a0047022010007f03881a00c205e02c01580aa029013001be01e00c905c02d815c0a8050026411c08704001fc0f207103401600ac050014e8032415009904381e40e206902b7f03e01e00e006b035016e0ae05602a013208703f81e40e206803081600ae03f01800bc052026b704c816807403600f0070030017009002800de00e006482e015c0a8051028013209604902280fe07903881a00c205802b80fc0680289483e01c008404001e40ec06803081780b00550148090018005f807002a010007f03c81a00c205802b8140070030014809bf81fa0f807803801780b605602a00fe07903881a00c205802b810007e03401800bc00d698afa16007002e016a0a004c825811007f03c81c40c205802bff038015c0a803f81e40e206102c015c07c02f014009bf81fa0f007003581a80c606082d41620a804c822010e07f03c81c40cc06403081600ae04802200dc050005b883f81f00e006b032416a0a9050026410007e03c81a00c205e02c015c06e016fe07803800fe07903881b80d006102c015c07dfc0f004001fc0ec07103401780a003e017fc02a010007903401840ae03701780a4011e00d8060826411008703c81c00720299381e40ea07203501980aa0420115fc1f00e006b01fc0f207603401840b005702a814002dbb8afa0fe07c038013209704381fc0f206803081600ae055028010807c03801b808bf815c08003f81d80bc04f01f00dc06002f0137e83e01e00e407003401820b605802b01500a204e0264128092047022810807f03c81c00d206102c015c0aa050022010006e03400f007002dfa0e506282f01700b504a00d3c01a80c9062830417e0bc05b02c01500a705002381100870380096c00e004001d40c205e02c01540a0015e8068032418c088034815408a005d506482e016a0a004c825bf41e00e1068032418c0c105a82640f20690206e02f016a0a004e826411801c8003f41f40cd05e02d40f207502af903a81a80cc06402d015408403a01100780380120057803801ac0d406302e016a099044021c0f207603881980c806102d81600ae055024011006002f0168017fc1fa0e006a033018a0c105a82a013208403c81840b005002201040680289482100ea05d02a8090018008002dc02d414009904b02200aa015002c001fa0f007003501980c505e02e016a09904201e40e006102c0140082034fb07003741a80cc04e0173c019a0c9060828011c08803800a404a005b083c015008003901c40d0066028010807003001680a404c022009002800de00e003c81c40d006102c015409a041016cc816a0a504a81c807403401980880256008003f41f40f007002f016a07903801840b004d020ff03e01cc0de06b832418c0b604c821c0ec056e1064830417009904b01840838c0a804c822010e03601700a2500bc05401f00d005a01e80e807003401800a403c01c002eee2be82880c205d02a810807402200f5a705402880b404101f80bc050022fa07b03d01e60d205b82d40e5dc0be05d82bc15a08e0177802d015007903480d3541920b50548280132018fd06683241800b504c81500817007e83c01800a904c82000d006102e8134080034,0x295d28b9283b27e5275b26c4265325d6252424c02443232a222b21bb20881ff11ed81e0c1d4e1c351b671ab6195c185c17c5173b16b1163415c315111402136b11a91146106e0ff00f800f2a0e930e300dbf0d0f0bc20ad00a5f09ef08fc08a6081c0729069f0621056f04d804750412035302d3026001fd01a7015e010800a50000) else (0x1fc0e006b033816c0ae04001e40e206102c010406e026b082b80e204f01f00bc04dfc0e006b033816c0ae04001e40e2061027010404dfc0e005a01e40dc058027810406e034fd07c033c19209904381e40b1ac0b605a01e40ee0348003f41e20ee068032418c0b004402100f20698003f41f40ec05e02d40f807903afe83c41d00d4068032418c0b805a828013a09904b02100e2034fd07883b41c00a804001c40b0055014008000bd00d006483181100550228017801980a804001c40b005501680a00400058003f41f40ec05a81f00c205dff07e83ec1e20ee07303241440708003f41e40f107703a01cc0a203870033010006c03081600aa050026811004000cf607703a01ce0c6057821fa01c80d0066031811008401480271282e8075844168034bd20ae01762505b00db901a00cc064831815209904201e40e2069e807203401980c906302a011008403c81a4053ba0cc056023410e00c8003f41e20ee068032418c0a804402100f207003480a7f41e20ed07403501a00c90630220108048fd07883b41a80c50427f038015c07f03c81b80c205701f00c005e0268003241820b805a02c01320920300100069ec0d0064830416e0b404c823410e05602080d3f41e20ec07083401920c606082d413208703e01c0090018fd078830017808c02000a404a005f807002a010808003c81d80c205e02c015408803801800b4052026002f883601a00c906302200f2069014ff03c41c00d006482a013208704001fc0f2071034818407c020c6054026411008703f810407e028f405e02d41640a404c80d3e01e20dd06c03501920c005a02a014009904201c409203801a4a42000fd07d03e01c20dd05e02d40f807903b01a00b0050026811007000cfd07d83981c80bb0516ee2be82880c205d02a810808203f017808bc41d20c9060029c10007f02080e005e0290100022000fd07d03b01d40e605e02d414407ce006a02000fa07903081780b005502200535c1a00c904c821c0aa045002fc035010007d03c81d80d006102c01540880149402f015007f03e01ec0e4066032010807a03a01c00d0060029013008803c01c009002800d2805400e006002d014809800b2805e02a00f807203501980c804201e80e807003401800a404c02200e0048014006fe07002000fe07603701840bc05802800f8041580aa03901a80cc06401d00b0056022b405601c80d406601a00a404a022009002800dfa0f107703a01a00af0385602a0082031f807b835c16e0a804001e40d005801c00c00520260047e83d01a80cb06282e016a0b204c823411408401a7d01f00f606a02d015c0aa05301d00780380120057f035817209903f81e40ee034b9054026406c0340147e83c41a00c906303001700b505482641080710300103f81c008003f81e40dc06102b814007c020f107403841a00c906302640e2061e806002e016a0a9044010006202f,0x20e120301fd91f351eb81e551e0c1d741d031c381ba11b3e1ab41a5019e0196f18d81882181217ed17c817a3177e16f4165d1614156214d8148f13f8136d12d6121811a810c310530f880f180ec20df70d040cbb0c2e0b8a0b0c0a820a1f0988086107fd06f0065905dc054504ef04c0040f036b02c70264021b016a00e000700000)) else (if page < 35 then (0xf806b033810808003c81d80e205e02c015c0aa04f02300e005e02400a0030010005f007003381920b705a026410e08003c81c40d205801a0083fc1f00f0070035c1920b8057826410e08003c81a00c205802800e00600290104a01f00f006b83241700af04c821c0d003801800a6520ff07c03801ae0c904c821c10007903401840b005001c0083601a80d0066032418c0b6054022010808003401840bc05802b814009e04101b7f836816e0b5053027813809904b0248114036ff07e83e01e00e106e032416a09c04c821c10007c03c81c40d005702800e0061fe0fd07803841920b805a82a413208703c81c40d2061ff07083681a00af056829813c08e044021c05df00f006602d815808003c81c40d005c02c015c0aa04f0268108070036018008802400a0037f82ec15e0ad053023805de00ce04001c40d005e027811805ffe0bb05b82d414c09904b00dae00ff07802f81760b40568238100071034013c068030ff07e83e01e00e106482a413208703c81c40c005802080d8061f00f006602000f207103401700b005702a813c09a04201c00c005a022009002800dfe0bb05c02dc16a0a904c821c06db00d406803301920b805a82a411008703c81c40d3ba0d806a02d01520a004c822010e03601a5c42000fd07d03701780b504001f00f206802c00e3fc1fa0f007083541920b5054826410e061ff07e83c01cc0e1066832416a0af04c821c0f9f00f006c03401920c605782581100870340123fc1fa0f007083541920b504c821c0c2019f006c03581a80d0067032415008804381e40e206903081600ae03801b80800332805e02a00f806802d010807a03a01c00d00600290110078038012005001bfc1fa0f0073038419a0c905a82b013809904381f3e01e00cc04001e40ec07103401700b004f026811007003001000300114c06601bc0b8050027813408800f0067803601ac0d4068032415008804381e40e206902f01600ae03801b8080033f00d6067032415009604381e40e205e02c015c09c04101b80c0033f00f006c03401920c605a02a412c08804382000f2076038816009e03801a00c3e01e00b405702000f207603881a00b005002780e0068030b7c0e106e83501920b404f02701320960438154082021009002b6016a0a004c8258110018e004001840b0057028013c06002f0128080010005b805a82cc1520a604c825811e0880140062800ff07c03801800b7054826410e08003c81a00c205e02c01400820380187403601a00c906302dc15209904381e40d36c07e81f00e006d0350190059540a604a01fa0f807803801a80d006483181780af054025811008704001f00f207603a81c00d205e02e016009e04801c00dc061ac0cc03b01780b805b02c015c0aa05002781340880160064001fa0fa07082dc16a0b304f025410e07cff07082dc13e099043fc03c01b00d006482dc1500a7044021c0d0048ff07e83c01c20c905b82d415009904381e40e006002c013c0820300107083581980c905c02d413209603c81780b805802b81540a004f026810406e030002ec03501a00cc0648318152088042015c09e047fe07e83e01e00d106482dc13208703c81c00b0041fe07b03801b00d706703181700b704c825811008703f815809e018d706482dc1520990438063f81c00d606702b810007f03c81800a004f0230107f81ac0c005a02b810007f03c813c08203801a0083f81ae0c906002fc1740ae053022010e03e0037f03e01cc0d605f02e016e0a604b01d806dfc0c004001fc0ec05e027810407002f0105e41800bf03f81e40c204101c00c2520fe070037c10007e03081600a0020fe07c03c01c00cc058026411008703f81e40e2058028013c08203701a00c3c015c080038814009e04d01f00c005e02d0137f03c015c08003f01c40d004f02080dc053f00f004001fc0f207103401600a004f01c00dc061fc0f8078033815c08003c81c40d00580280138070037,0x2c902b842ac629c729222856275726c025c125102479235322fd228d222a217820ad1fa11f311e8d1e031d5e1cd41c3d1ba61b1c1a1d192a188617a1172316311559145a139c12ce127811d4114a10570fcd0f690dcd0d0f0c840c3b0ba40abf09b3091c087807a0074a06a60602056b04e1045703e60368027601df015500b10000) else (if page < 36 then (0x7f83f41f00e106483001680a804c821c0c205601c00d3f41e20e106482a41320870380184053fa0f1070833819209904381c00c204e01a00a36016a09904b0220082021bd00e106d03581a80d006603241760b5057028813c09c04c824811408703c81780b805802b815409e04d021010406e03001700a4044012005002000dc20d606a03401980c905a826410e07902f01700b005702a813c09a04101b80c0052008002ec03581a80d0066032413209704381e40ec05e02c015c0aa05002780a4010005f107083501980c905a826410e029004f883841b00d406803301920b504c822010e0840240063fc1fa0f107083741b40d606a03301920bb05a02a013c09c04c821c0f2070034016009e04101b80d005364c1b40bb05a028813c09c01a59306d03381760a204f027009df00c004001e40d005802b810407c0370180083f41e20ed07403601a80cc06482a011008402e014009a044018008001c00cff07e83c419c0c9054826410e070034018008203801b80d3f81de0e006702d00f206102c010406e034fe07c03241800a804c821c0fc079034018408203e01b80a6500d706482a013208e04381a007003701800a4011e20e106482d415209904381840537e07f03f41e20e006482d41520a004c821c100070030013c08203700c7f03f41f00f1070032413208703c81c00d006002c010406e0288003f41e80f307603841be0d706803241880bc04e026410e019a8034014009e03801b80c005e02901000300110007f03841be0da06c034019c09904b821c0fc04f8003f81c20df06d03501a00ce066032416a0ac054026410e07e034013c070030014fe83e01920c004c821c0f206902c010406fc00d606002b80f206e030816009e04101f00e0060026ff07883801ac0ce06002d015208703c81c40c205802080dc069fe0fd07883a01c20c904c821c0e206102400d0051e20e8070832416a09904381c40c3fc0fd07883381920c005a01e40c204101b80d0060028ff07e83d01e20ef06483181780b505702a013208703e01e40d2034014ff83f41e80f1077032417c0bc05a82a013208703f01e40e006901a00b40530007f83e81e80f307702f81780b505202640fc034b003f81c00d604001840b004f0107f83f41e20e407003241800b0057026410e07903801b80c2058028013c08203e01c00c004dfa0f1070833819209904381e40e2069030016008203701a7f03e01e20e006482e015209904382000ec069030013c07c03701800a3841ac0cc06482d415009c04c821c0ec05e02e01600aa05002781040740280108032000fe07883b01d00e6072837c19c0ae0387f037c1b40ce04c825c10e05efe07e83c41c20df06c035019c0cc06482d01500a004e022010e07903801a4069fc0fd07883a01c20df06c03501a00ce066032418e0a004e02381100870380120019fa0f107403841920a904c821c0e0060fd07c03c01920c004c821c0f2058020d801fe0e006482dc15009904382000c2058028013c050020b803fc1fa0f0070032416a0a804c821c0f207103401840b004f02080e406c03401850025c0ff07003001700b705a829813809604382000ee071030013c08203801b00c380158060014809400b7907002f015008003e01a00c2058028010807a03a01c00d0060029011008003c012005001abe83f41e80e005a82a014409904001f00ea07203881b40d406602c010807a03a01a00a004402000f0017fc1920b705a82a413209604381e408203901b00a3f41d80eb06803341880ba04f027012408a0267003500f206102e01600aa0520280110082014b083500b805802a8148088014e004001c40c205802b813c05e02000a8017fc1d00b805b82d415209904b022010e03601400637715f414405a021010407a03a016808803d80079038818409e04101b80c005e00c00457d07e838016a0a8051026410007903a81c40d406902c015407a03a01a008003c005ddc5a505402880b403a014007ba01c00c906302e016a0ae04c825810e08003c81d40d406903301900c205802b814009003a017008003c01ce8064831815c088034815408a02e002e002b810006e02080f807603801800bc05a00e,0x2f472e962e192d822d2c2b4d2a27292828ab27fa26ad264725e1254a2458239a2310225221ad213d20571f8c1ec01e291d841c771bed1b3c1a7119cd195d18ac17c716d5163015bf149913db12f611ea115f10fc0ffd0ef10e740df70d380c2b0b1e0ad509ae085e07ba0723068c0628059e04fa046d03e302d4026e011400970000) else (0x3fc1e20be05d82c015e0ad04380bbfc1f00f107083581a80ce06603241760a904e026410e07903881a00bc05802080dc069e20e106482d415209904380a0031fc0f807883841be0dd06a03381980c9060027013208703c81c40d005802080dc069fc0f1070837c1b40d4067032413809904381c4093fa0f8064830013208703c81c00b004101bc001fe0fd07d03e01e80f307703901c00d6067030016a0af05602a013208703c81a00c2058028010406e03401800a68210007f83e81f00e005782000fc07903401840b005002780e006e0208003fc1f40f8077038018007903401840b0057028010406e0308003fc1f40f8077038019c0c906002a013208703c81a00c205802080dc060028ff07c03801920c005702a013208703c81a00c205802080dc06002f014ff83e01c00ce064830015c0a804c821c0f2068030816008203701800a3fc1f00e006703241800b4057026410e07903401840b005002080dc069fe0fd07883841ae0c905a826410e061,0xb860b1609fd098d088107dd075305de04f8042c032c02470162007d0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2318 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (8374+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 8374 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 8374 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 8374 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 8374 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 8374 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 8374 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 8374 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 8374 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 8374 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 8374 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 8374 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 8374 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 8374 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 8374 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 8374 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 8374 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 8374 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 8374 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 8374 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 8374 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 8374 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 8374 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 8374 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 8374 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 8374 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 8374 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 8374 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 8374 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 8374 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 8374 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 8374 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 8374 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 8374 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 8374 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 8374 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 8374 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 14, refAt (2304+i.val) < 8374 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2318) : refAt (i) < 8374 ∧ rawSeed (i) = rootMask (refAt (i)) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8374, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2318) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8374, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2318
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b3033b80b6413260e85839c830060f4e0c0086b1c1fe40fee07fb030f818cc0c9210d9034281a940d42067508f58278c0e7207a7039982894141e014705a2844ec13790d1d8849821640fea0809032f842240cba0d8f07dd83efc0cb60669017a82a5c1bb20119039c847e409e211e5059f42e2e10b20809035181ad40cce02f5085d82b7e100e1164854ec20440ba70845041240e560fea07f7056f4033e10120431041e8365c183a0859028383ef412b20a8908d48033c235a0e8f084983f8c0fea01b1032f842240ce20d8f07dd8196c01ae02f505568086c15ea0dd9039c83a2c23f207210618406c61512085903fa83abc217610c9071f80fa4236100d7832f819c40cb6066b017a80b4c04b601b308fc8443a019f0a8907478141c10b207f5033381b6c0cf601eb07c2842ec0e66081708d5402fe234e10f707e081fec015211cd090880b740f2e00bf03bf81ecc1d0a01b101ca8174c0bd60501024584024171606e70067834cc241a0e79027e813e404ce0d628067c1fec234e11cd0908802fc1f8210f7005483a14036205d3016e81e5c0efe07b301ca817ac20120b8b0373834740da6063b03288189c21ae0feb024581404108a0811042c81c4c094e047d023a811e40cfa10df05c4839e4153a099300678035c06a603a908ce80c9412a608cb09078338221bf02850906809cc119602670798c0fa421bd0d1d824581404108a00a9074281ecc0efe0797016e8216401aa020f05c4808e4241a022f069982a1c094d0b8b824581404108a077f0054821640ff60d1d05c58345c24160e770699813241e6204a70885c0c941a1510d783518345c0d4d100987f58174c234e10f7005484734242202dd03cb802fc0efe07b3074283f040362039502f58122c0a020811042c81fd40ff61177070783df41cf20b670693801241a66072906e143fae0ba611a7087b802a4239a1211016e81e5c017e077f03d983a141f8201b101ca817ac09160501042c81fe40fee07fb04048199c0cba1209068b834cc099604cd03358370c17a2042d017b816b4227105eb840881fd4101206ed06bc819c41a2e0723037d80f9c05ee0b2907be82d9c064a0049088583b820ba7039507e0843dc234e11cd0908802fc01520e8500d881ecc0efe0797016e821640fea071303fd8174c0a02120509018481c0d1e061d032381a2c0c620d170349845dc1c1e0b89073c82a74019e00d701d4817ac1e1b0dc3077dc34cc1caf049b0693417ae0f660dab030580124233a00938049809ca0ba7067108ef8174601aa069881cac3f0421ee11a708e684844017e00a90742806c410b207f903fb81fec109a046f01ca814040bd6038f02e9820440916031d07678129c0ba2047d023a80d4c1c6f0bcf01e3838da0ba711a7023783f0421ee11cd0908802fc01520e8500d881ecc0efe02dd042c83bec0ba605d906e18395c00460ddb068b81a3a1df70fc1087b8469c239a1211005f802a41d0a01b102f580e3c072a05010237821340f66077f03cb80b7410b207f50404824a4126e0b5304da8232c1006080705478395c085a0dc307078100c0b5a060b054e82324061203a9086483a0606e604e2872bc1ecc0efe02dd00548395c0d1e0d1703494395e0f2e00a9068e803540dce020f08e5417ae072a07b308e482afc240503958237802a41d0a07b303bf81e5c05ba085903fa820240d5a06ed06bc80e3c1a2e06fb055f8370c0d3205d903928462c120202b5839681a0a03630797042c81fd40ff6080902188141c0bd605bd030a81824036202b501ca847141fd2046b06998127c100a097d077d81002072b00a90404847fc072a0d1d05c5823040d0a0e77040181ff40bb7048b02c6c211406a502b582de81ab40ce211df08e283fa40bde00d502508126c100607fd01a981a620363060903cb811bc0bb611c508e38470a017f121103cb80b74239a00a908d38216421ee0fc103fa81fe40fee07fb0404816340dd206a906c4818f40c520a2700d881404056a066d0391838f41022048b0422802fc0dee042d017b83df423f20b67019283a040092010f0084839dc1a4e0d33019fc13241cad00bf84228122c102207f503fd836240cda0723028081fe40c5207f7031e8289c0daa09f90329802a410b20265049883f2412ca02850555800540046002b033f80d5406a6047d01d2839d422d2080b019f839dc07a204a708f3825b4170a082f023481d9c1a060fc3005f8138a1c7b066d034a8435c195d02b588d381fec239a121102c6843dc0dd207f9031481fdc0c7a0a2700d8814041f8206a9016e821641012084d023780e3c056a05d906e181bdc126202810657820440916031d02e883c34094e035501e3811f408ea0e3782e780d02195f0d37034a40ad61c7a046f0426814040f5a0797016e802a40fea07f903fb81fec1d9e0929049b82404136a06950465819fc151e0e37010782664075200c30140808dc12a60feb0117406c60daa09f9032981e5c05ba00a9037f8082404ba00d9074082fcc04e601b1014280b2c1f86096d03ce80ad20b1b121108e68469c10b210f707e081fd40ff207f70404810c4107a050706cb830741f7a095902308216c087e1215064d8113c089a0b4b090c846cc195e11f103c0820440916084501e3820940e6a02e5019e8402406b2058d090ec200c2271078183cb80b740152121d03c081a4c23ef0d37086bc01f413150781805481c4c0ff207f703fd809941f92096503c08008c0c3a068b03188435c0d1a11f70348448760d1e06e700118486e04ca09648657c20f408620797016e802a410b207f503fc81fdc0ff60809030f818cc0c9210d9085981a940d4e11eb04f18390404ca093105128283c100a03eb0142809f4051e0b45089d832bc030111b387e0843dc234e11cd09088365c08620c1d042c8141c1f7a083d04ac81184242a0c9b022781fdc0ff20b4b090c81d94087e0797016e81fd40cce065d06c783eec0cca0669033581cbc023202650498846cc051211e70580839dc01aa0da3032c8486c0cb5) (ReplayFast.packedGroup 3 0xbd818f802f412db0d130161c0d74118d00bd87e081aa4101200bf035d80e24234e0a89018f821340676030f033f821641b960ef7037b802c40f2602f503fc818a40fee063d051381b5413f207f503fd836240ca610f7037481bfc1dea02d3077c8096c036600e1015780afc058202c30084825b40eaa074103a981dc40eee077b005e84014028e0149068280c2c0de203eb03de81ee405da103900ba4033e1512085903fa81fe40fee08090218820f40a0e0d97060e83ef412b211a9074783f8c08c21093021a810fc072a0a9d00678113c089a0b4b05c5834741d5e10bb0864838fc100e080501f582cfc10f2048d06b180e6423e211f908b2836440d0e))
def a0 : List (Nat × Nat) := [(73,0x2f00f804001e40d005801f80e006e027), (94,0xfd07c03c41de0e807003401920c005c02dc16a0b0054828813209604381e40e00690300160082036), (95,0x1fa0f8064830013208703c8160082037), (103,0x3f41e20e1067032418009904381e40e0069030010406c034), (107,0x7f03601ac0c005a82b8150099044021c0f204f02080e006c028), (216,0x10007f03f41e20df06c035019c0cc06482b811008703c81c00d2029), (346,0xfe05601f801a005), (353,0x7f83cc1700b705a829812c036), (415,0x4001fe0fd07d83c41dc0e807303401600a2), (458,0xcc056027011a087), (710,0x3c41dc0be057829811c02e), (744,0x1fc0ae03f010407e037), (745,0x3c41a00af0500238118088), (749,0x3fc1e20be057829811c02e), (757,0x7f03e01c00ce06482bc15009904382000fc07903401840b005001c00dc060020), (960,0x3e01c20da06b03501a00ce06603241760b505702a013c09c04c821c0f207103401780b805802080dc052008), (1206,0x1fe0fd07883a01a00b805b82d41600a605102580e0036), (1358,0x3c41a00af0500230110087), (1391,0xff06382ec16e0b504c825810e036), (1536,0xa0813c09a030016808001c008), (1623,0x12e07002b80e2060027810406e029), (1819,0x3fc1e20ea05f82c015e0ac054829814408e04501c405c029), (1822,0x38015c0a803881a00c004f02080e006e008), (1835,0x10007f83e81e20e906b82f80fc071), (1856,0x10007e83e81d80bc05a829412a07c), (1858,0xa0813c09a03001780b4040008), (1917,0x4001fe0fd07883a41ae0c905f02880fc071), (1926,0x2000ff07e83c41ae0d006482f814409904381f80e2048), (1944,0x3d81dc0e8073832415e087), (2155,0x3e01c00d606702d010007903401840b005001c00dc068020), (2181,0x7e83c81e20ed057829c144087), (2299,0x2b8150071034013c08203801b80bc052008), (2317,0xf805402000f206802c015c07003701800a404c008), (2318,0x6c02d414e0a004c822010e018)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1d022682e141936043f021a83ef41b2e10f703fa81fec10120c2908f8826e407121165054b8201c06560329025f812dc1f5200490685816c404fa04e30528c12cc04e909b9835a818d40c420687035b81acc0e7207a7050b828941446011903978000414a20a5b00b7800541516024b04dc819da142f064b086a81c1c13c60a0f035882adc141a070504f383a4c142d0c29842c81fd41012065f03338363c1f7e065b0334819ac22ca0119039781c8418d20bcd84038390217670859073d810d4086207f503fc81fdc0ff60809030f818cc0c9210d9032e81a6c0d4a06a708f58278c05ea0a2505078288c168a113b024781a14171f08110571c21140b13032305e64123e0d42072f0352804640d4607a7032e821640fea07390634825041c82004701f580054186206750150c12341b410017840483f04086200bf041e8469c019e0fe302838216408c2043504ac83ef4183a0d97005e843dc0fea07f903fb81fec17fe0ae30234811ac1c7e0bb307f4847e4002e0845054e81cd4219e047d05bc80e94094a0d0306708123c0b12079308ea80a840712032301ae80e1c078603c9054a40a860d7e0af5035f80b4c0d720fcf055d80a1405960107015b80a840ee304d102714162617fe0809032f842240ce20b29019180d7415ea0c29022c4005e101210f7005f8469c0a0e0859041e8256408620461021a82ffc017a0d97060e83ef4019e0bb308fc83fa40fea0ae30235838fc08d20fc107f182e3c0f2611f1000b83e7c07120b9b000281624239e0d79037a81b8c0d32047d042480e940232072f03d381ce4094a0a5b062c8005418ca0fa082c4c43dc017e11a7028382164107a0959021881184086a0bff005e8365c183a0fbd006782ecc1fd2080907e083f8c15c6046908fc81fd408d60e3f05c781e4c23e2001707cf80e241736000503fc81fdc0ff602d3057a81dc408960dd5054a81ea40732035b0857816241e46068d033981a44022a0aed085a812cc1b1a09528791c0b4c21560ad50887416260b620859023e821240b1204a5027183c8c06e60fa1844480d221f3f0687035981afc1b960739006e81e9c05a6047d042480e94021209c5025281cd40e660f23018bc2224068d001783c98202421ee00bf021a82ffc086211f907f483f04107a0fe308d3821640d6a06ed034780e2405a60af504dd842ac002e07710087811f4109203a506ea83184062e0f9e85c7c21640fea080903388199c1b1e0fbf032d8035c05a6072f039081e2413760b8f06ea42ece0fea11a70571811ac1c7e0469087b802fc086a0bff040483f040862083d07f18141c10b2071303fd81a8c0cba06ad034d81a840f2602d3057a81e9c176606850408821141652032304c282a740d4e045901f581cd4219e025b041a811f416f20b7b013980d5c19c2048f014280b2c05160345015b8051c09a20741008380a8409c6088f06b1c224c06fd0bb387e0819240ff610d904f18283c0d5a0af50169819740f2606a5087b81a8c0c66061f005f810d417fe08090218820f41fc611a7042c81fd40ff207f7006e8086c17e6025b03538112c1baa0a95089d836ac23d609bb05128043c17660b8e8571c43dc017e043505ff820f4234e085907e0820241d1e0395054e82b8c1ac50bff817b80bd4235e06b9035a806cc0d7d0ae388d383f0421ee0859005f82ffc23e210930404810c4107a0fe3021a8141c0fea07f903fb83fa423f20dcb01c48005c239e0af503b880f9c08960403054a838fc0732035b043c821ec06f10771838982b8c08b20835079380cac070202e301c3823dc07d207708793c0b4c12ca0049012d8043c1d1709bb03494005e2126071303fc81fdc0dda068f033d80b4c1376010f014280124008e095305658009c002e06e7048e82ae416060a9486e5c1ad40d0e06b3033b81afc0e7207a7039980b4c03210bff8849820240862083d07f181fd40cbe108903388199c1b1e065b006b80bd4118202d306ec81ce41b8611f905ff826ea1ac710930404810c4107a0fe303fa81fec0c3e06330324843640d4606ad034281a6c0d4a06a1033a8278c05a600dd010d82bd40e7202f503d381ccc141e0bf3012d81a9c1b86044b06d5844ec032309c504dd4033e08de11a8805ec02fc234e0859087b83f040fea071303fc81fdc0ff6080905448033c0dd206a90329836240c7a09f9031481b540d760a27017a80e24017a066d03c9802c403c601eb03918370c0dee01910280826a41b9e0dbb034a819fc0e72072d000a82e2c043e048706818358c1b961165046382e5406ba0d0106898342c103e0817040e840dc05c606f101f58409c19460e8b052d806d407ca0119016c8119c0dbe036707fe83dda1d1706e903d383edc1ffa03e105754328e0ec60ca280dac1ce4138a0c3100848041c036a01af0068846321b97066d00f580e2405ea07f503fd836241512085904048201c1f1603ff0378843241a3a089f040f8409a1ac705010544836ec0ff604870681819b40fea0d89042c8373c0cfe0015039681e4c0d760389017a81c4c1012075503bd847e4206e030b037880bb41a3a08c701ae80dac1a020d1306858119c102e03ed0171434760e4607f5040380cac20720fa085c5c14041512085903fa81fec219a0b3f040380fa405860d0a80c8c3f0421ee11a7005f8033c15120859005e819b403d60dc3037b802c40f26063d03fc81fec0daa065304fc833cc144a06a9035d80e2405ea0629037481c4c0fee0809037f80b4c04b601b305c58211406460c45045780fac07d20f9100c883084079a038701c081dc606ba04c680c8c1bdc0dd206ff00d981aec07120629031e81d540e82075303b881ddc0ef60b63081b8051c11ae000903788064401a60f27045542e2e03d60dc3037b81ba40dfe01b3012d80b4c0fea07fb06c481c8c01620809034a80374221e021b03aa81d1c0ea6077b0157840dc222e030b083e81bc407d602ed001b840e4147d00bd87e0843dc234e00bf006781aa40d760389017a82a2410b207fb0426802f41769) (ReplayFast.packedGroup 2 0x44d05a582ecc185205b1040280bd41f5206b5031a818840cbe0687035b81acc0d720a1706d58361c0e720115008f8289402520a2300aa804ac184600470246800541b42067682d8c469c10b20e7b040483f04086200bf041e83f8c23f205b08614c3a84153a047d055bc1cd4219d05b187f481fdc0ff20507042c820f40862046104ac82d2c0732))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xef500d98096c01c20bf2800bc02f4017e11a7042c843dc1f8207f503fc81fdc0ff608090218820f40a0e0d97060e83ef412b20461021a8033c1fc60017064d839ec089e) (ReplayFast.packedGroup 0 0x16c61c0e0ef9005883bdc0dee))))
def a1 : List (Nat × Nat) := [(11,0x7e83e01c20c9060026410e07903801800b0041), (94,0x7e83e01920c004c821c0f207003481800b0041), (103,0xfd07883841920a904c821c0e0060), (200,0x6002000fe05002080e006002f0100038018008), (218,0x6ee2be83381800a204001b80ae050027811808404101c00c005e02d0110080018008), (336,0x3fc1fa0f106802b40e006f), (395,0x7783b01d60bc05802b411802c), (583,0x7f83f41e20d806a03381980c905a02a011008703801a00bc05802b80e00680300178080010005), (708,0x7f83c416e0b0057823810e02e), (728,0xfe07e83e01e20ef07403801a00c905b82c01520a604c822010e08003f81e40d006002c013c082036), (952,0x8003f41e80f307602f00f807b), (1244,0x1fe0fd07883681a80ce06602ec16c0b5057028813c09c049022810807902e016006c0300148080032008), (1291,0x2c983681760b60510278138036), (1320,0x2f00fd07c03d416a07903b01a00b0038), (1371,0xdd06602b011a087), (1393,0x3fc1e20b7057823810e02e), (1477,0xff07e83c41dc0c905c02dc16a0a804b022010e07903801a406c029), (1479,0x1fe0f105b82bc10e02e), (1497,0xff07e83c41c20dd06b035019c0cc06482ec1680a804f027013208703801a00bc05802080e006c034), (1510,0x1b00d406803301920a7044021c108048), (1535,0x7f037c1b40ce04c825c10e036), (1556,0x8003fc1fa0f106e83401980af050022010e070), (1617,0x3fc1bc0b7050027c12c08e), (1678,0xe8068032416e0a8053822010e06902a80e00600290120050018005), (1713,0x7b03d41e60be05b829812c036), (1765,0x1fc0ce066030016c0ae05601e408203801b00c0040008), (1861,0x2800d606002b810007f02b0104070020), (1937,0x7f03c41d20c906002e016e0b204b01fc0f205e027810407003601780a4040008), (1939,0x7c03581800ae05401fc0f206802c01040700300148098040008)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf042c843dc1f8207f5040482ffc24260e41040380fac07ce080101f4802f4227205b9022c820ac106a013101c4805de07020b7701c3404c60b8e02dd03fc81fec0d6a06bf07e781eb41e2a0687042282a7406ae035301ca82224068a0343024b8340c09c610b5044b8163c06c100bd840481fd4234e0859072080fa4100203e701f58201c21ee00bf05ff81e5c05ba0fc103fc81fec0d461159032e81ab40d3606a1035381eb41fc601e70104806cc04b60c65022c83c5404e600e1041581a1405960293042282a74056e022f04c380d5c06a60395054380d14093603fb071f821bc10f204c7027180dfc0bce0362800bc02fc234e085907e081fdc0ff60017035481aec05ea05b10280802f410220ea104228122c07960323023e811d406b2035308b282cda017b11a7005f802f4002e0fc1035481aec05ea038902d88216411fa0e7b0336802c41b5e007d03fa81fec1b1207230280843dc0dd2071303fc820240d2a0739016c810bc085a06f1037b804c414b6047b00bb82054103e0e4f060a8129408d603f5068080b8c06fa0275020a405de1f8200170354843dc0fea07fb06c48469c10b205b1005f81aec05ea0389047e839ec0cda0723037481a540e7200bd0058836bc05b20131052d83ff408f6042d037b810bc0de20177003e809f40a020559038982024204e04f10288819fc0e5a0941052481e9c0f52054301808101c08d2046b069980fd4082a08c7017180d74102e0e7e820ac02c40a0207fb019583c9c1d3a048d0241801d419f60e7706ff4101e023a02f5042c81fe40fee08090458843ac102e081d04038328c169e11728180c04740a4a11a7023d810b4085e0527028b81c8c01620859005f80bd4071208fd073d8147c0a0205130296814ec21ee0fc103fa81c4c0ff207fb0404806dc09e602750180811a408d60d3301fa80c6c0a82037d073f8205c05c6032b028d805ca06fb07c70255812dc20150301842c82cfc21d6080705ca409d610c60cfe80b9c15bc0ae60557029f8151c08f6054f02a6814040aee038902988158c18e205490295831bc0ada0551073f8340419c2081d02b082d44082a0411022e833fc111a04070221820d40a96052302a28154c0a6e04fd025f80df40ad6099b013a814a412a20571054580c040ad205150287404c6085a06f7021781bc40ff607f506c481aec0d5202f501c4823f40cda017703918140410b20713040481d540e8e077b081380c2c05ce017305248046c0232011d036f811ec09e20131046380d7406d6036f00d7811a408d603f5045e839fa035f0b3f0233834020263067f03fa81fec1b1206f1033681c8c0e8e0a49008c81b7c08f6011d008d81ddc0ea60755037481a540e72007d042c839ec0a0207f9031481fdc0c7a0a27036a827e40ca606a9040381ffc0656032908758328c1ae2046b07e1839940636076700d78056413f6082f009882c0c103a04ab073f413c610b207fb0635836340ffe02c280bbc1aa415560015033f80e941b1a04ab01ae842d202e70747037881fd40ff60d89035d823f40cda0723042c839ec0a020713027a819fc002a0a49008c81b7c08f6017305ca81294117e0b3e80b9c1fd40ff60d890378804640dbe047b008e8046c0dee06e900db81ddc0ea60695039c801f40a0207f9031481fdc0c7a0a27036a827e40ca60859040380cac065210eb06b8811ac1a660fc3073281d9c02b209fb067f804c4103a04a5073f813c40f8e04ab0805404c60ece073900a7805dc082a0411067c804c4088607c500a48299402e6021903f58386209eb085906d08363409ea04f1060240b6621ee0017037481a540e7211a7005f802f41f8206a9035d80bd4071205b1042c823f41cf6066d0058836bc00fa07f503fd836240e4605010404847e405b20a5b023d8361c103e0f9b060a8129408d6048d0241839fc19f6035d046380e1406560e77003a4361e1ffa047b035d80bd407120daf03fa81fec1b1208fd033681c8c10b207f903fb82024206e11390378800041b0e1165046380d741b1a067f000a81cb414920119008e8045c080203fb040080fa408d60ca308cb833821b1b085906c6436be0fea07fb06c481aec11fa066d03918216400920047019580054118e067f01ae836361b420dcf027bc11ac1a0102d9840483f04002e06a9005f81aec05ea11f903fa81fec1b1211a701c4816c411fa066d0391802c410b20e7b0280802f421ee02d9040f813dc14b6047b060a8129408d604f5027883404180b035d01c24296e1f6e06df04b6c1cbc128104f783fa81fec1b12066d039181aec0092096d002340b6610120fc1000b81aa4017e06bb017a847e40fea07fb06c48469c071205b1047e819b40e4600b1042c839ec0a0200bd087b840dc2272030d03788000414b6047b027b834cc1b0e08c705ca80dbc06d20da108188138c0cfe02d9000a8301404e10d8783fa81fec1b12066d039182164100e07ff0195831ac0092067f000a81cb414920c51808e83e5209ef07f503fd836240cda0723028081aec10b20dcf059f819fc172a001503968201c008e0bbf0524413ce016204f3027b836bc1e4d0a5b83fa81fec1b12066d039181aec1f6e06df008c81cbc12820a5b0024825b6002a032b033f82e541b4108fd842c81fec109a046f018f825b20b630017031e81fe40ff606d50329827e419e60a2507e081aa4017e06bb01c480bd40c5207f506c4802f4234e0859087b81c4c0fee0809037f80b4c0b62066d03c9802c40e460109034a8211416520323062281bdc07d2025b07e482aac002a067f01d2831441a0610b501ae8131c19c203810235822bc08fa034d81a68306a021307f503fd836240cda0723005881e4c0dfe02d3017a81ba4101200dd010d8042418ca06f70777810b4098611f9047e4319603660f828084c086c01ba00b103c980b4c05ea07130404806e41ef60bf3021680f9c04b6025f08fc82abc02120ab9008783f620b630017037f80b4c017e06bb087b81ba4017a11a7042c82024109a046f05da80c7c0b61) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b503d681e5c10b20809089c847e40b5a0b4107208201c07d60801062e81a1c06030845065940b66107a043103cb821640fea07f903fb81fec1012061f03198192421b206a308ac819740d3606a50350847ac13c607ad07f180bd4144a0a0f08598288c168a113b072081cbc100e03eb04008317402630f2d0342402f6086a11a70283820f40862) (ReplayFast.packedGroup 1 0x13f835b81acc0d720a1703d6828941446011901a182014100607fd07d4807940e4a011f0094804fc02aa0b0104b3819dc22da068681a1c1acc0c4207f503fb8288c0e5e))))
def a2 : List (Nat × Nat) := [(11,0x3f41f00c9060026410e07903801800b0041), (94,0xfe07e83e01c20df06e83501980c9060027013208703c81c40b0041), (132,0xfe07c038019c0c906002dc16a0a804c821c0f2068030016008202f), (152,0x7f83c416e0b4053023806802e), (159,0x1fe0f107083681b00d606a034019c0cc06482ec16c0b5051028013c09c04c824811408804382100f207102f01700b004f02080d802400a), (185,0xf0072038c1c00db06b83581a80d3069032c1940bc03fc1fa0fa07c03c81e20e607203801be0d906b03501a00ce066831016e0b5053829014409904901f80f207003401780b005702a8130070034), (187,0x3f81f00e606b02f81700b705302580f2036), (215,0x8003fc1e80f207883b01d00c405202880e0064), (314,0x37c1ac0d406982480ae055), (364,0x3fc1f00f107083741b40d406703301920c005d82d013c09c04c821c0f207102f010406c034), (384,0x3fc1e20bb057829811c02e), (422,0x7783b017e0bc05782b414802c), (446,0x3fc1fa0fa079834816e0b5), (635,0x3fc1e40f107783a41920a2), (1150,0x7f83f41e20c905c02dc16a0a904b021c0e0036), (1206,0x94814009a0300100038010005), (1325,0x2520e006703300c00300100038010005), (1538,0x7b03cc17c0b805b82d412c036), (1576,0x6c03401920c6044015408a005), (1586,0x7f03e010007f03c81b80d005802b813c07c038), (1734,0x7f83f41e40f106482b4144070)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96307e78097c04b6010f0545839b41ea20f8d00838117c089603a9061d81384112a0d0a8128c20f408620017017081dfc017e11a7042c843dc1f82071304048187c0c660649034f81a8c0d5a069b03d58069c05ea025101f580f9c0d4e025b078a81a14108a0a9d009181e4c016211fd015182a2404e60285013e80a3c05220b89008380604030a094b006f8034c055a076b03db822ac12ee000902ca8404205470735028383a3c182a039508678209c1052045902324094610120fc1005f8005c0862083d087b81a8c0d5a00bd034d80bd4034e07ab034f81924234e0507017081dfc10b2071303fd8261405c60685040b81cec101e0789010d80374024600b108fe842ec222a09bb0887841e4021e011300a98074c050a02bf012f8095404b204250213801dc0292094b013880ac408be07e7015281ee40f4a02a30234811ac0676037f044c8342c19c20d75044380a6409ca025104d340cee0a0e0bfb01ea83e1c215e0d0b0448813820547064903198187c10b207f5038983a3c1b86109706d58318202470809032e8042608de0e06805ec1a6c063e032b019183f8c0cba068503c981ce404360fae800bc02fc234e0859087b83f040fea07f903fb81fec10120017016e81e5c017a06e903548194c1b12063d04fc818a40daa06bb03d68289c19e602f501c4828940212050101518231c0686035d00588079c168a033b0217810b40de206f7009180fac100203e901fa80fb41a16045701f88083c06de0415040d8207c0cfe04a701d283404062a0e7481b7c1aec071207f503fd8362405ea1027022b81ba40f5a02dd02808273413ba09db051882764147a09d703fc818a40fee063d051381b5413f2065303cb8083c0e720a2901b7828ac145e09d1020a819fc10920c6b051a81b7c146e0119051c410560e5a01b481b7c1ba4041e07fb035d80bd4071208c701ae8342c0a0207ad017380dac06de041502218259c15b208cb0680836941d39045783fd81aec05ea0389046380d741a161165028081ba40f5a075503bd80c2c05ce036b01b781054088608cb06808129c09e2084501e78327c08ae0967034a4110e0f860466820ac1aec0f2e02dd00a980a2c02a2041481b1c1fe40fee07fb0426833a2024700bd08d38005c017e06bb087b83f040d520109015180bd4071208c7019d810b40dee0501037481fec09ea01b306d28048c1a66049b074e4048e21ee00bd03748469c002e00bf035d83f040d520109015180bd4071208c7019d810b40dee04f5009180d0c1012071301718101c05ba079708b2802c40fee063d03fc81fec0daa065304fc833cc144a06290622820540e760813040781a54041e0363021781bc4168a01e703d681fd41b12085908758110c02520c690287c04ac17f104f588d38005c1f8200bd0354802fc0d7602f501c480a8c21ee0109046380d0c1012071301718101c05ba079708b2802c40fee063d03fc81fec0daa065304fc833cc144a06290622820540e760813040781ba40d2a020f01b180cec085a06f705a28079c0a0207f506c48053c023e044306998126c093e04f101858171c0b92097d074e813ce10b6045c8278c14040ff207f7017380dbc06d2082f02718139c0c3204c7842d83a720887080908d38005c05ba0797005e83f040d5200bf035d80bd4071210f7008480a8c22ca08c701a1802c40fee063d03fc81fec0daa065304fc833cc144a062903898311405c60815039d8204c101e06e9034a8083c06c60817019d810bc168a01e701ae814040f5a07f506c48216407fe10ef08648129c1a0203e1036f81cbc14a60b8d052b81056234202728203c205c102a07f903fb81fec1012046f02c38239c19d10363834a81fe40c5207f7031e8289c0daa09f9032981fec0ef6030b017380dac06d2082f03b383f0c01a21181073a819fa06770fc1035480e24068600b1017a81e5c05ba080908fc80cec06b2080101b180fc61e5a069481b1c1fec1f8206a901ae80fa41a1603e7037b8200407d607f70314818f40ff206d50329827e419e60a2505a28079c0a0209cd04ee8276c071202f5087b81ba40f5a07f506c4821641012020f039c8053c03660da501b18206c103e0837041c82e141d3a049b02418340414620d030519828ec13aa09d3051b828d413a209cf01f880fec07c206df03978294c137a0f13051640fc60f86080902d680fc40612036b023340d8e0a020389017a81fe40fee113901868328c0b8e02e701b780d8606d20f7681acc21640e2607fb040480b8c102a11390186816b40b8e036f01b480d1407f9014f839c8083c0f5a096706188053c17f103458280834cc093e04e2819dc2024109a046f019d8161c05b3036b018440a8e21ee11a7005f8005c017a0fc10354804240c7a07f903fd81b540ca609f90679828940d760389031481fdc144e06e903d681e5c05ba0809018f80cac06460329033681a54016201e705a28083c0e72004904b28258c00fa023303f482a2c133200790117803440fba02a303e580b640eaa077703bd83994158209fb072381bda05b30a87008781404020e094101d48018c0e6a04e3033f839d4027f03150465404260c7a07f903fd81b540ca609f90679828940d760389017a818a40dd202dd038981fdc101206ff0104804fc085a06f700d98096c0212034300588079c17e600dd01a240426063e0323033681a5403ce0108809fc1ba40dfe0209031e81fe40ff606d50329827e419e60a25035d80e2405ea062903cb80b740e2607f70404847e4027e06f700d98096c05b20343005883084221e0345807081a54222203e9062240d0e136a066c816cc1bfc063e0323033681a540162110e809fc2164101203e7009f8213408de0e0700aac176418d9013f840482ca40d2a0f650084402f6002e00bf08d38216421ee0fc103fa81fe40fee08090218820f40a0e0d97060e83ef412b20461021a810fc017a0c9b022781134169602d9009f80bd42272116502d682f32027f083d0218821640fea07f903fb81fec101206b5031a81884027d) (ReplayFast.packedGroup 2 0x64b031081ac40c6a02e103bf81c4c10120fe904c280b8c0e4e0687039d8204c043600dd04dd8043c0226015300e982714008e007700a48252c0ed2013505b940dbe0cbe08c304da40cee017e06bf08d38141c107a0431000b80b840efe085903fc81fdc0ff60809040183fa4016605ab02e08160418da03fd032f811a4151207930393825940092))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7930058847f421760135017c80bdc0d720fcf013980a1404fa028f014882e24020e018304a58037c01a603a9015680f560ed607b708a5404d601620793035a8069c0f56) (ReplayFast.packedGroup 0 0x4d61f820713040480cec06de))))
def a3 : List (Nat × Nat) := [(11,0x1fa0f8064830013208703c81800b0041), (94,0x3601800b4053828013208804381fc0f2061027810406c034), (132,0xf106482dc1600a904c822010e028), (145,0xf106482dc1680b004c821c068028), (154,0x3f81fa0f807883841b00d0067032418c0c005b02d413208704001fc0f207003081780b00500278108082036011008002400a), (159,0x7f83f41f60e605a82b414a087), (167,0x19c0a803881a00bc04f02300e006002f0148080010005), (170,0x7883601920c605482200e2029), (296,0xfe07e83e01c20c906002d013208703c81c00b0041), (337,0x3f81fa0f107403841b00d606803381600a0046821c0e005e), (364,0xd805c02d41660a504c8258110018), (417,0x3c41c00c905c02980c0028), (418,0x1fe0fd07a03c41d20c905e02880f8071), (428,0x1fe0fd07883601920c605c02d41660a604c825810e071), (432,0x10007f83f41e80ec05a82cc13c09c04a824811407c), (433,0x3c41d00b80548298148087), (439,0x78832416c0a604c80d8068028), (490,0x4a01780a803e01a00ba05302100f407403801a00c005202200f0048014006), (504,0x7f83c41c00b705302380c002e), (515,0xf106482e016a0b30548298132096047821c0e2029), (545,0x1e80ec07403941880a4), (611,0x8003fc1f40ee06e836c16e07e), (632,0x3fc1fa0fa07883b81d80ba05b82d416609e04c825410e071), (633,0x3801be0dd06b033813c05e), (647,0x14905401a00700300148034010005)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a103e381ccc03360195057881a94018a0d30809ec0b8405ea00cb01f581a8c0a0e085904d481a1409ea0e8f033a836ec0862083d089380fa4099a037b08fe81e4c07ce06a700cf8201c0efe07f5040482e24020e0993073b80314027a052901fd816ac1e0504cd8283821640ff207f703fd8133421ca0a950276811920a53037b017a8032c224e05070218821640ff60809009e83abc0a4604df023c812541aad052383fc81fdc0872043b021e82ecc1529013d83fa81fec027a0879067080dfe19f60d6281bdc1974109a01228065c2024016a00b30460401ae002e0fc1087b81a8c0f56069f0324818cc0c3e012d017a8035c234e0507021880b840efe00bf042c81fd40e2607fb040480dec130a02e303428205c0e760789072783e6c024611fd085d847fc033e05170235839fc0f8e00cb00888074c050a01c70139809c4129e02610152812b409ca04e1023f811ec08fa06a1033a81ccc018a0c8f00354032e096e0789028380b840efe0b890083826ec1cee04fd027d80dfc0926045f044981394019604e6828bc216407fa0bbf05b2836ac023e0d0d066440dee002e0fc1087b81a8c0f56069f0324818cc0c3e012d006b810c405c211a7042c81fd40e260809018f80cac06460e7b032e847fc0d0a10bb00cf81ce40a2e037b00878044c02a6028505d88013c04e60271039181f4404ae02610452808540933007901cdc1f9c0291037b806b8469c0ff6080903fa8216408620fc1087b81a8c002e07ab009680c7c06560e7b032e847fc217605170699802fc107a00bd017081dfc17120107073b80dec0b5605c10393816540802096302df804f206f707fb069983f04063e065d0195818cc0c3e1127017a8141c107a0431042c81fe40fee08090460834ec06f604fb027e8117c088e0499024982d1c1062082f08f580e6c144a04e707c382d14049b024d04b14145e07fa0bbf06d58047c1992014b809580122025b00d708d38141c107a0017017081dfc017e0859087b83f040fea07f703fd820240d6a069b03d5848040d72019f00968201c100a03eb040080fa406de0fe903c9802c40b82072700a5834cc1512052300e980a14038e095304a78145a0a4707fb0699811ac0b8605c108fe802c40f26069b028380b840efe085905c48041c1cee03a90225809440cee0aed0291811d409260d0b0681846f20a470e770393817040f260507041e81dfc0fea07f903fb81fec1d42097d0701810ec129e0435021e825ac1372082e8128c11f412120d8c80a5c17040b5606b5090081ae4033e064b031081ac40c6a0507041e810c405c2077f042c81fd40e2607f903fb81fec10120e8f04d4836ec07f6067703438340c0e72013505c48041c1cee0e0301d4825ac027a04cd054a83892026b07ab00a98074c138a014b00a38071c0e5a073303f0816cc0f720bf68096c43dc017e06b5000b8469c01ae0fc1034d848040d72019f03d58141c107a0431017081dfc10b207f503fb81fec1012013501b781e4c016211fd085d809440ffa012d06998119c03a6028500e38254c04e2094f01528145e09ca04e1023d811f4093a0dde8233c067c0f56050703bf82164020e03a90225845d408f6043b0635825f4132606768225c141c0962043902708139c132603d5823e819da025b0859085d802c40f2605070747826a407fa0bbf033b81a1c1b56011f0664831a4025a012b01e4c041c074f00650023409460a0e083d0218821640fea071303fc81fdc0ff6080907f480b8c0b5605c1040b8203c07fa0401072783e6c08d60e7f0255804f4073203a7054a826bc105d013d82838138409c604390864404d6017e0fc1034d8035c234e0507041e810c4002e02e1042c81fd40fee07fb04048200c1fd200b302d5817040b020c6d01fe810041cf6065f0234834cc1512072706e98258c1d420a9d0545811ec08fa0dd108644035e234e0507041e810c4002e00bf042c843dc0fea07f903fb81fec10120251009a80bd407120fe905cd840dc016605c1017380f54100e03e7040080fa401ae079308fe81c9c089607ab023382a240a2e0523054e81cd40a520d79037a805dc1a4603c301e482e24152a082f0087804f408ca08650023825f4002a071f06c1414a60e4e079300598141c0efe05290313819440c760cd30377814b401c203c301e482e24152a0d7b04178043c03a60465051282194008e0a2304be8005408fa0e8c8296c3bcc22210529805980b840a3d0523805980b840d320693028fc096c1576110d08884145e07de03eb017081fd409ea0d79062b8145c0e5a072f06e081a0a0a2f073903d581e4c0efe09c50618825041712007105d8413d60f56077f04dd8054c185d046782e0816ac0a0e083d02188216410120e8f01fd8387c21920845059f816ec0922086d0443838fc08af043b04be4112e0f2602e103bf821640dda06e700d08096c222200e1061082e241f220285013982a241d5e0425886482cfa01af03d501f480f9c100e0251009a80bd41fd200b301c48469c0a0e083d02188005c05c200bf042c843dc1f82080908fd826d40cd600d703388067c04b6084502c582a74222202a3007082a2418ca0abb07c880a1416f60415884982e2207ab02510404804d405ea038905cd80b9c002e0fe902e0816ac0166083d081b8469c0a0e04310170802fc10b210f707e081fd40e2607f903fb81fec1f520c6d01fe8100408f6043b01f0811a41512097d023282194215e08fb04178203c089602e3063580cac06461093006b81c9c12ca0963047b82a2c070a033b81b48136a01af043104048035c23f501358128820f408620017017081dfc017e11a7042c843dc1f820713040481ad40c6a06b103108192c0d7e07ab00d3804d4100e080501f580f9c06de0fe9035c83f3c0f2600b108fe817040e4e110f034382114153a0735015182a2415760285013e80a3c05220a5305c48041c030a094b039b8034c075203d4809ac005c21ee00bf035a81afc034e07ab0325818840d6206350128810c405c2077f08d3821640269) (ReplayFast.packedGroup 3 0x4d608d60a890291826bc027a01d301428071c04e60271025f8096c054a037f0612819d40a5204fd01e580f140d0a082f039c820cc1a760727009a414a609260d010276c12b409c9037f82708137c095a0d0a809ec3f04234e037b03c98005c21ee06a303d580bd405c2077f005f81fe40fee07fb05c48041c1cee0219009e80a9c055a0ad10148835ba04330c25010ac03140ce9013d82708137c08ea037f06854044606f606a301f381a9c033e03e901f581eac0d3e064903198187c0a0e02e103bf821640e2607fb0747826a40cea0685039c804f40222015300e98051c038e048d010c80854129e0b3f023f811ec1a16))
def a4 : List (Nat × Nat) := [(53,0x1fa0f8070832418c0c005a026410e0790380160082038), (101,0x38419209904b01e4082039), (107,0x7f03f41f00e1064830013208703c81c00b0041), (136,0x7f83f41e20e807083381920c706002dc16809904381e40e006102c010406c034), (150,0x7e83e01c20c906002d813208703c81c00b0041), (154,0x8003fc1fa0fa07c03c41d20e607083601ac0ce064830016e0b405402981440a004f026412408a044021c10007903801840bc05802b814009e046021010407003601a00c00520220100048014006), (165,0xa482a00d003801800a404c008), (266,0x17a0b4056010407a034), (268,0x1fa0da05e82d013c092045010407a034), (294,0xf807a82a010007d03c81a00b003801800a404c008), (296,0x8003fc1fa0fa07883241780b505682880f8070), (413,0x10007e83d01d80dc05a82cc12a07c), (445,0x78832416e0b404c821c068028), (447,0x2000fd07d03c41cc0dc05e02880f8075), (461,0x14e06701b80d605e028013c05600e), (467,0x2500a803400f407003001680a401a008), (484,0x28012806002a010006802080e006002d014808001a008), (490,0x1fa0f107682d806c02c), (522,0x14006002b0150079030810407c038), (530,0x10007e83c41dc0e806a0314108070), (549,0x5001fa0fa07883841aa0c005e02d816a08002080e006c020), (555,0x8003f41f40ec070833416a07c), (563,0x2800fd07d03c41c20d806483181800b605a82a014008e044021010006803081600ae04f02080e006c030), (588,0x14e097033815c06e03581780a004f01800bc04c00e), (614,0x7f83f41f60f107303841b00c9050027810e070), (630,0x8003f41f40f307603700f8075), (634,0x19c0c004001fc0c204f023010407002f), (651,0x10007f83c41d00d8067032418c0b0054022010807902f01600ae05002780bc05200e), (655,0x7f03e01cc0d606002e016e0a604b02000fe07903401840ae04101c00d8060019), (660,0x8003fc1fa0fa07883bc1d20e406e02880f8075)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ab060980b1c05220bbb00f8810bc085a0691034982e0c121a025b05d683a6c151201e30123808640eb600c106d182edc1f220491015b81f14134e0887014c4086603c6025b06098072c058e07ab031881a2c0c8e061d0389846142142099480f8c0c8c0d1e07ab019580c7c05ea08590404842ec121a08eb05a181a4c04be111a80a9c42dc0ce100d38030801ac002e02e103bf802fc234e0859087b83f040e2607f903fb820240d6a06350358818840c9606bf03d58304c034e01d3016380a4403aa01d700e78076c00e609bb003881a1c100e080501f580f9c1002084501b781ae41f9e079305dd824341d360ebf00c282e24020e01e305db82a2c054e076d03f68034c1f22014700a680adc0e7a07e303e08238c150a0a8304d3825cc132e0009014c803040ed6016702da8135c09aa067706c1804cc17a20c6b0062c07f4026d007383fa82024016200b5032f80dbc15220b53077c80c3c199e031d05ee81ce413650071887b802fc0d6a00170170801ac0efe06bf06098076c03a601a703d58469c10b20fc103fa81c4c0ff207f703fd820241376068704088211400e2036f04c283df40f2602f9017981ae41f9e0b8900838060c121a0bad074d8038407520a89085d82a2c06ae08f101ff80bf405f602ff035b82a7406ee03750839805a402ce0735042982b4c1b7e07230523401c6234e00bf000b80b8421ee06b5003581dfc0d7e0c1300e9826ec0d0e084500e580a44058e01a703d58192c0c4206b1031a821641f8207f503898202410060ccf078b8197c0f260bbb05c48041c01be00d301d4801c4085e042d035b81ae41f9e0b83048682eb41d360a8900f182edc048e03ff07c880d2c219202b70850803040cee034901a380c54101a10d08038c197c0d6a06bf00d381eac10b20809085d8243411d60b43035c8097c2272083705574018600d60017017081dfc017e11a7087b83f040e2607fb030f818cc0c92069f035181a6c06f607ab03c9802c4017a050100968070c03a60b89073b80184100e03eb040080fa40262073904dd8246c091a0071003982ed421ca04fd006b812dc151210e28030c02f41f8211a7005f81a6c06f6079300588005c0efe02e10035843dc0d4607ab00968070c03a60b89073b8041c03ae0291028080bd40fea071303fd8202400c20985017181a14102e073b0407826ec1ca60e4f02468120c018a042f021681a9c1846013d023582a2419f60271027d80a9c09e60528809ec2164219608b08062c1fec234e00bd0404802fc1f82069b017a81c4c00c202e3040b8393c0a020017017080dec0162077f0035843dc0d4607ab00968070c03a609850342826ec0f260b89073b8394c101e073b008380a4410b207f503fc81fdc217611330475809c4097e02a7027d8031408d604930680814a4095a085b010c8138a018b050103518216410120403028b83b040d4d0061805e83f04234e00bf034d80dec0f2600b1000b81dfc05c2006b087b81a8c0f56012d00e18074c17120e7700838073c03ae01d5028081a7c0c920633030f821640fea071303fc81fdc0ff6080903ff80c7c06560323019481a140e7209bb009e810bc085a06a700a9834cc1c9e10e504658373c103e04950246819d41b020c23003c8264c018a0b8501ff8018400c60e23022080f94129e01c7809b81a8202a702e1005881dfc0d4607ab00e18074c0d0a09bb039c81e4c1712010703cc839dc039e01cb028081a7c0c920633030f8216401ae0a8908668078c03d601df04aa8123407fe0675003c84324132600c500608015409c6109d043c81f1c1a01013d83d58070c03960501042c842ec01ae0049069981ca407f9012d80cf806ac1a3606a6806bc1ce40f5601c3047580a4403ae01cb00e7812fc04e2004f0024813f40fd207d1039181234028e0149003c81f541d2900bd87e08469c017e069b01bd802c40f2602f5000b843dc0d4607ab034f819240c66061f003580b840efe071303fc81fdc101206ad06098069c03a602c701488075c03b60b890083826ec177600e1006f8034c0d0a0811042282ca406460353035383dec130a0f9102448243404b60e9b01f58053402ee01e3075f80614056e07ed015381f8c0f8208e304d3825cc0532000903b08135c09aa030306da401ae002e02e103bf8469c21ee0fc10218820f40a0e006b03cb81ecc0b7a0615006b80bd4161a00cb07f4819740d4601e7005e847fc033e012d040380fac1002013101078259c02a6028b00eb808fc020e027100e3808bc0bda061104a78307a025b061702de820f4101204310454815f405ea0fe90304818540a0e085903fa81fe40ff610830200811a40936049f069983a7408be0e230272820cc083e02ee805ec01ac1f82001708d3816f401ae02f507f4820f408620b0d032e8079c21ee06a30404822a40afa00cb0556818540f2e0507017081dfc017e085903fa81fe40d5a020900d3802f4025a03eb01f38200409ea06a7088a8422c20f20845054e809cc0bde0831014280b2c06a602ef008380adc092e043902f6804d60c2604de8096c1a8c0d5a01a7010481a7c0c1207b303cb80b840efe071304c280b8c0d0a1115039d83cbc221e04f504dd803740c1e061303f880964158a011300a98074c00ee029b00a48071c0f4a07e503dc80a6201af11a7000b801ac0c2a05bd03d981e5c0a0e083d021880b840efe00bf087b83f040fea07fb040481ad40d3611c507f4811bc0942049b024f807c405ee0805040181ff41fc60f1900cf8035c1a66046704be8074c129e01c6806bc0b840efe06bf07e780824221e0bf30343817bc06a5006b88d38141c107a0431000b802fc10b207f503fc81fdc101200d7009680bd4224e006b01c483fa41736103702d58170405ce0b8508948231c100e0e410088c11ec08ad006b809680bd4019600d708938469c0a0e083d02188005c05c2077f005f843dc1f82071303fc81fdc0ff60809030f818cc0c92069f035181eac00d6080701f580f9c07d206a700cf80dec0f2611fd0266804d40221) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6ed06bc8343c033e0723037d810b41dde10bb0848407c60f26078908094037e0646032b018f801ac002e02e103bf843dc0fea080905c48054c01be06ed06bc81a640f560723039c8070c14aa01cb060c4037e1012031f000b82e2402a6077f01708041c0f3203a9019480c8c06560389017a801ac234e0859087b83f04137600df03478191c0d16) (ReplayFast.packedGroup 0 0x8661012))))
def a5 : List (Nat × Nat) := [(48,0x3f41f00c906002d013208703c81c00b0041), (53,0x1fa0f8070832418009904381e40b0041), (56,0x1fc0fd07c032418c0c005b02d413208703c8160082038), (57,0x4b81fa0f106482d816a09904381fc0f204f02080e406c034), (94,0x3f81fa0f8064830016809904381e40b0041), (98,0x2d814c07603300f807003501900b8050026811005800c), (105,0x7f03f41f00c906002d813208703c81c00b0041), (107,0x2000ff07d03e01e20e006702f816e0ae05402000fc07903401840bc058027810807003001780a404c0220100048014006), (111,0x2800fe07e83e01920c606002dc16a0a704c821c0f205e02c0104070030), (136,0x8003f41f40f1070833416a07c), (150,0x1fe0c905b82d0132087030817c09e034), (154,0x4001fa0f107603841b80bc03e01ec0e2061), (158,0x7f83f41e20e806a032418c0b004402100e0048), (169,0xfe06302a0132088043810407e028), (227,0x14c06602d00d805c028011006800c), (248,0x6302a0132088043810406c031), (268,0x1fc0f8078834019c0c906302dc150099043821010007e03c81840be05801c00c0052026)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5506d581c540e320dc3047880ffc0cd606690839824e4201a0a068069c1eac2349006f80048018400d60017017081dfc017e11a7042c843dc1f8207fb035a81eac00de080701f580f9c07d2036f035c81e4c0162018b00cf82e7403a6029100eb8041c171203a9073b80cb407860273026b812b4091600d28256c140421ca04fc81e1c1ad40a02085903fd82a241d3e095506dd81a1c0cee0d03039c82d5c237d032d835a81eac0a020859023782ed4135200d3824681a1c0e72091a8037c005c21ee00bf035a81eac234e000902808018400d602e103bf821641f8207f50404801bc016200b500598197c06de084d023782d4c061e08030458830540cee08c9023f81acc0d6e013d03998045421c1006f800b843dc017e06b503d58002400d602e103bf8469c10b20fc10404801bc06de032d08d382164017e001700358002421ee06b507e0801bc06de018b03c981eac00c202e103bf81fd40ff207f703fd8041c171203c3073b80a4401a604ad01398145c09ae073902668122c0d0d04ad842c83a7c0959051783fd81fdc0ff207f507e0843dc0d6a00d300e580a440752036f042c809cc04e2095301538135c099a048702968373c0a2e067706d58011c00cb0065052a414b60a020d330291c124c09c505178280821640fea07130404823c407fe03fd009e84324102e04e301718232c05f602ff081f4135e12d20d1e8266c140409fa0d33066a84392095b0793008380ea40a02085903fa81fec10120a8904aa843341b76067702438119e1a06099308e04034e06de0501042c82024109a046f05da8230c1ab60ce90187830541352086f033b81acc21ba0cad0343401be002e10f7005f81ad40f5600090030801ac05c2077f08d3821641f8208090069801bc065b01d305ce81ae4085a10bb0707401be017e0fc108d38005c00d600610004843dc0d6a00d3078e8216403160793017082024171203c3073b801bc052201cb0280821640fea07fb023380cb41d420845024583a7c1a160e4f06be809ca08cf0501042c821ac090e0469086682cfc0092047b086e401be0ffe064b03fd843540e0e09e3050781eac0c4206350280821641012084d023782ed41ab60ccf0727822c4182a0dcf025581ce401b6047f0359801bc0ced03c3800481e4c002e0b89073b81dfc05c2010703cc80184075211a7042c802fc00d610f7035a8062c0f56064b031081ac40c6a050107e081c4c0ff6080905ce8070c18f206b900d480674035602ad03b5810b41ca20a7704bb83bbc018e10bb042681c8c097a001507e44062e0f2607ab017081dfc1db20c13074f8074c1f4500d383ff8200c0c9607fb086a81c1c13c60a0f03d5818840c6a0501017081dfc10b207f504048197c1522084d023782ed41186093705a98356c061e0ccf05528393c11620b65060a812ac17ba0677039c811fc237206b3073b8380c01ba006f00e982e741ca206b88037c1ccc0efe071303fc81fdc020e099301d48030409c2094f086780704104a01d5052a820dc1072013704a181c64164d00098030801ac002e02e103bf802fc234e0859087b83f040e2607f903fb8202401a602f501c4801bc100e03eb01f380fa402ee018b0058802cc136a04670335823240cce06710321818bc0cc602c701488075c03b6019f012d819a40f5600e1044e832f41d7e02b300c28260c1f22021701098196c0f7e084501e1822bc151203f505648320c1fb6024f05e88238c134e04d5000480afe0eba029880c5c0f9c07d60807017081dfc095a079300c581bb41a460c2708dd4062e0f2603e701f580b840efe00e105c48062c03a60285015f846ec1776064f03688247404b601a1083c809cc04ee02b300c28252403c60a8b015281fac0fbe016304cb412b605c2077f042c826d408ce066b0333819c4058e029100cf8096c09ea00e1013980abc0cb60a89024bc3e442129006f80308034c071202f500358005c05c2077f005f8469c21ee07130404801bc016200b3018180b8c136a0467040a8199c0ce2101300a980b1c1582021b046f40c0e0efe031f019580c8c03e2066703388404c02a60f5d014d401be00c200d301c480bd400d60017017081dfc017e11a7042c843dc0fea071304048037c130a02e3040b81cec101e006f00878074c050a046703c980c0c092e06ed06bc81eac2376072302168271421760bf8824bc1dfc05c2038902338216410120c13034780374092e06e70216842ec04e604a1812f8127e07020aff01c14125e0f2602e1012d841e404e60f9105db40c0e21ee11a7000b81dfc05c2006b00308034c0712046703c98216408de0bb5077b80c0c237606ed0373812561f2210788233c26d40535006f80308034c071202f5040481c4c01be02e3040a840dc1026073b040b8261400d60017017081dfc017e11a7042c843dc0fea07f903fb81fec0432079305c48041c07520303022081bb413ee065706bc819040db2062d034c81bd41a4607ab062781c8c144e0387038480d6c215a01c100e5829540e5a071b039781a0c1a320051002380d1c00de0c4d05db41106002e079305c480bd400d602e103bf802fc234e0859087b826ec01c2068f01c08304c04be029105f7809cc15120bb706e180f16110201768181c1e4c00c200d301c4801ac002e02e103bf802fc234e085903fa81fe40fee07fb023782ed41dee0ce9018783ec41e1e0d79034c81bec0d0607ab0391837320433080904da807c402a60b88806fc01ac002e02e103bf802fc234e10f7040480c7c0656032300f88037c021e011300c58074c050a029b018181bb404320c108181c0b840efe085904048304c1776030300d0806b40dce042d0777842ec06eb04c3013940c0e05c2077f060981a3c01ba062503688193c0c7208590389820240386074f03a281ec41f660fb905d880144174208f1065f8370c1cb2067b03738005415620ace814dc199c18260670806fc2024017e031f00f880c8c06560017017081dfc234e10f705c48037c02a6021900d3826ec0d1d0219842c81fd40431) (ReplayFast.packedGroup 2 0x2e103bf843dc0cce00d300e98005c0efe02e100358002400de11a7005f8018405ea0389047e843dc0cce00d30148820242026073903d5821641cf60fc103fd826ec020e0b8901d4839dc065a0a890139809c412a604bf015380f0e0a5a04ac8196c0ea40ff2061b03fb818bc144e064303fa8363c10b20e7b03bf81fec10120dcf032c803040e5a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2e103bf8070c18f2094f03da80ab40ed60a77006382f0c140209ff04f5833bc18e60907054b8122e096e0d0a8196c469c017e0061003780bd400120389047e801ac002e) (ReplayFast.packedGroup 0 0x119e1b760467033d4135e075206d104fe827b419e206250327818e40a02))))
def a6 : List (Nat × Nat) := [(4,0x3f81fa0f8064830013208703c81c00b0041), (50,0x16102800f406002d012808001c008), (55,0x3f41f00c906002d813208703c81c00b0041), (105,0x2c00ff070032416e0a804c821c10006102c013c050020), (111,0x3f81fa0f806483181800b705a829c13208703c8160082038), (197,0xff07e83e01e20e0068030016c07f03c81840b004f02080e006c029), (268,0xa003f81e20c906303001700a604c821c0f206102080e006c028), (333,0x2c00fe07003381500800308160050020), (351,0xbd03e80f807b03901a80b401f), (385,0x3f81c00ce06302dc14e099044021c10006102c010406c028), (406,0x1fa0f8073032418c0c004c821c0f207002c0104070028), (442,0x2f00f807b835c16e08003c81a00b0038), (481,0x1fe0fd07b03d01e20e9073032417c0bc05101f80f8070), (482,0x7f03e01ee0ef06b02f81700b705302580f2036), (544,0x5001fc0fd07c03241800b805b82c015c0a604c821c0fe07902c0104070029), (563,0x28010007f83f41e20ef074039819c0c906303001780b505702b01500a204c821c10007903801a409c04101c00d0052020), (581,0x7f83f41ee0f1076839816e0a2), (586,0x7f03c41de0c003f81e40c205702080f8070030), (587,0x7e83c41d00d005781fc0e006f), (591,0x7f03d81800b805b82d415c0a604f025807c036), (592,0x1fc0c005c02dc16a0ae053027812c07f03c81dc07c036), (598,0x3fc1fa0f607883b81cc0c905f02880fc070), (614,0x7f83f41ec0f1077032418c0be05302880fc070), (619,0x2be85801fe0fd07883981c00ce05c02dc16a0a204b01e40c2058028013808203d01d00d806801e), (657,0x10007e83e81e80f107783a417807c), (662,0x1fe0fd07a03c41de0e906482f014407c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf087b82024100e00df005880c0a00af00bd000481e5c00d60017017081dfc017e11a7087b83f040d6a06bf06098073c00e60071040380f9c1e020baf01b74002600d60017017081dfc017e11a7042c843dc0ff608090030800240a02006f017a80e2411fa0057040380fac07ce03e9046380d741a160ea1002e802c40cce065b033581eac01a6073900cf8075c1b360b3f025280fd4103e0fda802ec469c10b20009028081fec00ae03e90030801bc071202f5005f8201c118e035d068583a841b1a080101f380fac11fa0e7b00358005c05c2077f087b81fe40fee0809002e803040f56041100e980a44093a0b890339819f41386073900cf812fc12360273024682e2a082307ab028080b840efe0c1300e1831e40356094f02338342c07120501042c836ec1a260d03040f840dc19460e59059d8145c1cdd00c1887b8469c017e00170035800240a02006f003080e2405ea08fd042c839ec00ae080701f580f9c0ff603e9046380d741a16005d06c684594100202e103fc81fdc1012091d033d81274018207af07dc83ff40a6e046b01f7833841cfe0b51040f82074105e041101e78327c129e053b80d2825220a6f07fb06858140410b207f903fb836ec1a260b3f06708207c103a0b9501f08328c15d5049d842c823f41cf60501017081dfc03a60291008382e24132603a904e1812fc04e6027705c582a2c08e704eb0271403060a0202e103bf8070c1e5201a500608119e08d60d33022ec34041d3900c1863c8253c0efe02e100e1806941a1603890280821641b760d13068183384103e081d081b8328c0dca0f3d059d8065407c20b4f061d4017610b20ea1017a80b840efe0667032d819ac0f5600d3039c8067c03a6029100eb8366c17120b3f04e182a241ac1005788d3802fc00c2006f017a80024071208fd0280801ac002e02e103bf843dc0ff60809019680cac06460329002e802c401660667080981eac01a60739029b811ac1a660057073b842dc02160d270060819aa0217048306808030e19f60c048060c2024234e00bf00308002400de02f501c480cb400ba00b1047e843dc002e02e1003580cac0646032900598404c0cce07ab03bf8034c0e720537023581fec1a660057085b803ec1cee0859073d8232408ce0291033481fe40c3607f703178289c0c8607f506c7814041d3a0da102568394c12e20659025f8207c093a072d013c8409c14aa0a8b012581c6409ca093904a78403411e60a06802bc1dfc05ea0389047e8199c01a601cf00e98202411920669039c81fe40c3607f703178289c0f5607f506c7821641cf6050103fd8042c00ea0ba1003d80ea4091a021b03cd83a741b42065903968030c01820057052a81c540e32042b0335824e408b9042b81c480bd40ff207f704048114408560ac1054b82f4208bb066700d5819a40c86050104b8809d4140e037d06618342c19c20763026f811cc10be045c829bc073c101208c9033481fe40c3607f703178289c0c8607f506c7821641cf6050103bf81fec1b9e10eb032c81cb414aa0dab038a8370c07fe03fd009e819ac2192081f049c82cfc0616048d0173801d401f6100d05038233c11e5046780ec819a40fea0d8f0280821641512026d06e7843ac0cb2072d052a836ac0e2a03ff04bf8247c1bca10c904a7819941bc2097c8196c140410b2071303fd8231c05c6035d040b83e6c1a26046b073f40176234e08590004802fc00c2006f017a80e2411fa0e7b00358005c05c2077f087b81fd40e2607f903fb81fec101207ff019580c8c0652032d002e81eac08ce010f00e980a1418260b9d00e1831e41c2206930313819440c7606d300d4806740356094f029b8012404e60271039381c8c097e07e904648345414e601990134825dc0fa600d10761414de0a0208590544807ac1f160dbb01ff804f41cb20d0308648207c16760e6f06518145e09960c3a8233c005c00ba07ab003780ca4065a032301958469c10b20009005f8018405ea0389047e839ec0a02006b017081dfc1f8207f503fd82024020e0b8901d481e641cee00c701488072c08ce0ed70024809cc04e20953039381ca4097e02a70464812b4070a052d01ae80ffc1a020d0b083980f8409b604e304a78408a08cf0fc1000b801ac0012006f08d3802fc00c202f501c4823f410b20e7b019580c8c0652032d002e81dfc05c2010701d482e240f3200c700e78075c052207ab0280843dc0fea07f703fd82024151201e300f58077c12aa10cd06dd8370c091a0d0308e080a9c13260c030339819140cfa04bf012b81ce4033e0a97003c8052417ca07e7084c4031e0f5602e103bf81c4c173a01c3063c838440352019d015681dac0d2606270328818ec0da60977053b8031c0e720723039680054182d005d803780ca4065a032301958469c10b20009005f8018405ea0389047e839ec0a020017087b81fd40ff60809034780174021e046703a781d140f620fb9002482ec4219a0dbb01ff8123407c20d690680833ec1cee0c048233c0174050a01d300898043c00de0323087b81a3c0c4a06d10327818e40652032d01958469c10b20009005f8018405ea0389047e839ec00d60017017081dfc0e26080900e1831e40f6a046707078013c00920273013881b9c0fa2073f039381c8c04ae026100d1823241a2a08a500cc82e8401a209768233c140405c2077f042c81fd40ff608090544807ac1f160dbb06e180ffc0dca0d03037383cf4219203e10465839ba00bb10f70368827f413da0cf103fc818940fee06390513801bc0646068f032780ca4065a032b08d382164001200bf003080bd4071208fd073d801ac002e02e103bf83f040ff609bb008382e2407520799073b8036c08ce0517026b80a44039601cf0139809c412a6004f0024812fc054e073f05a282a5c095a0a250502812340a5a070304f3801e41b9e0a0b002e8280a0a2f0501042c843dc0ff6080903a781ec41f720fa503728258c20620d3306f98232a08cf0859073d8041c0752050103fa81fec10120a8904aa8119c2199) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x19d04a7806540332030d02148313c144e06e3017381c2408f604130433831da00c302f503d981e5c05c2077f03768018407ce03e900bb83ca401c201d305c4802c4136a06668030c1bb40f660797017081dfc10b2071304048261405c6068f040a80374041610850373810b4158200b302d682e2418da10b907904017600ae00bd00358005c05c2) (ReplayFast.packedGroup 0 0x1be18f2042d04fb8195c0c82062d037a8343c0352))))
def a7 : List (Nat × Nat) := [(4,0x1fa0f8064830013208703c81c00b0041), (43,0x3f81fa0f8064830016c09904381e40b0041), (46,0x3f81fa0f8064830014e09904381e40b0041), (48,0x3f81f00f107003381920c005c02dc14c09904381e40e206102c0138082036), (55,0x2c00fe07e83c41c00d706a03401920c605c02d41440a004f026412c092046022811007e03c81840be05802b014009e041), (97,0x3fc1e60ea07202f81700b705a828812c036), (99,0x5801fe0fd07003241780b705702a013208703c81840b004f02080f407403801a00c0052026), (133,0x3fc1e20ef07202f81700b705a828812c036), (406,0x1fe0fd078832418c0b805b82d414c096044021c0e0036), (533,0x1fe0df06b832416e0b504c821c06c018), (558,0x2000ff07d03c81e20e406f02dc14407e), (569,0x10007f83f41ee0f407783b017807c), (669,0xb003801be08003081700b0057)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x64b01b78079c01be042d01f380bdc1efa0e0f04c282054171201070701844e40752079902d68171c0b0e0dc308ce8254c068900df832581ac40d3606b5028081ecc0f2e02e103bf821640ff606b900cf82e7411d601d30148839e4020e0953013880ea4054e0345005e81a1c01a3081102ed402f604c20257017081dfc173a024500eb80a4403b2019f03d981e5c0e26020f039c8259c045e0149061180fac02fa0a8703e581f6c07fe08f1026d835fc132e011d04a78464402e9007382808138c094e005d82438232a004311a7002b814040012079700358005c05c2077f005f843dc1f8207f903fb8202410060807001080c7c06560323019480174071200730058802cc0cce101300698083c0e7201cf003a801e41cee10b700688036c017a042d025d822cc08560ac101738372409f500bd83fa8363c101203890464819a421da07f9030d81fdc0c5e0a2704ef843dc0cce00d301228076c03ae029100ec8404c0e72020f03318190c0a0207b3038981fec0cd6019f08c88246c18460149009081f9c017a022f07ff8037c08d6049b0699813f4097e04b7013c82884049e0a1b047181c2418f60e4b08c34037e0cd207b3042c843ac1272118703848386c0f8601f5008581964018f08490253402f60cd207b3042c82024151201e10136840e407fa016f00b8824e4119e015b065b401ce00420fc1087b8469c002e006b00048015c063e032b0191801740712032904038200c0a0207b303cb80b840efe00bf042c81fec00e600bd025d83d9422ee0e0f076483b641cf2010701c280d741a1600c7002481c9c0e52042b06e1811ac1bfd00c781d4821641eca050103d981fec1012101300698083c0e72029100e7801e4045e095301558018c068a04e3032c8370c11960849018a81794069100bd8039800841f8210f708d38005c00d60009002b80c7c06560323002e80e24065208070401814040f2e02e103bf821640fea07fb0404802f403ce00c100e980a440396010704a9809c4009203a9015381c9c0e520345046480ffc21921073026d8138c129e0861046580f84088900c180f380e240f660797017081dfc0e26080905ce8070c18f206930313819440c7606d300d480674041e07390761803440182010700878044c047200490027801e4045e0727039181f34150e02a9002f81f7411920a7104bb82d5403f500c181d48031a017b007307e0843dc234e001700358002400ae0021018f80cac0646005d040381ecc0f2e02e103bf802fc0fea07f903fb81fec10120d8f0321818bc0cc6061b08098034c0cd6119105138083c0e7201d300ec80a4403ae01cf01228067c1d860149003c8308c020e091b00688036c0fce0121005e808bc12a60271013980aac0fd2119a805ec1fe40c3607f703178289c0fea0d8f042c83f040ff608090544823c40cd21189081c8392200e70fc1087b8469c002e006b00048015c0042031f019580c8c00ba07b303cb80b84017e066700f3801cc0dce0d1b022a82d0c085500738004843dc0042031f03338079c0646068f036880cac002e07b303cb80b840e26007301488072c039e02450138809cc0092004f03f481f4404c2073f039183544040609170117401ce001210f7001080c7c0cce01e703fc818940fee0639051380c8c0d1e06d1032783f04234e001700358015c0656005d01c480ca4100607b303cb80b840efe00bf038981fec101201c3063c8068c00de010f008980a140092004f0138809cc0e7e0727039181fa40fa202610464835440dca0ba100cc8382200df02e103bf82e24020e00d1026b401760f660797017081dfc0e26061f0319819240d3e06a301bd81a14025a00b100f38083c0e7201c3048d823ac052201d700e58073c0faa027100a480124009e007903f481f440e460e948010c201c100611a7002b814040012006b000b802fc10b210f707e081fd40e2607f903fb81fec101206b5034d818d40d620621032580084016200b500598197c1522093705a982324109a046f01908333c063a08cb018980c3c0cee005d035c810b41b86040301848182c2192006181b883a0200bb073902808216416ca0809005a802cc119207b303cb80b840efe019f05ce8246c03ae01cd00e780914023e012100a4801d400f203ff007d81f9c1c7e10c902538120c1a020d0303e380174045e01f70271825f407320371021b835ca00bb022500f082cbc00d10021805f83f040d3610f7035a8200c234e005702808005c001207b303cb801ac05c2077f042c820240042084d02378230c06420ccf05b2801740d72042d075e8370c1c1e0ec902d68182c0bb20107011780c24126e0b5301d482a1c11960e80802ec1ad4199e073902808216408de084d05b280c740fea0a8f01908201c0f660797017081dfc0ff6019f05ce8246c03a601cf01228047c020e007901ff823c4075210c902538120c1a06005d00f380cc40b9e022f00318306c0ced005d8280824dc120208cb033b8264c09c50021887b802fc0d6a11a7002b81404002e000903d981e5c00d602e103bf821641f82071303fd8197c03ce0f1d00c58008422ee0e0f0024839e40e520f0c8010c197c03ce064b031081ac40c6a069b03d981e5c05c2077f035c8067c173a08eb00e980a440396024501308095c020e027100248013c0e460ad303e8835fc14da020100108019c045d0057800481e5c00d60017017081dfc017e11a7087b802f400ae02f501c48017400c2006f01f380fa42376017700e980b1c00e20b890058826d400e606708038c03841a45006f887b8469c017e001700358002400ae00bd01c48017400c202f503d980b840e2608090171820541026080f003780b1c00e200b10059826d40ce210b70560801ce0412089d0335401c6234e00170035800240f6600bd002b80bd4071210f7005f8017400c20809038980b8c102a08130407801bc052201d3040b826140f2e02e1010c82e2403ce04410691809cc070204c3047b401be206e02e103bf821640ff207f703fd8202423760c1305ce801bc0385) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1c3047583b6403a6029100eb80914097e1133013881fa401f6020f039c8259c045e014903ea81f2c0fb600e104db403ee0d0a08110098403860f6601c301228072c03ae020f039c808bc029207cb03ed822940e460bf907b44037e00420057000b800240f660797003580b840efe00bf08d38216421ee0fc1038981fec1012069b031a81ac40c42) (ReplayFast.packedGroup 0 0x1c30797017081dfc0e26061f0319819240d3e06a301bd804b403ce))))
def a8 : List (Nat × Nat) := [(16,0x1fa0f8064830014e09904381e40b0041), (43,0x1fc0fd07c032418009904381e40b0041), (46,0x3fc1fa0fb07883bc1c8087), (48,0x8003f41f40ec05a829412a07c), (55,0x15f42c014007f83f41e20e607003381800b805b82d414409603c81840b0050027010407003601a00c005e01e), (56,0x7f02fc08203f), (57,0x7f83f41e80f107603a01c80d005e02c010e07c), (94,0x10007e83e01e80e807003581a00ce06482f016c08804381f00f207703a81c40d006102c015c09e04202080d005e022), (96,0xb003fc1fa0e006b03241800b705a82b815009904b021c0f2071030816009e04101c00d0052026), (99,0x4001e20ee07603a01a00ad), (104,0x3fc1e20be057829810e02e), (111,0x3f41f00c906002d813208703c8160082038), (112,0xff07c03c41c00ce064830016e0b4053026410e07903881840b005002080e006c034), (125,0x7f83c416e0b4053021c06802e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65503bf843dc0dd607ab0170823ac0f9209a707e080a7415160997000481a5c10860811070e8076c039601d100ea8076403a6063f03fc81fec175207090679828940c5606bd01c6820ec0fea07f70404820940e6a010701a983df4188e06f903c982d14129a0a5503ce805141342018505468001c02b2030b014c80b9c09aa09888083c1dfc21ee06eb03d580b8411d607c903f580a740c5606d7031f819540d7a000901ce80e3410760fc103fa81c4c10120803040382d9c063a10370050819bc1a7a07a303c982534225a076b084e403060dae0ba90384827d413e209ed067881fe40c5607f7031f8289c21ee06eb03808069c0caa02e103bf80024071a083b03fa81fec1012085702188142c0b4205f5080a822dc158202f9040281ff405e606f9072080ff41eda043b070e81a041aca0465013982fcc08b2028501478043403020bc300a28297a00af0009001080e34107610f704048015c10b2084f02848242c017e06e9035d81bfc05a600c101a181e4c020e010f00dc806cc0dee042d066883d4400de0469060a4043e0dfe025d013980b2c0fee0629031e81fe40ff606d50329827e419e60a2505a281fd41b12085905f982bcc1df20f91034a83f24153a0b7b08cf4041e0fee0629031e81fe40ff606d50329827e419e60a2505a281bfc05a607f506c481424109e085901c6820ec10120a89044f82edc12aa01eb060a811e40cfe0dd906298370c0dbe0e3f000a81bc40dee011901ff83b1c100a1027051f4030621ee0009005f818f40ff207fb036a8194c13f20cf3051281bfc04ba02d3031481ba41076039d01c681424109e03df03fa81fdc1012080705b38030423ae027303c982d140596096502c184762018308590544843cc0946088301a783e4408ea0490805fc20ec073a038d02848213c07be085903fa8202408620d9907de8256408c20835021a801bc08b205f302cf847ba00df083b03fa8202407ce006f0560402d6086207f504048200c100e08c10037c16641c81005781c6820ec0fea080907b881c040d7a0d77037581bf40de6085702188142c1f7a09590230806e4086a11af04608409c23f2059903908390407d603e7077e81be200430009087b83f04101206a3034d81ab405a6025d006c80084041210f9042b810c400ae01a702fe817d417e6100700f48079c1096039104874015e1f8206ad012e80364004210f703518082421f2006f00048142c0862085703d680b4c107607f504ac8118400ae01b9021a80fac07ce080101f482fcc08b20f6308db820d40d0a0843056b401be0862085707e081ab421ee06a3010481e5c05a6000903fa8202410060807002b8069c0bfa0bf3089f8401a00af050b02188215c041207ad03cb80b4c1076080906cc83ef412b20e4100dc817dc03ca08d88010c3f040d5a00d9012e80b4c21ee06a3000481aac10b2084f00108015c0efe07ab00d3801bc23c208eb0544822ba00df0fc10356843dc0d46000901698015c034e06ab02848213c10b207f703fd816840bea006b054482fcc1f22021b025281a1408fa0475040880d4c06aa03ad02f080d0200d70431042c81fd410120f0301fe4015e1f8206ab02848213c10b206ad087b81a8c107607f903fb81aa4019e043106cb830741f7a0959023083eac0372043505f983e4404360685040882b820043000907e081aac0a12084f042c81ab404ba02d3087b81a8c0fea0809040382d9c0042077f03d58069c00ae11e10879823aa00af0fc10356843dc0d4602d3012e8201c0fea0b6700108069c001206ab0427820ec10b20b470401814240ff208090218816840bfe05f5080a823841e0a040101ed815e410620a890177809cc0872041f016583de409c10021800483f040d560509042c81fd4101206a90067810c41b2e0fbd032e83eac1c820793000bc36ac12c90009887b83f040fea080908d382164017e001703bf80b8400d60009002b814040042006f0058802d40166036f01bd826d40cce0d8f006980bd422ca01d900eb8231c1192066908768037c0182066b0070c10ac1a3500c183338083c101208c9033481ecc0e2607f903fb8067c12ce00c101f582a2c049602e3040a8203c061602e701b04037e0cb608110796403060cce019f033481fd41b1e07b3038981fe40fee0809039c8464412ce014906f280fac0cca02e307fe8204c101e0bf50417401be004200570004801ac002e00bf08d3843dc1f8200df017a80384071208c70037810b407ce03588037c01bc234e0009002b8008401be02f507e0843dc017e0017003580384071208c701ae8043c0226079703d980b8403ce0ed903898041c03a602390142805ec18f209530138809cc129e07e90152812fc070203cb01e7803040d2600db00128083c0dba026901178065404d607cb01294041e03ce07b303cb80b840efe0e7905c48041c070203a903cc812fc04e608eb013e80a44033e01a90563831e40c4e063b036980ab42339006f80048043c03ce00df07e0843dc234e00bf000b801ac00ae0021007080e2405ea07b3017081dfc0ff207f703fd818e40c4a0a2700ce801bc1c1e017b0373406760d1e08e90796405ee00ae000903cb8005c0f66006b01708043c03ce0ed907e0843dc234e00bf00108037c01c202f501c48231c06ba050103bf81fe40ff601d301428070c18f209530138809cc034a094f0152812fc02f6038101e78036c1e7a0e5f021780bac0846042106c280f8c03170d01027f4036e0a0207f903fb811ec1ffa0b8504be401be0f6607970170839e417120381006d812fc097202730148801ba02270859038981fe40fee07fb04048213408de0ce902ef8101c0622036d01b380b8c00e603e906854043e1f8210f708d3802fc002e006b00048015c004200df007080bd4071208c701ae814040f660797017081dfc10b2071303fd82024136a066700698074c052201d7073c8041c070203a9025f812ec09720273013b819ac1a160a89054580a9c033e04e302758129c102e084501718196c07d609668070c1ecc01c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xfa88060c015c05c2077f000480084071a10f707e081fd40ff207f703fd81c040d7a065506bb81b5c0dd6025d006c8069c0f5600c1074383a24182608eb010d8085c042602c70148807541c3a06970159832641516029d03f581f24132e0a850083821540dc20195008c81cbc026e013b0543807f40286078f052a81c8c1d9e066e8083c1fac0dae) (ReplayFast.packedGroup 1 0xa1c3ee4210a06e70087c10b419a2006e8083c2164071a083b03fa82024086205a102ff817d4202a08b704028430408f6))))
def a9 : List (Nat × Nat) := [(4,0xfd07c032418009904381e40b0041), (11,0xf8054021010007903b01a00b004901c00c0052026), (16,0x7f03f41f00c905b02d013208703c8160082038), (43,0xfe07e83e01920b604c821c0f20700300160082038), (53,0x3f41e20e8070832416009904381c0090018), (55,0x3601ae0d406803301920c105c026410e041), (90,0x3841a80d006603241820b8053826410e041), (95,0x7f03f41e20e106703241820b504c821c0c0041), (96,0xfe07e83e01e00c905b026410e0790380160082038), (109,0x1fe0fd078837019a0b504f026410e07c), (111,0x7f83c416e0a8053021c05c028), (112,0x1fe0d706482dc16a099043815806c018), (131,0x3f41e20e1064830416a09904381c00c2041), (135,0x35c1a00cc06483041700b504c822010e041), (137,0x3fc1fa0f207883241700b505982a414c09904b021c0e2029), (161,0xfe070034019c0cc06483041700b504c822010e08003f81e40dc061027010407c020), (197,0x2000ff07d03d81e40f1072037814407e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x697055781e240e72021b006e82ae400ea0a8f08924050e004200c1007c80024071602f5080a80b840efe083b087b83f040ff207f703fd820240d4606eb03768050c073a085904278142408d603df0615805640dce042d055383334021e05a50173811ec127a01a3821b833f202b301a1012d8056201f3000901c580bd4202a02e103bf820ec21ee0fc103fa806940f560239042c8213c0a120a8904578128c182a047d023a809ac237600f90356835e40d06039d06ec81e3c191203df062c8067407d201a2807cc0024071602f5080a80b840efe08590544809ac237610f707e083a2401f1026b8404810b4154e059906e1403e6058e0f91023a811f40a12084f03d580e2c05ea1015017081dfc107600f901ce830ac1912089d024881a4c0dba067d01f48220c0f12073300d1403e61f2207ab017081dfc0d4e0219084281a1401f2026981918094e09120176811cc3f0421ee000900d280e2c05ea10150404844741c3a01fb0111810b407ce113107e24088e0e0206f9010c81a5c035a03b105c080c8c0789021983d580b840efe021b0101c0374210901fb83bf80b840e020c1301638069c04ba0e890579806ee0d2e01ad84218332a034b06a3037582a24028500c1801080024107610f707e082024017e06e9035481bfc05a600c10104805ec034a084f02848168c18560aa3063281bda034b080900bd81e5c0dd206ff010481eb405a6038b017a81c4c220608a105b0808dc04be025b05c081bdc0d2a042d01f382a9c155e00dd04cc815fc1571017b80f48079c0cda00d984258381a018300090010802fc0dfe02d3041d80bd407160fc10354840dc073a10f7037481fe40fee0809037e82164109e0509061580f7c191203b3034a8086c01820c65037b810b407ce0aa706668043c155e05a50173811ec0982093d02528124409a609448060c1bfc0dd20695010d81bf40a12084f042c80b4c0fea08090544822bc09460c15023a843241f6e010f02488445c07d2012501ff402fe071602f5041d81fd40ff207f704048215c0862050b06cc83ef4118204610037802d40b320591021a810f41c82093d002bc0fa402ed00218004820ec21ee0809001080e3400ae02dd005f81dfc0182017b042c8213c0a1205a3048582b041f9e00d908dd80b1c05220273011180694115a06be80d2c079c03d202dd03fc81fdc0ff60f610338841ec1d9e10fe806cc1ecc0efe02dd035a81bb401b2090d0373405ee0f66077f03cb80b74071a07f503fc81fdc0ff6080900bd806940d7e0209073e8304c0cbe01cf01228212c045601e9076780cd40d0e0a91006e82662034b017b03d981dfc05ba038d041d81fd410120f6106bc80694104608550371806b41a2e0f37021680f9c05ee0cd1056083cec0dea000102cd806540232119480d6c1e5c05ba07f503fc81fdc0ff601e900f3819c41d9e0901019a81a640d060b67006a8441a034b0f6103d980b741076080900d283cdc085a03e7017b82b040b320dc308a88441415ce0f4080d2c0b740fea07f903fb81fec101201e900f383aec0ce2084b076780cd416ce10fe80bdc1ecc0efe0797016e80e340d6a06ed012e805ec1032082300d283ce4121a08eb088080f9c05ee0f7d00d680c941dc501a5835a80b74071a083b03fa81fe40fee07fb0404807a403ce0667072a83b3c066a0803040382d9c206e0f57087d405ee0dda07b303bf81e5c05ba083b0404803641e721101021680f9c05ee0ac102cc8454201b306ed012e81ecc0efe02dd03fc81fdc0ff601e900f3807941b860667037383ca41d9e01a1016383c1a01830057005f81ecc0f2e02dd000480084071a083b087b81fd41012085702188142c0b4205ff02fa84054116e0ac1040280bcc1f9e0e4101fe810ec03d204650139806ec05260459061e8219412f900bf802b81e5c05ba0009001080e34107610f7040480304109e050902d1802fc12160ac1037481aec0dfe06f707e78082403660bf300f3846d40cd900c1802b81e5c05ba0009001080e3421ee0fc103fa81fe40fee07fb0404803040dd206bb037f81eb404ba00d90881807a403ce01e503368395410960ecf019a844240d2a080705b383e941eae104300d981bda0183005703cb80b740012002101ce80e34107610f704048215c0862050b06cc83ef412b208e502308043c086a0fcf006081eb402f606bf010482d8403ce115b032f405ee0f5a0431042b81e5c0fea017b06bc81bec0dea06e308e883c7c2241017b83d6810c410ae0797016e820240372110308d78079c22b608c108fc8450c0cd500c183cb820ec101206b5037681b9c15ea045908d7820d4118203df04258450200af0009001080e74071a083b087b8015c0efe02e100608213c0a1203df0083805ec0d6a06bf03d58069c034a0a890486823ac0d72025f021680f9c05ee0eef00d4c20d4155d01a58083814241076038d04278242c10b202e103bf822bc182a0f91008783f3c2135017b80048008400ae00c10083820ec073a038d04278142407be090b042c80b840efe10f70404805ec0f5601a5068b806a41e6e042d01f380bdc15820f3b00878305408d20ee100d5820d41db901a9812e8069c02b101a580bd800240042005700608041c1076039d01c68213c0a1203df04858216405c2077f087b82a24115e04a3060a83a2408fa0475034181e3c033a010f07e7846ec0df6019f00d24043e071a080900874069603b601d50148811f40fea0d7906ec81b8c08fe07ab013b80694100a03eb01f3840dc0df60c9d037a4069603b601d1023e81fd41af20dd903d582164101201a3017c80bdc013e06fb083d8268c1f5a067080d1c2a2410b207f5038982024206e02e3086481cec07fe0127052a406761106034f062c405ee00120021002b80304020e0509041d80e34109e090b042c80b840efe10f703768097402860469054480564035a01a1037382474202d0159813980a4417e601c307c8824fc1f71014383768041c0a12083b01c68213c12160859017081dfc101208af060a83e440285) (ReplayFast.packedGroup 3 0xa16219204910611808e607d203fe80fdc002402b205090427821640182014303d58008401f2038b017a8405405c2077f041d843dc1f82080900d38304c121a08eb00e980b1c052201d700e78097404be0255012c809c4170201a5021680f9c199a0aaf040780ecc104a038501ef80da4218501a580d381eac05c2077f01c580bd4107606a7032881b4c0d261037061581e240e72021b061781bbc021a0149003a80ac4049e024b03ce81f040fc60a8104d382c440bf2029880acc0304028607ab0010803e40012038b017a8405405c2077f087b81fd40e26080903808447403f601a7060982434044608eb00e7810b407ce0aa705948097c0b32))
def a10 : List (Nat × Nat) := [(16,0x3f81fa0f806482d813208703c8160082038), (43,0xfe07c03581920c705f02e016e0a604b021c0f2036), (95,0x7f03f41f00e1064830416e09904381e40c0041), (96,0x3f81fa0f8064826410e0790300160082038), (108,0x74030416e0a904c822010e028), (124,0xfe07e83e01920b704c821c0f207003481840b0041), (135,0xd706803301920c105a826410e041), (161,0x7f03f41f00c904c821c0f207002c0138082038), (172,0x7f03f41f00f0064826410e0790380160082038), (189,0x1c00c105b826411008703c81c40d2060), (206,0x3f81de0ea06702fc14e07e), (209,0x10007e83c41d80e406d834019a0bc05802880f8070), (210,0x5f829c14009704001fc0fd06b03381920c105b82c015c09904381fc0f207503901980c20560278104070034), (212,0xfe07b03801be0d806b833818c0bf04b01fc0ac04f), (214,0x1dc0c105b82bc10e02e), (221,0x3c01dc0c105b821c0e002e), (253,0x7f03f41f00c904c821c0fe0790380160082038), (257,0x7f038010007f03c81b80c2057028010405e020), (268,0xfe07001fc0f206102b813c08202f), (273,0x7f03e01e00e006b03041700b704b021c0f2070030813c082036), (284,0x74039c1a00c9062022010e048), (297,0xfe07c03c41de0d605f02e016e0af05302580f2036), (308,0xfe07c03c41de0d605f02e016e0af04b021c0f2036), (309,0xe806b83401920c105b826410e041), (322,0x14e07f03f41e20ef07683a81d00d406803381920ae044021c10806e02f015c09e00e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc10004800840a0a083b087b83f040fea07f903fb81fec101200f9042c8213c15120e4f0457826a411620c150246811e40612077f017081eac062a031b009380e7407be01a501a982d1c198a073b0400804f403d60125019a8246c033e066a81a9c1fec109e0e4f041d81414073a03df00d2836ec1f360d03060a821641b9e07f5040481cd4072a10cf0173813840bf605a5009e80d3e100a030a8198c2164115e048d03fa81cec10020c23009e4049e001200f9054483f0400420309018a803040f5602e103bf82164109e08af024681414182a09a906e7843dc0fea0809034d81a840d4e10f5033a81a140e66019f05ce81e3c01aa073906848246c05220b9f009380fac04ee02a707ce804f2063707ab03fa82024071a0391035381a140cba10d100cf81ce407d6091a818ac213c0b4205f5003540c2610b2084f0544822c408f20505060a836ec0ff60f9b06e78393c107607f50404807240d520d89033f80e34073a0d0306ec80f7c034a030901ca8433c194a04e1000e8169406360d9302ea80cd20613050500e482a24109e0859041d81fd40ff207f703fd82024168e0cc501a18200403d6013c80e4c213c15120c15042c810c41b3211a907d5403e601820021000483f040fea06bd0355838741aee06f901c68099401f2077f017080a9417a6029100e5809dc0392075704218211c1096096f034b81a040046109e80e4c0b840efe038d015282f4c03a201d500e481eac0d7a026501ce8141410760809048580f7c0776069703c482e7c054e0309017c8200c013e0023062340c261076050501c680e7407be03bf054581fd41aee07f903fb82024206e06f3081380b4c061602e7048282e14126604e3081882a1c0dc20303839782cc205a7072105c940a96101208570218817d4202a0115840280ff201f3038d037c81fd41aee0505041d81fe40fee06fd07b88215c08620fbd047283e9c1e3e06f304e4811840dc2043d048281d5c10961121069e838ba01830009001081414107610f707e081fe40fee0809035181ad4071a00c103bf80b84022a00f903cb81ecc054a042d01f380bdc15820cd105c8840540b4605a702d28167405ce0ec906af82694126a0a8702cd80ab412060ce502648349a055b04cb042e825f2054b00210060803e40f6602e1000483f0421ee06a301ce80e340a0a083b040481b9c12620291014980a14109e060502fb817f407be0c7901df8253c01b60f3d0217837740349028583d980b840efe000901ce800840a0a10f704d282a1c050a0c7904a780aa41bde04df0258834e41ffa0f3c8142c1ecc0f2e02e101c6820ec0fea0809042b810c40b4205ff02fa84054060a08b7040280b9c1c82043b08b8403e600120fc1087b81a8c073a038d001081414107607f903fb81fec101206eb042c8213c1c9e03df00d2803e404b30ac10087816941ffa0945048240696073a0505041d82024085e04b10697822dc0b4a04e0807cc0084018202e1087b81b9c12620291013e809940012083b07e081a8c073a038d03758271c0d1e01070427821640a0a07fb0372803e408de046b03338262c0e9e0f93079e40456004210f7035a8030405c2000907e081a8c071a0625036881414107607f5038982024022a079703d9807a403ce01e100ee8199c10960e6b048080cd412160313033d8200c100e0b67081b840541eae06e503738099403460855036d8397c0e6601f900ca80a4403aa01d1009b809dc01420119012382fa410b2093a80d1c079c10960929073580c44119601e9019a8201c0a0a090b03cb80b840efe039d03fa83f5c168e09810207840c4081a0e610711832340219011580108030400120fc1087b81a8c071a0505041d820240dd60859042782a24182a010f03738099401f2042f062981664116d00f9887b800241f8206a303758216400420505042783054021e06e7036d8373c0cf6073307dc820ec073a038d04e382f7c0946047f048581fec1c9e0f9b008380b840efe07f503fc81fdc101206e5079e8065403a6029100ea804dc021a0277008a80a9c06fe013d08678375a0183000907e0843dc0d46038d0312818e40a0a083b03fa81fe40fee07fb03748215c08620d9907de8256411ca0dad04e481184089e044d021e82d2c120a11e904278210c10960a2503758199c144601e7039181e0200430009041d843dc1f820809001080bd4071600c103bf80b84202a00f903cb81ecc034600dd01428213c0a1205a302f48350c154611bb00e980a44039e02450139809c40c0607e905c0806940d5a0657036c818b40dea06fb034c830ac049e0261010781ce4021a007701178178c0fba079b003182fc2034b00210004803e421ee00c107e08068c01ba028502f480e2c05ea02e1080a81dfc101205a30551846ec05220273030182e0404e207e900e78075c058e01d302848213c0f66090d012c80692050b01a303d981e5c071602f5080a80b840efe080900fd80a14085a0aa70594816740d32020f06a382d84048a04c307c48070a050b07b308dd81bec05220f59068b809cc11ee0b8080fdc329c182500dd81c580bd4202a02e103bf820ec101201e900f3803640ce200dd032e82164109e05090615842e201bb01e7017080e2c05ea101503bf8202403d200d9014d80914039e01d70163819c41ec2020900d38198c0c8601dd00f081ecc0f2e071307b7807ec0e7200dd01f382ca41c2e0075015780c0c043f0255058e407ee071602f5080a819ac04320f6e80d1c1ecc071602f5080a80b840efe080903768050c121a06e7021682a9c165205a307ad81a3c02b3024504e54050e03d201e7006c8199a01f30009001080e2c05ea00c1080a80b840efe083b087b83f040ff207f703fd8202401f2014300ac82164109e050900fd81ab4073a1037064480f7c0d3203ab01d981e24043e042d05538333404d6010f02d280b9c08d6047b00d1820ba043f069903fa835e40f5611bb037d8075c0396019f010f811bc0ce20723089b8011a043f0739042c81fd4115e04a3010f811d40509) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x43106cc83ef412b2046101fd80ff4169a044d021e838fc100a0b85043b821e410f604e3072a816941fd21006807cc00240042050507e081fd40ff60809007c810b407ce02f7009382164109e0a8908798370c080605f107604049e05ee03e70216820ec0fea0809035583874071a039d0668844e40b320dc304c681d6410ae0855081281bf201f3) (ReplayFast.packedGroup 1 0x309833680e34073a02650425824a41caa0ecf048080cd412160311034a819fc16ce08cb04cc8258405020a8700fb843c404ed01278282820ec0fea07f903fb8202410ae))))
def a11 : List (Nat × Nat) := [(16,0x1fc0fd07c032413208703c8160082038), (96,0x3f41f00c905b026410e07902c0138082038), (110,0x7f03f419c0c906082dc13208703c81c40d206102c013c082034), (124,0x7e83e01920b604c821c0f20700348160082038), (138,0x7403601a00c904b822010e048), (147,0x7f83f41e00e8070832418209904381e40d20600240104068028), (161,0x19c0c105b826411008703c81c40d204e), (172,0xb083c00fe071034014008202f), (209,0xff07e83e01c00d006703241820b805b02d41520a0044021c0f207103481840b005702a810407002d), (210,0x3fc1fa0fa06a83241820bf05a826410e041), (228,0x8003f41e20e1064830413208703c81c00d2060), (253,0x3c01c008003f81c40d006102c013c060020), (271,0xa603f81e40ee06a0330190084036014009c044006), (300,0x8003fc1fa0fa078835c1a00c906082f01700b50580280132092045022010e041), (322,0x2e016007e83e01e00d606482d413208703c81c40d006102c015c082038), (338,0xe807083241820b804c821c0c2041), (342,0x8003fc1fa0ec06d834c16a07c), (361,0x11803c815c0700370100064028005), (385,0xa603300d805c02a814009a005), (388,0x4001fe0fd07c03c01d00e0064830416a0a2050026412408a044021c10808003c81c40c005802b814009e04101c00dc060028), (394,0x3f41e20e8070832418209904381c00c2041), (408,0xa703fc1fa0f1074035019c0c9058023c11008703801780ae04f), (423,0x6382e014009904a022010e018), (425,0xff07e83c41d00c906082e016a099046821c0e0041)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa25045280ba4178e015f06724041e1f82069b0060803fc0f5a0797016e803e40042000904048215c0862010703bf817d4025e022b05b08091404ce10f50132804e61a4a0eee8097c083c0d0a0811042180eec1c02012784018201c22a1010782188215c1f82069b034f819240c66061f0060803fc0f5a0797016e803e4001200210282820ec0e2607f903fb836641f7a09590472836b413920461035281a840d4e10f5021e82d2c22be093105b08240c0cea029301078458c10220684807fc002400420505041d81fe40fee07fb04048049c10b2084f072780aac071a039d012c803041f8210f700048008401f20127041d80aac071a039d04e381414109e03df01d780efc020e00ff03d580b840efe01a5048581fec1f360e4f03898098c0d7206b703438067c173a0789047580a4403aa0b9f012b8098404e2095301538093c2062037f01288138c1ad6094f0696811fc0e660139009b804bc02320d7e8131c03041f8210f700048008401f20127041d80aac071a039d04e381414109e03df01d780efc020e00ff03d580b840efe01a5048581fec1f360e4f042c81c4c1a2e0693037781ce406a6046f0235819ac1cfe07c702558098c18f20b3b08374098e0046078901488072c039e0273013882a4c17420263012781c8c1afd03538377814141076038d042780e7407be03af01df8041c10b207f503fc81fdc0ff6080901a98373c09460c150662819f408fe10c9036e820040e6603ff00ca8367419020c78807fc213c10b2050503fa81fe40fee07fb034a8194c1b12063d04fc818a40daa06bb03c481ce419e611e30512819b4168a098b003e838c408fe047b023e8296c0cfe0dd9007f80d66002a0cd68083c2164107607f903fb810c4020e0b0e8155c1fec024e002100048213c1f360e4f042c803e401820505087b83f040ff207f7034d80aac0d52077f017081eac21ae0d17021680f9c05ee0935018a811ac1cfe0e7306838106c11220eef0352806ac1a4a08eb01488097404e2024b01ac8114c00de095d023d8138a06b3050501eb80f6c0a5a0d26818ac0bdc07ce042d042c81fd40ff60809020183b04115d02ab83fd8213c1f3608590282820ec0fea07f90404810c4062a02ab02d0817fc202a030503fe815e4104a08310177810e41f2e0d31072240aae23c602ab032e40c560ff6084f07cd8393c10b20505041d80e4407ae03db00d180aac0c0205ff018a811ac1cfe0359022f813ec09f2088f02498364206b304df02708124c0637088f027e40aae0862085903fc81fdc1b320fbd04ac836b4183a09c902308113423da082e8093c03e40182000900108141410760fc103fa81fe40fee0809035e81aac1aee038d01ce8049c0efe02e103d5805d41a2e0e0d037c810b407ce02f7066882b04126a0b910379800040b3602e701558206410aa0d5d037082e1420320195008c8464a0557042d040480e3405ee0b910173820ec158205a502cc80f9c1b86010f06ea8454410ea069701558160c164102ab81ce814140ff207f703fd825bc0cde090504948132c19cd017581c681414107607f503fc81fdc101208570218818040b4205ff02fa80a94202a08b70182820140ffa02f3017383904170a043b07b68119422920447043f821f41d4d012781c681fd41aee0505041d81fe40fee06fd07b88215c08620fbd04ac823941b5a09c9023081bcc0dc2044f037c810f4120a075704b781c8c23e900f980608002400420505041d843dc1f8207f503fd803e405ba01e900f380794024e08590427818140b460dc300ba81dfc238e01a3071980aac073a03df018d8363c0cd210ed02538121c090604ef085440c6e10760505042780e7407be085900f381fd40ff207f703fd82024125209b5049b8201c1b2608cb08698339c120502ab83bf81fe40fee07fb034d81a9c0cba0b9d0767841ec039e0e3b03424068e071a0391032e405d60c0a084f042c8079c0a0a083b03fa8202402ea06a9033680e34073a09b5049b80f7c100e0b47086980efc1302040d006d405d610b201e500f381fd41012043106cc83ef4236e0eff032f4049e018200f903d68079403ce01e900108002410760fc103fa82024061201270560810b407ce02f706e18167417220e83042b82154126a0ed302cb81074200e102b03364049e1f8200090184803e403ce01e903cb80b740182012703bf80a9402ea082304218211c10960659032f8419c0cb60b9d006a8073c1fde0b9e80bac002410120fc10060803e40612012700f480a940636039d03d68079c0f2e02dd001081414107607f5048580f7c077601750349819ac12520e55048080cd40622067d05478232c1332096100e782a1c03ee10e7063c405d61f820009001080c24101200c1007c8049c03d202a5018d820ec0a0a039d01ef806940776090b03bf8079c0f2e02dd087b81fd40e2607f903fb81fec173a0b9f01488075403a201cf01228068c10aa0175019a8201c0555017585ce80914039e01d7014880764033e07ad00f38359c1b1e062f030d819a40cca065b013b8464402320a2700ca83814041e073904b3805d400ee017f03cd832e4231102ab83d68077403c201e700f480cd4151e0999030e81a2c0d0e0691034682f8c04ca00a100ca838141602027703f78460c17d101a3807c80b74001201e9009383f04061202a503bf80304173a01d7040480c6c1076002102828242c0f2e0b9f00cf80e7407be01a501df81eb421ee07f503fc81fdc0346095f04b382a1c055603eb04c0841cc12060b8501ac80d76086e097c81acc2024130201e707eb838fc07ca102a80d1c1414073a03df01dd8079c03d207fb032d81a4403460be280d2c0ebc073a083b03fc81fec1012042f0175812c4034a08b701bb8132416e1031b83bf8079c03d202dd03fa81fe40fee07fb034d81a9c200e0b9d042583b3c066a01cf034282d9c1c75030981c680e44200d01278060803e40f5a01e500f3807a40f2e02dd0004800840a0a083b07e081fd40ff207f703fd82024024e06a9035d80c240ded) (ReplayFast.packedGroup 2 0x631034881a3422be06728083c030401fe07ad03cb80b7401f20009001081414107610f707e081c4c0ff207f7030f818cc0c92069f034d8440c020e06a903bf8435c1a2e042d01f380bdc22ee0ec9049a8351c134a022b04bc836cc0d0a020704088210c07760e67055f83804064e0d27032e8132c09920b8500248013c0e4e0b45039181f341a82))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x12f031a81ac40c42064b035c81adc22d606b28097c1eb40f2e02dd038981fe40fee1103009781a4c1de20eb080afc008c1a9d012f83d68099416c2020f030e8191c0d16) (ReplayFast.packedGroup 0 0x25f))))
def a12 : List (Nat × Nat) := [(124,0x3f41f00c905b026410e0790348160082038), (127,0x3f41f00c905b026410e0790380160082038), (131,0x7e83e01e00c905b02d013208703c8160082038), (147,0x3e01e00d8068032415e0a7044021c0d0048), (151,0xfd07c03c01c20df06d03581a80d0066030416c0ae056027013208704001e40e206803001700b004f02080e0060006), (156,0x16007f83d81ae0c904c821c10006102c01580a0020), (175,0x3c015c08003881a00a004f01f00dc05e029), (186,0x3fc1fa0f007083241820b504c821c0c2041), (209,0xc105c8264068028), (210,0xff07e83541920c105f82e016c0b504c821c082034), (388,0x3c01820b904c81e40d2034), (394,0x3fc1fa0f1074035c1920b004c821c0e0056), (397,0x8003fc1f40f507983b817c07e), (428,0x2b015006c03400f007002d0148030010005), (430,0x8003f41f40ec06d833416a07c)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b9018e8333c168e0901035d80c2c1062039505ce843f418290063800480084020600a900588040407260105041d843dc1f820063005e80bd4019600dd028280ed41ce2017500d28035c073a0cb108cc80964166a0823006980434048a11a280d2c0bd4019600a9005881aa42332066c80bac0bd4015200b10351846640ccd00dd8010802f405ea00cb07e0843dc00120063040480e4c107600b305608040c015200fd005880404020a00ff03d68041c01ba11bb00fd809140ce20d47042580c7c125206990097c0ec402ed010783d6805ec0dee06ff01048096c11b500ff83768050c0dd206e7082880834041600c180d681a3a017b0fc1087b8002400420063040480e4c107600b305608040c015200fd005880404020a07f5032f81ad40d3606b9042581eb4073a00bd0282809640d0e00c1035d8067c038601cf0122826641a8e0a91059c4030610120021000480414072601010058803f40152083b005982b041f8210f7003181ad40cbe084b005e81a6c02ea1160805ec1eb40d72065f03fa81fe40fee07fb035f83f3c041201b3046c80abc03d20b39015d83b3c1172099906674018e10120393041d802cc158200a90058819bc0d7a06ab037580bd423320fe9011181bf200430009041d81fd40ff2080900108018c05ea038b005e80304109e05a306588312c1a86030b01d0815ec05dd00c180048008400c60005005e81e5c05ba03b501c580bd41ce20505041d843dc1f820809006081dfc01ae039d0658840dc19120b3504118212c01fe010d00978041c073a07b303bf80b740a0a06930377819f41a8e101d0149809140dba027107fe834e42061012f83d981c4c033e0b9d068b823ac048a04bf012b809841a8e0381030e8191c0d16063103398196c0656101e8086c0bd4206e07b303fa81c4c1012106700f38378c033e0b9d032d819a40cb2072d08138075c12be10e906848259c150e01f7038c80fac130202e301f080ca411960e2308188253c123d00ff80048018c1076002107e0843dc017a02dd03cb80014101200c103bf8035c1962084b041181414071603b501ce82cd4028600ff0083c10b4154e0f7d02cc8449201ff10f700048018c1076002107e0802f405ba07970002820240182077f006b832c410960667017a80e2c206e06e500a1839c40cf6062503688193c0c7207b3038981b9c01fe029100e58091404e60271054c825e404c2024f058b8354201ff10f7037383f04001200210031802f405ba07970002820240182077f006b8050c1ce2067b041d80bd4071610370372840740db60ffd01ce81ecc0a0a0285059d834841a721156807cc254c09c100d783d981a8c22fa012d00e1809141a8e0db3006ac06b40d0900c181c5839c40a0a083b03fa81fe40fee07fb037481aa40ca60d89031e827e40c5206d5033f805ec0f5a039d0658833cc1912084b051281a540cda0b4506a3802d6002a098e8002c0ed4071602f50282820ec0fea07f903fb8202410ae0431080a8230417360af702318366408c205910002802d41696038701ad82e62017b002100048018c076a038b017a81414107610f707e081c4c0ff600bd042c8213c1c9e0cb106258187c0c660649034f81a8c06f603a303c9803040d52077f0170804b40f5601c300e98075c021a00d5047583b5c012a04bf06a580e041702032b006b81a1201ab083b0427832c40d4602f501c582164189600c10354804b406f60e71028281fd40ff207f703fd8202403d601ed044f809ac182a04d90353834ac1f3a03310662403061076101504e48362a017b038b073881414107607f5035581bac1aee0d65034080e741962072d0644825bc0d2e0723039c802f40dfa08c503bf81eac1a120a55070881be2017b083b06588212c1ce20d65017a820240862017508fc8448a00c70009001081414107610f707e081fec101200c1007c803fc05ba07ad006a821640c0a0107009781dfc04c602a701c680e74138e006303588192c0d72068700cf82e7411d6029101388254c068a00bc8031c3f0400120021087b803e401fe02dd006081eb40a0a00d50083804bc0efe0263015380e341076039d042780f7c034a03bf04e38242c0c0a07fb04048345c0d2606ef0031831e4129e0195006d81b7200c70739010781eb40f2e02dd00e980a44039e02450086809cc12a60d37003b808bc00c6034506b3824041a9102a7886b81a6a04c705a302fb8181c10b20505041d81fec10120ac106e180f5c1df5012f800481414020e05a3042781e5c05ba083b07e0820240d5206bb01c680e7412160ac104e381bdc0d2a0931010781ce405020075069b8172c0685010782d1817dc10b2083b03fa81fe41012043102fe8229c15ee046107d4820141fd208e102bd82e6201ab00c1007f81eb40f2e02dd007c8002400420505041d81fe40fee010701c680e74025e0259006a81dfc03f6026304118205c109603d9015380aac1d92010f06ae836cc1ffa0d548155c1eb40d7206930778819aa054f07ad05ce8345c048a0e128131c03540efe012f00048041c071a00c1007f81eb405ba00f9001081414107607f903fb8202404c6042d01f380bdc1d920ac105c8826940b4a059d079d80b9c150e02ad04824098e01aa077f0004820ec00420505008380e34073a025900978030401fe07ad016e803e404c606b907aa81a1a04c70fc1000480084020e038d041d81414073a03df00d28242c01aa077f012c804bc018200ff03d681e5c05ba00f903fa820241a2e069303778083c1a8e0d4f05b080a4c048a002305488254c18f20b3b06b3837c4129e0929019a821cc125900d58004820ec00420505008380e34073a025900978030401fe07ad03cb80b7401f207f903fb820240d760695006a8083c1a8e0d4f05b080a4c0046026507e9819b40dee04510425810b405ee0905017382e4204b3084304c8404be0012010701c6803fc0f2e02dd007c8030400420505041d81c4c0ff207f7042b810c402ea0d9907de8256411ca0dad04e481184087a090504218211c025d) (ReplayFast.packedGroup 3 0x16306cf07e88082404ba006301c78008401620bfd00d3802cc1fbe0b608059c09740f5a00b28010c1eb40f2a00208058c1b140d9e01b9012e81b341fa20431042b81eb4101200b10059c3f54015203eb07b18234a016306cf012e81b341fa20b330788402a603d201e504874018e0d9a0fd1036781eb40cc20bdb0010c079c22050009887b83f0410120009041d80084020a03930058803f4016600a9008182b0400c6084f0284802f405ea037b006580e7419620c890069803740ce2065b0335808640ccd00dd84048042201a7066d018f80d0a017b0859040482b040fea065f035a81a6c0d72036f02378485c1006))
def a13 : List (Nat × Nat) := [(2,0xff07e83841920c105b826410e041), (4,0x7e83e019209904381e40b0041), (16,0x3e01e008003f81e40e205802780e006e029), (49,0x7f03f41f00f006002a00f20580278100070037), (84,0x6c03401920b805802a411008703c81c40d2028), (88,0x3f81fa0f807803841b00d006703241800b5050026411008703c81c40b00500278100070037), (89,0x3f81b00d006703241700a9044021c10007f03c81c40d205e027810006e028), (90,0x17105401a007003001680a4010005), (96,0x3b819c0c105b821c09c02e), (105,0x7883801920b805b821c0c0028), (106,0x3b81820b705a021c06802e), (107,0x1fe0f007003381920c105b82d013208704001e40e206102c00d0060020), (110,0x78832416e0b0054826410e028), (124,0x17808003f41f40dc05e02d410007c03c81a00b0038), (127,0x3f81e00e006b03381820b704c822010e079038816009c03e), (131,0x7f03c01c00d606082dc13208804382000f2071030013c07c030), (151,0x7f03e01cc0d606082e016e0af05302580f2036), (300,0x4001fe0c105e02e015e0a0), (339,0x3e01c00d606702d816808003c81a00c205802800e0068020), (341,0x3c01ac0b605702a0100071034015809e041)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f50417825f413c204e904f283fe40e120e1b050e81f1c02b60bd70671810ca030f10f7000483f040d3a000b005e8063c0d9a07f500c383b4c0d910187800481b3421ee06c503fd81fdc017a07f900f483b3c0d12020f0389830dc10120fc1034e824040cf2072d06a98002c0d960be103d680884200a06c700df82b0410aa10f7000481b140d9a0713061b8002c0d960be103fd81fdc017a07f900f483b3c0d12080907e081a741202067903968088404ca019f010781ce41aa601e500ee807840c460637051381eb40d82064d03fa80694085e06c700df83ff403da02f904028200c05e609810875840b4066a0337040e80c4c030e01c304af8464412fe01d7049d82a1c03f20df700a482a2c048e0bf50541820bc02660399020482482030f0265039681a240d820ceb032681d2c178a0a0d03828279c13d20ced04f6827c41402082d05028038c00a6007701408061c14960ca9013b408860f5a077d039083da203db0809038980024186e0fc1034e802f421ee06c503668002c0d960be103fd81fdc0ff201e9076781a240e72020f00cf80694085e06c7081381eb41202067906a9806fc1ffa072d00ee80784031e0623031b8289c0d82064d03fa80c2c03a6081700f683da40386095f048d81c5c0e3201cf0122807cc07d60df7049c80b8c048e0a91070d801d417d609130384803a4201e0a5d0682407b610120713061b81b140d9a06cb05f081fec0fee07f900f483b3c0d12073901078067c034a042f03638409c04ca0901033c81cb41aa60623031b8289c0c9a07f503a581de4140e0a0b04f08279403da080701f580cdc0626117e80f6c1c4c186e06cd03d681b2c17c20689010781b1c037e026500cf81ce403ca01dd00f0807a40ff2062303fb818dc144e07f503fd8202421d602e3081682a441ff2070907f88091c1fe60e1a80e9c07a41252033501998201c168e031101b980dc4130210eb02078232c081a10a7026e406fe0d9a06c3008c80654037b01f9049382c02034b07ad040483f54100a03eb018381df41235018f836582f840d8a06cd03d68188c0d820637032681fe40fee07fb040481b3c0412025d00108069c1dda01e900f08077412020ecf033c81a241aa607390584803ac057602c1016380b240596109b05f682c6c029201c50705809dc0eaa077303bc840140f72102f0363402f60012000b036582f8421ee06c5036681eb41f82069d0389830dc071e066105ed8018c03ce0723005e81d54102a0df903648063622ee11dc805ec1c4c00120c3707e081a74071e0661039181b3403ce10f703628018c17b602f1000581b2c17c207ad0404802f40d92019f04ab80994021a104d014880a4c1f92068900e2808a4002a081100a0c253c150e067901d2824540d8602a90490804ee032a04b10363402f60e260c37033081c8c0d9607f501f380bdc1a820f730603801240163068905b382612001710f7000481b140d9a07ad07e081a740e260c3703fa81fe40fee0809042b810c4107a00b10281802f4001602d700f780b6c11a20e690231836641f7a043d03648113c089a0b4b036381b0c170a026501cc804640e5e10b100a08198417b607230603847cc00920689009d805d616ce0b7c80a0c1b1c0e260c370361804640d920265042b810c4107a08d100f781b140f5a07f50404803f4027602f90402806041e16018d061f804a20277072f008c80994107a07ad01838409c0e420007077e8060416c6018f0081c0884153500fd83fa80fac223d000b805e802c4107a0431042b800241f82069d0389830dc0d9a10f7036281fd41012000b00818198417b601e70391803f404f6027d01478301c008e0689000a81c7410221179033c81b24107e026504ad8245411820305017c8201405d609a307204040e001600bd0058810c410ae10f7000481b140d9a07ad07e081a740fea080908aa845bc01fa029306a3800a40d1205d702c2817741c5a08c108a98390a01fb0431061a809cc0d9204bd022483102005306cd03d6820241a8e08d30344824a4063a0bd9033c83f2c15d2115303614002e017a00b10281820f408620857087b800240d8a06cd03d683f040d3a06230360818dc0e260c37032681fe40fee0809073483aac1b320fbd023081b24089e06c70361810fc16960265008c81cbc0eca00fd033082f6c03ce072308f9825941c56027308a383f24060e002901468002c0ede0775000c82bf42256102e807ec1b1c0e260c370361804640d9a07ad08ad809cc1d720293033c8351c0d120811018e845a2017b00b10281820f408620857087b800240d8a06cd03d683f040d3a0713061b81fd40ff207f701c78198417b601e70391802f405ae02db0468839a408c60d9907de810f4169606c9022681b1c0d860b8501cc809940232072f08588301c00920047034482d9c002a081108b4819e2017b0009036683f040d3a038f03308079c17b602f10058820f40e260c37005e803f4021a06c906a081df40205010d833081c8c209a0265034483f240213083f0082c00540cf100fd805e81c4c00120c3707e081a74071e0661039181b3403ce0bdb0178802c4107a0857087b81b140f5a0809007e8040c1fd20bc1017c81ff40d920825083a8067c04ca073501478294c16c2014500c04040e0e260c37039181b3403ce0503041e810c410ae07f50404816ac229e06c7000083b540d9203e70224804061a220e40807ec1c4c186e0661039181b3403ce083d03d6820240e8e077d00de806fc1fd20bc1017c81ff40d921075013280a24051e0b6107e480604002a071f00a0819e4122a013b0361402f60e260009061b83f040d3a038f033081c8c0d9a01e705ed80bc401620503041e810c410ae10f7036281eb40c4606c1031b819340ff207f70404839a41d560d9907de811840d92044f022681b1c0d86043f054a80994179211f3008c81cbc0eca0b61013983f2411c21147061c838ac040e028d000c81dbc0eea0973012382bf20163083d02188215c21ee0009036281b340f5a0fc1034e820240161) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd4680d2c061c21ee000907e081a74001600bd00c781b2c17c207f9031181fdc0c6e0a27036281b340f5a064d03fd820241bf2019f04ab809940ea2077d03bc80a4405260b61056084014038a0d470114825e41b66020703638253c200202a900c98234c0d120a870361824a41022031d076783ff4122a0f0902368281c0cf203d101e38232c1416) (ReplayFast.packedGroup 0 0x18785f081b140d9a07ad04048061c034a0223836482b04157e077d00f6c1a241dd2))))
def a14 : List (Nat × Nat) := [(5,0x7e83e01e00e1064830013208703c8160070037), (20,0x17007f83f41e00e106483001700b5054826410e080034013c080028), (88,0x32418c0c004b021c10804001b80b804e006), (94,0x7e83e01e00c906002e413208703c8160070037), (126,0x3601a80d00660324152088043815c09e047), (128,0x10007e83841bc0d806a03401920c60500220108048), (129,0x5301fa0e106e82040e206f028013408800c), (130,0x1800ac02000a404a005), (132,0x3001620af02000a404a005), (134,0x3e01800b105402000f206803081600ae04001c00dc060005), (157,0x7e83d41800b5030817409a040), (160,0xfd07c03c01c00c906002d41600a0047022010006d030817408002c), (186,0xc9057825810e08402380dc04e006), (195,0x7f83f41f00f007003381920c005c02a414009904381e40c205802000e006e028), (198,0xff07c03801ae0c9054026411c08704001e40d006102c014007003701800a4040008), (199,0xfe07c03c01c00ce06483001700b5054826410e07902c0100070037), (222,0x3c019808003881b80b8050026811006002d), (223,0x78033018008003701840aa05002000c005a005), (233,0x1fe0fd07003501a00cd06482e016a0b0054828012a08804382000f207103481840bc05802a80a0028005), (246,0x3fc1f00f007003241800ae04c821c10007903881a00b00500278100070020), (272,0x38010007103081600ae04f0178064018005), (273,0x3fc1f00f007003241800b8054828013208804382000f207103401840b0056028013c080038)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf4d002c8102c068208710445810cc0507015d06714025e04620097034c408c605b602bc804bc0b6c0f66083b03fa820240f160d470107803b41a9e1103011882d841af20fcf004b83344158206f503be81c84002700010009402860016084b01c880024107602dd01ce823e403120289016d81ecc04d600bd0559843dc0e2607f903fb81fec10120639032781b440c4a09fd037684404144e09ed012e83e3c10220abf018e80eb407720cf10599809cc0dce02cb013f80a0c0522029304868414403420b2b015981d1c0ea2077d0106807fc0452100507a483ff41eda0bc5033d8283403ea070504f3828140f3a07a503d180a5400da00a1053f800e4006102dd80c480a2405b607b30135800240016083b042580e44156610f707e081fe40fee06a3016b8141411f20c7d01df80e7c0d0a095d06a98351c041e029305b08255c21ea04bd022883bba05af02db035680af60412025d00d383e3c17e50289813580624001600bd0004820ec109603910559843dc1f8206e9035481eb4073a0c5f047c814340dfe1103010483e3c0f160c65071c409ae0312000b005e800241076084b01c882acc21ee0fc103fa81c4c0ff207f703fd8202403d201e700f0807741cd601ef076780cd4100608070548808bc0f66026b01ce8240406261037047c8354c1eae0fcf014280a240d32061d032381a2c0c620691034980824034e0f8f07a784214113a0be703a381d2c0e8202bd016080b1c059202cb0176802841c2e01c5013b81fbc114a016b051f40a260f66020f007682664050201cf013b846ec0e8e074b03be82f9c05da02890154c1bec051b01a7082140a26039e019f0863807141af206f500b58292a050b06ed037381a3c04160f8f0863409ae03120fc1087b80024001600bd011781ecc03ce07f50404807a40722084b019a82a44100e07fb03fb81fe41d9e01ef00f2820ec156606a3034281e2c01da099904b080aec05020a8701318141411f203bf01cf80e8412ba067505c2807e403ee06a1042a83e94086e0ebd03528139421ea0c848131c1ab4034e0b088117c079c0fea080900f480e441096033505488201c100607fb03fb81fe41d9e01ef0735820ec156606e9035481a54073a103700768266411f20f57015d83f3c124a06f680c4c002c017a0009041d8212c07220ab3087b83f040fea071303fc81fdc101206ab032a818fc0dae062b0375835dc175206fd01ce8289c0f560709062f823e40a1a0701012e8069c1f1e01890139823ac17e6028f014881d1c0e96077d010d8071415821005034b81be40de60811018e84114032a0985089c8409c0dc203f701f980fd41eda0dfd011182bbc0d0101898005800241076084b01c882acc1f8206ab01ce823e40e020f8f005e81bf421ee06eb00d38097418be050d03d581b5c0c7e065503fa820241c3a022300218078c03be003f011781a5c157e031d037c8228c0312109b060983a6c042602c700e880acc18fe009f005081fac151a07a304888406c0615018983fa835dc1f8206ab00058212c1c3a10f70375802f40dfa07ab01c8800241076039d047c8317c0a1a0701012e8069c15660f8f04048088c0086003f011781a5c063a08a3018781a040e5a0041039181df4200a06f300c4821540dc2011900ca8252403a20a4707f68027a0313000b041d83f040d5600bd037e81df4200a06f303bc81dcc0e8207f506bb8212c1c3a10f7037581eac0722000901ce823e418be050d038080974034e0ab307c78202404460043001f808bc0d2e031d045180c3c0d02072d018882afc0df203b90408801040e4601df00f58078c1752070903fc818ac0fee063f051381b5c0caa07fb06628095c1ffa098905e281d9c141a0d0503828279c13d20cef04f5827bc13e60a19013080fac154a10eb017c8027c050601890522832a418050261837c81c0404ba0a1f03758235c04260ba705d28091c02b60983014a801fc14d5025783fa82024072a0e3f017380d3c07fd022f83fa83d8c116a104301f582a3415490223838081fd40ff207f703fd82404188e0ecf034082a440d2e07850821402f60722084b041d8002421ee0fc103fc81fdc1012085702188142c19560f330466823bc0d4606ab033a81eac05b6079100548440c0d5a0da904d68362a015301e700544002e001210f7038981b140d9a0c37035781eb4001606cb05f0802f4030e066105ed8018c03ce072300d281a240282075506fc845ec0d9101418004843dc0d8a06cd000581b2c17c2018703308079c0e260c370391806940d120811003182f6c017a07ad07e081a7410120141036482b041ee6117880a0c19840e4606cd00f382f6c0d960be103d68067c12ae0265008680a4405260fc900e2808a4002a0140809dc04ec0d8501ed80ca81b1a034b07ad06a38063e0466098a80c3c02f40012000b036582f8421ee06c5036681eb41f82069d03fa8063c030e01e700d281d54103e01ec80d2c00240d9a018700f3843dc1f82069d0005802f4031e06cb05f081b140f5a08090111800240d9a018700f381e5421ee0fc1034e8002c017a018f036582f840ff2062303fb818dc144e06c503d681b0419d60713061b819340ff6080906fc8067c12ae026503a381df40ee60779013f80a4405260b610802807141a8e022904bc836cc040e06c708008064c11a60689036182044063a0ffd048a83c24179e0a07033c80f44078e0a0b05048005403ea09e10506827940e0a0ff904f381c24140a0e1b002c81f1c048e015b003f801b40f3a0a6880c3c43dc00120fc1034e8002c017a018f036582f840d8a06cd03d681fd4030e0755040f82084034a01ed8773807b2034b06cb05f081b340f5a06230360818dc0e260c37032681fd40ff207f703fd8202403d201e100ee807941d7a0901076780cd40666092f0364819e41aa60689040382a4406220313036382e740e5a07390107846441b8e10eb00e78091412760a5506fb824e400ea0beb04898091c01d208f504b94061e21ee000907e081a74001600bd00c78061c0d95) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3910559843dc0fea07f903fb81fec101200bd00c4809ac051207b3016d80b74073a08f90050808c413ee0657032081b640c5a0c4f051381c24012e0811055f80c74075a0fcf037d809cc1a2e019f014880a4c0ea2077d03b981de4038a0f7b06a3808ac0452100504a780844150e06f501aa83974032a100f05b7821541ffa0f6d0662826240d06) (ReplayFast.packedGroup 1 0x1430ecf019a8354c0d0e08030403822e4218e103707ab81ae2012f00090005820ec1096))))
def a15 : List (Nat × Nat) := [(5,0x3f41f00f0064830016c09904381e40b0038), (9,0x11802c015407002000c8058010005), (75,0x7e83e01e00c905b02a413208703c8160070037), (80,0x7f03a01c00c905c02d816a0b005602a414a0a2050026412408a044021c10807f03c81c40dc06903080f806c028), (84,0x3601a00c905c02c015208804381e40e2069), (94,0xfd07c03c01c20c906082a413208703c8160070037), (157,0x7e83d41980c005a81840ba040), (160,0x7e83e01e00c9060028013208703c8160070037), (195,0x7e83e01e00c906002a413208703c8160070037), (199,0xb882a00d003801b80bc052008), (210,0x3c015008003881a009e03801b80bc052008), (246,0x1a80c0030817409a040), (273,0xfe07803a01700b505802a411008704001d80e005e02780f806e028), (279,0x7e838019c0c906082d815209904381e40e2069030010006e034), (280,0x1fc0f806082fc16c07f03c81c40d006102c013c070037), (299,0x3a01c80d406803301920b805a82b0140099046821c090018), (304,0xe2e0fe078035819c08003c81c00cc05e02c01540a004601f00ec06e00e), (305,0x5f81fc0b404001e40e206102780dc06802f), (321,0x3c81ac0d406982480ae055), (322,0x1fc0e006b03381820bf05b02b80f20710308138060026), (326,0x7f02b810007f03b018409e03e01b80c005e026), (340,0xfe06b02b8100076030815809e03e01b80c005e026), (363,0x3f81f00c105f82d816807903881a00c205802780e006e034)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x757088140ca6036e038d0004843dc0dda06e9033380b3c04ba0b97042b810c419560293057b819ec1f9606da80dbc20ec001210f707e081fe40fee07fb030f818cc0d4606a9032e81eb410ae0431028581e5415ee0463023081a84086a043d001081ab41f32044d05a58210c108e11eb0342819d4144a020f0011807e4168a0b13002440086059e002080b6c0064012e000b041d8002421ee0fc103fc81fdc1012100700f48079c03ca030900f780e740cce07ad001d805b40a0a08f9063e837ac07ba082304238196c077e1067062981964041e019f0132819a4036e0297033283ff4170a09030818810dc1b7a027700cb80a4c057b0e2104be40a5e03f201950130c325c045901b787b28419c03ca083b03fa81fe4101204310717844e40efa114c80b6c3f0421ee000900058025c003210070184800ec03ce066703d6807bc0fea0de300f28077403c201e9041d820240ce2025d00d38029402da0ab304118210c20ce0f6506298196c0cd20f6301f5840e420a9016d887b800240016009707e08401c003201e70184807bc0cce07ad033880974007601a7005280824073a07f506f18077403c2083b040483e3c17da02af084d82b04051202c1016380b240596074703a581d040ea2077303bc819ac0cd20e1700e2808b404ee0e5d060683d9c02d6016d04a782a1c15160247051f81374196e0d4d000e8019c10a20297002f80de401020a628052c19c40cce039d041d8215c0a1608cd081a80f74108603eb07c78027e137e065a801dc079c0cce039d00f2807a4107607f503fc81fdc1012066d042b810c40a160acd083383d9408c603fb023080f741e3e08350839810d412060458800cc025c0016083b0004843dc1f8207f503fc81fdc0ff60809033781aac0caa063f036b818ac0dd60d7705d481c8c071a039d051381c240076026103d5800640a0a08f9063e837ac07ba0847034b80efc078203af034081ce41316002303968029400fa0941060582fac0efa0773068282b040ece06f904178099405ce0c93004f4006621ee06eb03fb81fe40012000b004b83f040d5607f506bb800ec04c207ab01c6819bc0e46083b040481c0405a2025d00d3806dc04e60697014882044108608ef0559823ac113603bd03a381d4405120bf307e48085c04260019000a81c740d020f6d015e40986073a038d033781c8c107606fd042b810c40a160cab046683f1c15ee046101ee81a04108606e106ec810d4087a0015034b81e9c23a6090303808014604360b5e801dc2ea40e1207f9031f81fdc0c560a27000583f040d56039d01c681fd41aee0097033781c8c21ee06eb036b819541076000903fd820241c3a0d3d00c481eac00760505047c831f41bd603dd04118211c0d2e00ed06e181a040e720023037c800540e5a005101328029400fa09410605831fc013e0beb03b982a341a0a030b03b383dd2007710f70375800240016009707e081aac031207ab069e83874073a038d03fa835dc0cde083b040481c0405a2025d00d3806dc0d2e08110421823bc1566003b021680f9c19a20ac106e183df4131a06f3044d8000410aa0e27081e83cfa007710f7037581c040fea000b004b819bc1f8206ab00048062404ba038d03d580b44034e01b7034b82044108608ef041d82acc1f1e032701098077c03c60d77036b81954101206f9013081d240ea2078d001d8304c1d36068101638074415160f6d0159831fc013e029d03f580a24151a0997081380af2064f070100d380b440f560d770391820ec101202af084d82fb4058e02cb03a3807141806028903798065402d6016d037084084147d0289841d82024153d0261837c8002c0e020009041d83f040d56038d087b8025c0cde06eb00c481eac05a2025d00d3806dc0d2e0843055983e3c11de01df00f1834f41c3a07f506bb81c8c051206f3019381df404c10327887b81bac0e0202130004820ec1f8206ab01c68210c156608ef04088069c05a207ab01ce81fd41aee0723031581b5c0c7e0655038981fe40fee07fb04048304c1d3602c700e682a2c0496024701598269c064e085507fe83db4198a0989034081cd40ece0437026a8137405320a8703ce82bc2064f01d503d581b840e5e011900ca80ba6228a0a548130c002c1f8206ab087b81bac0fea0d77004b819bc0e460e1d069e8002403120701016880974034e038d03d5806dc0d2e0843047780a240de60213037c820ec15660f8f04088077c03c607f903fb81fec1012074703b981de404c202f9040280ba410aa0ffd07b680ff4207203ff017d80f84208102e9837981be40f5606e1015e806541b7a094900b483a6204c3000907e081aac21ee06eb00c481de40ee6074103a381fd41aee066f0391838741a7a0701016880974034e038d034b8210c11de028903798084c043a06f9041d82acc077203ad040881eac03be01e305d481c240ff2063f03fb818ac144e06d7032a81c4c0ff60809081380c2c05ce098905e281d9c141a0d0503828279c13d20cef04f5827bc13e602bd07b681a04002a02dd05b380b8c06aa03eb002c80984068202e184368286205bb07ab03918371400a20c0300e5840a4038902bd8379835dc0e4606d7032a81b840232019507b58429c1292024700ea8291c150a0137000a844ba051306f903d580e340fea0d77041d82024085e1037046a822dc05f206e103be8226c0e5e09a10135c051414a901b7841d81fd40e2600eb07b18008c0f0e08b501f58410c151a084304c280d4415650189869e838740ff606d7032a82ea40e120cf303fc818fc0fee062b051380e340fea0d77033781c8c10760809037e83dc410ae04310285832ac206a0e2f03798370c17aa0af705d58118c0d0203eb081381be41bb2000700db80054149e0da6804bc002c10760009087b83f041012084b01c882acc012e06b5034d81af4073a08ef062f823e40d76050d035f808241f1e00a1063281ae41dbe0ac103c581df403f500a1835f81aec0722084b041d81fd40ff207f703fd8202403d201e70735824040141) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf6d06bd82c940cf501b7841d8002421ee07f503fd806dc071a039d01948141411f20c7d01ee8208c077e03c101d780cc40cda06e906c481a540e4600230603801f600fa09988198c1fe40fee0d9e8194c06dc071a083b0004843dc0652033103ca800840dfe085702188142c159a0cab057b8118c08c2043508e740cc60f5a066d0338823bc059e) (ReplayFast.packedGroup 0 0x3298106845e4075a03b9037383ce40342105d03a581df416ce0fc9014483d241ffa))))
def a16 : List (Nat × Nat) := [(12,0x7e83e01e00c905b026410e0790380160070037), (16,0x1f00f003f81e40e205802780e006e029), (29,0x3f419c0c906082e016a0a804c821c0f20710348180080034), (40,0x15c0a803f813c07003701780a4048021), (62,0x4a415c07102780f805e026), (75,0x3f41f00f006482d815209904381e40b0038), (79,0xfe06702b815008003f81d80bc050027811807c028), (80,0x3f81c00c906082d816a0a904c821c0f207103701a407c036), (82,0xfe07e83c01c20ce06483041700b605a82a013208704001e40ec06902f0140080028), (182,0x7e83e01e00c905b026410e0790348160070037), (196,0x7e83c01920c105a82a013208703c81c00d206002c013c080037), (219,0x3f41f00f0064830415009904381e40e20680300160070037), (304,0x78038010007103701b00c205e02e01600a0030), (309,0x161037814009e0470180080018008), (324,0x1aa0c906082d4132018), (331,0xf007002000e206e03081780b0055028013406002d), (350,0x17008003f41f40f006e02d410007c03881b80a0030), (366,0x7c038015008404001e40ec06102f01600ae05502780e00600290130090018005), (368,0x38b1bb41d6064), (372,0x1610a603300de05c028013c09a0440180080018008), (403,0x3f81f00f007003241820b504c823810807903b01c00dc06102c013c07c029), (404,0x19302c012807f03f41f00f007003381920c105f82e016a0af05402881400990490238114088043821010007f03c81d80e206f03401840b005002700e006e030014808802400a), (408,0x4001fa0e106803241740a004f026410e060)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63f03fb818ac144e06f3037c81c040dae065503fd81de4014a02c70148807340566027907ff8093c174e0a190732801640f3a006c8052c1bf40ef20773034080eb410220ba9038481fe40c7e07f703158289c0de606f9036b819540ff60e5d00e283414129e0195002c81b8406820ffd04388222c17ae0989004bc0a0c128d007f837e81eac0df2070100d98028c0d2e0739010d82bcc213602bb082381d4401160074803dc1a8c0d56065d035681a9c0f5a084b01678082403660ab307c780abc11b202c103a181e4418460675067a832ac20a1004f8404802bc015a083b05608028c015607f503fc81fdc0ff6026d01378013c0512007b00f48078403ba01e5004b8199c1b1e064303178198c0c3606710335800ec0cd207ad051380824034e00a500598204410860ab3048c8426c113a074103a881dcc0ef202c1016380b241ece08ed070b805241cba066501f5821541ffa03ff066282624140e040b0660804cc150607c700ad80a5400fe0a668059c02ac0cce067100d3808240f5a066b03218028c0cb6078b039c803ac16120ecb082b8426c057602c1016280b1c05920665004581dcc0ef20e1706068397416920ffd00c18281c150e015b066182da41a9900978404802ac014600af041d802b41582026f0027801ec03ca01e9014481fd40e2607f903fb81fec10960e6b048083b3c11de0ab3059c80c4c1aa6022f040381ffc15220be703d980a1405da037301b58025c0d32061d032381a2c0c62069305f181a4404120f8f00d38426c113a029703a381d2c0e8202c1016280b1c0592068d070b805241cba01c5042a8331407fe0de70847828fc17ed009783d981ce4041e00ed04b082664039e11bb03a381d2c055201cf00a880aec0f6601e900cf82274038a0d79037a837d4149606e3042a840e200f7066f0375825bc0e0206f9070e82acc03660f8f01114013e0fea07f903fb81fec0d4606ab032e81ab40d4e01e90425806cc1d9e0335055981a1415220f8f03c58410a003300af0051802b401560009087b83f04101206c5036681a740cc206cf07e881eb404120019003d8013c0d96105100d381b24209e0abf03444013e107a004e803dc1b3c0cc206cd0078803ac11a60689049482044063a0ad68027c1b3c0d8a0809056081b24036606cd010481eb41fa206610218823041fbe080303fe83f9411b208d30344803c412520ad6800cc1b340d8a06cf010481eb41fa200ab0330802bc014607f903fb81fec03d20ecf0344803ac00320755041e81b2c004f01a7084d400660d9e07fb03fb802bc0ff200ab033081b3403d20ecf0344803ac0d8a07390404824041aa6067900ee807840412063703118289c0f5a0fd1036081934014600ad03fa81c4c15821005036481b1c036602af07b18410c057602c1016280b1c059203eb05488022c16360e1700a482d241672033700c182a1c03f20823040b820740622015b0361802cc05c60bf5070c83ff4086202f3075981c240d9601c303b98403a00170009087b83f040e26000b041d8025c0032065f035a81a6c0c6a06b103108192c0d7a079500f381eb4071a039d00278141418fa08f901ee81a1c10460817040e8211c077e03c101d781ce4041e067701b081aec05b60d4706a782d84052602450119808dc004a00270138801dc1efa07e9002a81ae4159e092300234013e00160fc1000c81a6c071a06bd087b81ad40f5a0097032f8079c0f2a083b000481afc059e0209045082d8404660fcf012f8096c085a03e7017b845e41dde04270834806e410c608170407823bc08b50019804b8002c10760009087b83f041012001900b6806dc0f6602db01a9814141bd6004f003d8099c071a039d063e823e407ba0823040b82074077e03c101d780d8402be01930349841dc15820f7d00d5800ac16850193841d814140012038d063e80e7411f2084700db81ecc05b603dd01e08057c0ce6063103458191c0c3a0823040e80efc075e036106f5843dc0e260d1700cf8255c04ca074b03a081df40ee60779014580a4405260b6107e480a241c2e01c5011482ba4040e0015056781a44129e01930543825dc0f8e024700ad801fc12fa04cf053440d860ff207f7021882a5408ca0447041780a060ec210328133c01ec1f8210f700048002c012e001900b6806dc06a6004f041d837ac05b607b301338205c108606850107806941a8e0b6103a58091421ea02650692841da04cf007b000c8002c012e016d00db81ecc0012083b01a9837ac05b60fc1087b8013c2206050503fa81fe40fee028101b081a1416da081101dd80e8406d20d5d04ae82e1408a20d27027d8084404ce0b6081b4c0b6c0f6610d7087a81d2c16c2096505b38380206c302db03d98083c034a0d4705b081d2c1d9210f48140c3f0421ee000900058025c0032016d00db80d4c009e083b06f58141405b607b303fc81fdc10ae043106d4811941c9a044902238257421ea0c49089e401ee1f8210f700048002c012e001900b6806dc06a6004f041d837ac0a0a02db03d981fd40346065d063e80e740cb608f901ee8083c01da0d4f040b82d8415220f7d06b34013e10760deb028280b6c0f6607f903fb820240d46066701c680e7418fa03dd047c81a3c0782081704238008c0cf60361002781b9c20ee0ac1022a82d0a009f0023016d81ecc12ae104d013e80a040526073f0027801ec00be022881b0c0e341076039d047c8208c0a0a03dd01d780efc10120431054a811941f02044707ba80c1206a7001900058025c02da01b7016d81ecc10760009087b83f040fea0809019480d44071a035306bc819c40e46079500d281a6410220843047782acc0bd6077d056080a240df60fcf037a8067c12ae0b6107e480a44002a01c50341806541eda0b6e81a9c0b6c0f660231088181d5c15650351832e800840d59032980db80b6c0f66083b0004843dc1f8207f503fc81fdc0ff608090351818e40c9e06d10312827f40dda0667088080e3413da025d05cb81e5410220843067882d8404fa0291047780ca41565) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x29100ed809e4030600a580b3805a4148d0031833780c74102206fd03d581c041f1e06f900d981bcc12de06d7031f819540e2607fb010d8085c0426021d01aa8029417a60c83016380a4403a201db0159809e41ffe024f053f8269c0062009d075481e8c20fe02990076c222c19c100b3840482a9407ea11388052c1fd41aee0681039681bf40ff2) (ReplayFast.packedGroup 0 0x18c0c7415420339034080c4c0e5a00b3017c8411c113a003103a681d4417a6))))
def a17 : List (Nat × Nat) := [(5,0x1fa0f8078032416c09904381e40b0038), (12,0x7f03f41f00f0064830013208703c8160072037), (19,0x7f038010007f03b01b80c2058028013c07c020), (24,0x7f03f41f00f007483981c80e006f03581a80c906082fc1700b605a82c015e0a9050026411008704202000fe07903b01c00d006102f01600ae055028013c07c03701a00a0030005), (39,0x7f03f41e00ce064830416c09904381e40d205802000e406e034), (61,0x1fc0fd07c03c01ac0ce06082e016c0b405001e40ec06802c0100068028), (63,0x7f03e01e00e006b02b810007903801a00b005502780f8072037), (75,0x3e81e40de06e036c1ac0d406502480ae055), (82,0x16104201d40aa0530120030010005), (89,0x1d20c905a82bc1520a004c825810e018), (118,0x1f60f207303901560a2), (320,0x3701780b5050027413208c), (404,0x7f03f41f00f0064830415009904381e40e206802c0138070037), (424,0x7f03e01e00b405401e40e205802780e006e034), (432,0x2000ff07e83841a00c905e02e816a0a004f0264118087)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16900b1820bc086e0c75026e80ea411e500a58360827d413e209ed06768277c0c9a077303bc8284418e609e103af83fe413c9009d80cf80a3c0522018304918071402c2016505214021e033e07ad06a383adc052602430042c3f8404f10083836481b2c033e06cd03d68028c0d120d47075b80a4c0486027900b1841c40306008706a7402060012066107e081a74200a06c7040482b040d9206cd087b81b1410ae04310014823040a06030501498090c05f20803078f80b9c15ca018105ec8047c01fa0e2d08a44017e0d9a06c503d6802ac0cc206230360818dc0e260c370326802bc014600ad03fa81fe40fee07fb0404809b404de01e900f08077403ca09010767819e41aa60689039c8083c009e06cb002f81d54103e0821059c83af4125e0807054881b240d8e1039003382e742322102d048f80764039e019900b8801d417d6015b003dc03a412e5005f8056802bc0d9a00ab03308013c0d9606c503fd81fdc0ff201e9076781a24041e0713061b820241202067903968354c03ca01dd00f0809bc04da07ad031181b040c6e064d005182b04200a06c90363806fc033e085500528017c010a008700418038c01d2006700408342412be1191075f81c6403ee102d048f8066400f5008180cf8083c03ca01dd00f0807a40f5a080903bc82d8c07d610390816801ec12e601f700ad808b404860182803dc29f41fee09728033c083c0e7207ad07f94017e014a05730055802b4015e06cd0389830dc0cc2004f0365840140d8e06c503d6809bc0ff607f703fc807a41d9e080904808354c0d12020f033c806fc158206c900cf801ec102e0ffd039c81cb403ca01dd00f0809b40c4606c1031b8193401460539002f80cdc02ce031300338342412be01c308c883afc0e3201f300ec8073c1972102d048f805c400ee019900ad835b200cf0713061b81b340d8a07ad036381a24041e06cb00df8215410120ac103648067c0e72072d00f28077403c201e903fc818dc0fee0623051381b0419d6064d03fa81fec0e960b6301f580b8c207202f3081682f14141a070504f3827a419da09ed04f882804105a0a050029806ac00ed005f829a81eb40ff607f703fc807a41d9e080904808354c041e004f00cf80a5c0a8e0557042a840140a9a0ac102a78156c0abe073903968149c0a4a01e502a1815740aea056700ee807840a62056b028a814740a5e056502a481fd418de055104018201c1522032101978144c204e054104c0840e40a36007504b082e8c0a320511085380f840a7a102d00bc8029c039e0ff500f9815c41196016f049182e7402b6015d00bf815bc129e0199052581dcc12e6054b004e8155400ce005f0040814cc0a420e628052c02ac015a00af036681c4c186e0661002781b2c200a06c7036281eb404de07fb03fb81fe403d20ecf0404824041aa606890107819e4037e0ac103648067c00f6081707fe821540e72072d00f28077403c2026d031181b040c6e064d0051803ac014a033701898059c03a20d0904af83ca423220ebf038c807cc03ee02c700ec8073c1976102d048f80ae402e20b1b00cc8133c211901d18389830dc0d9a06c503d681b1c0d12020f0365806fc10aa0809056081b24033e072d00f28077403c201e903fc818dc0fee0623051381b0419d6064d03fa81fec0e960b6301f580b8c207202f3081682f14141a070504f3827a419da09ed04f882804105a0a0505b4806ae039e0ff50525805940389016783fa81c4c10120a8d004580b8c07d60ba28052c03ac033e080905608083c0e7201e500ee8078403d207ad03fa8200c100e0a910813840e4133e096105d1840b40576017900538073c1fea01f3015c805bc1826015b00bf806640ee6009d004bc1e8c12e5007b842a84014009e026f040482ce41006005981858409c03a5004f84048215c086208c1040283f520063000b00578028c015a00ab0004843dc1f820809000c820ec1582004f003d800c400b207ad004b819c40cd602cf0104806cc014a01670828804a401d60ab300c9c210c0cb50167833880e740a1608ef01ee81d5c123208d88052c02ac0ce202cf0057819b410ae04310477832ac15ee084307ee4025e0062005903d68002c003200ad07e0843dc001200ab0051802bc1076080905608013c00f6028901ce81fd40ff6084b047782acc18be050d00528059c063a03bd05508025c0df6067d01048069c0f2208d8804bc002c015a0019041d83f0421ee000900558028c015e080905608013c00f607fb03fb81fe4006200590425823bc1566039d062f814340fea028900528059c1d9e00b3017c811b4063a0aa101dc82044125207ad00cf804a41ef606f503418414c0f220d47011482ba41f96022b054382dbc04220ffd062d82624086e0fcd04388222c17ae009680b3c1eb401460167037d81a4c034e016d83c583f9202cf07ad041d8067c0252069906338351c1a9e008b0829404a604120f8f0828402960f5a0cf5037b81bc41b1206ff03928047c022e020900d983e3c13560128802cc00c400160019005683f0421ee000900558028c015e083b040482b04009e007b014480e740ff207f703fd81bb40cce06e7037280b3c109608ef055981ba41f1e07b300d08413c20a2068f04748083403fe0205018e83b3c01660355055080ce405f2067b01898411c0f2202b3002c8321c19060f29036d80a44048a0ffd061e809e413120a8b021b801b609aa04dc802cc43dc0dce06ed0374806840dca06d103fa81c4c0e8e074b002c80a4403b6027907ff8060c049e00a506a8401660e8e10f7033d80ee4075a06e7037681ba4034206d104fe827b419e207f9031c81fdc0c4a0a2703728193c073a07fb0606807141e92094f07fe82624178a0a0d03828279c140a005903ce80d0400da0477045d809fc096602788018c002c003200ad07e0843dc001200ab0051802bc1076080905608013c00f6028901ce81fd40cde06eb06bb825bc0e0206f90379823bc15660929062f80b54036606fd07bd83e3c0f5602230236800c400fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x46d017c80bcc11960313033c81e440e5a0087004e809e415ca0fff05458093c02b60db3011583c2407a600a680adc09140486014587f080712014f06c903658067c0c6e0623051381b340f5a06c1032680804040e0e01070d80f1c0e1209f504f8827b419da09e904f381c14141a00a505ce8321c134201db012281b0c028a018307fe8356414c2) (ReplayFast.packedGroup 0 0x40c1fdc0ff6008103658067c01060811042080c741d9e00b3049480ce417b2))))
def a18 : List (Nat × Nat) := [(24,0x3f81fa0f8078032416c09904381e40b0037), (39,0x1c20c905c02a413208703c81c40d2018), (44,0x3fc1fa0e006a034019a0c905c02d41600a9050026412c08804382000f207103481840bc05802a80a0030005), (47,0x3f01b407f83f41e00ce064830016c0b504c821c0f206902c0100072037), (51,0x1e00ae04001c40d604f01800bc05a026), (54,0x7e83d01d80dc06d82f00f807b), (61,0xe406a03301900b404201f80e806e02f011007002400a), (64,0x7f83f41f00f006b03241800b805a82a4140099049022010e08404001e40ec07103401600ae055028013c08003901b80a0030005), (66,0x2f015607c035810007903b01a00bc05d02c015c0aa016), (67,0x7c03c01c00d604001e40ec07103401840b005702a813c05e016), (75,0x7b03901a80cc06402d010806602200f007002400a), (78,0x179070035810808003c81d80c205802b81540a004f0120058018005), (82,0x6ee2be83001740a204f0184080021), (83,0x1fe0fd07d03d01e00e006b030016a0b0057829814409e04c824811c08a04001f00ec07503901bc0d006402c015409e04001f00b402c00c), (148,0x1fc0f0070030417e0b603f81e40e206803081600ae04f), (162,0x2c0156070035810007603a81840bc05802b81540a0016), (173,0x171070035810007603a81840bc05802b81540a0016), (179,0xce06482b814c099047021c0dc05e028013c07c03901b80c005e017), (182,0x3f81e008003f81d80e206802f014006e02f), (201,0xc105882a005c028)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c503d680bd4101206cf07e880824003a0021059482a940d9203e90632800ee079a01768010c1b341fa206cf038981a241666025f012d80e0c070206c901ad803d42225001d836281b3c04120fd1018f81eb405ea080900f3807a41cb60edb077581ce407d603e701f481b24222201b3007a8235a0033000b017a800241f8207f50404800641076038b000e8023401560089005682b041a8608c10185800841b1e066f032e819ac0cd2066d000180e741bd20c8b03388415c0cb5002184048002c0032038b017a80074015a08c106a183dfc10760ac10044802ac011a0009087b8212c01b20ab3023880fe4076a03b10010803fc00be07ad06a7833d4005b069903498082420a10021837581bcc0dfa07010168801fa003b000b000c80e2c10760009087b83f04003a002d001080ed40a0a0deb058a831f40d46065d080381a140f5a01b701078008c05b60b61004a8353a00430fc1087b8002400160019000e800b40716083b03fa8018c0f5a035101ce8322c007601b7016d8022c00420d79034c81c8c0349008b833883a8c0cb5008184048164c1181003b8005800640716083b000483f04003a10f700168018c06a2039d064580bd4206e07ad03898202403ce01ef001d819c40cd2065b00d38097401d6078b058383d8c208602c5016380b2c07d6032b004c809dc05c60819083383d94206a01448031c3f0421ee0009000580064003a002d04048050c0651002d81c5820ec0d5606eb01ce8322c005a00318282832d2005b066f034b8008c0f0e073903fa835dc0e460701012e8086c01d60afb003a80624057602d10012c069c15e5001d8005800640716083b0004843dc1f820809042580c7c017a0ab301da80edc0762001d000f8009400be002d0018800840d31005f816780b6c0dfd003183d6800b40d0a069905ba8354c2205002d83d681e2c041e0d4f004d82d82004b06ed034781ba4059e025d03d982cca003f01e700f480362003b06eb038081a5c0dfa025d00d381ce4043607ab016882fb4055e109b05f980aec0ea20471003a8008c1c2900198005800241f820809036681a740712001d040f80064003e00ab00568028c0cc2031f088c82ce40105001f800480074107a06cb05f081d540d9a10f7036281eb40e260c37000582024030e066100f381c8c1a2e01a5078d81b22003310f7000481b14003201870031400760016000907e081a74071206cd087b81b140f5a02f50404805040156008f00568028c0032066105608230401020471036481b2c04de0e5b076d8083c02c1000b8004843dc1f82071304048002c003a06af035a81a6c0c6a06b103108192c0d7a083b01c981eb4073a001f0282823e418fa03dd041181d5c103a0847042581a1c077e03c101d780d840cee065f039c8083c0d7601e7005b80b6c04560d4f014482b0405260245011b808d4004a0ddb035b83ffc1cba0b9d059e801dc1d6e077303bc8014c00aa0197053b803241e8a0af0800fc0024003a06af07e081a6c073a000b01c9820ec0d7a10f7035a81c4c101206bf016780824003e002d032f81e54016e0b59056080b240d720fcf00d980abc1f1e0ab301ee8210c108e050b03438416c0d75002d835e81abc072606bf01048007c059e083b04048212c11de0ab3035d804a40d720edf056081e2c001e01fa800fc1afc0d5e083b03fc81fdc0ff601e700f48197c1d9e084b0343823bc156600f500504007600160009087b83f04101200ab00568028c015e0031002f820ec0a0a0ac1063e802cc01c6001d01ce80a2411f203dd041182074109603bf01e080ebc06c206670335819a40cb6066d03d680b6c1a9e008b0043400761f8210f700048038c015600af041d802cc0a0a0c7d0404802b4158200a303fa81c4c0ff207fb030f818cc0c92069f0351819740d4e068503d68212c0f160739010782acc11f210c501e080e7c05b6019f06a7819d41a8e002d05488022c0526023f011b8090c066a0339013c8052400ee0183023680c640fce07ed000e8007c114900e38055802bc107600b30282831f4101200ad05608028c0fea07f903fb81fec04de01e9007180e74051208f901ee8208c0eae0817040e8211c109603bf01e080ebc20ce065903338363c0c86062f030d800ec0cd2065b01b081eb4144e019f039c8083c052e066507fe8240c170a0437007e8059c02c2103900a8801dc00a610db03838278c142a0bc508c88257c12fe00e880a8c1eb402a2023700a4808b4150e0bf480b0c067c07d60b63075f403f60f5a01e903fa820241006080705488409c207209610853803a6150e097c8071c20ec016601e901378141418fa0809056081fd40e2607f903fb8187c0c660649034f81a8c0cba06a7034281eb410960d29002781e2c0e72020f0559823e4167210c5035280efc07820be701cf80e8412ba0a9100cf80bbc0cea0767003a8000c00ce029700a8829bc1b2a01490202804ca016706ab04b78029e073a08f8802fc00c4001600af0051802b401560009087b83f040a5607f503fc81fdc0ff6056d040481b140d9a064d031b81b040c460ceb034e819840f5a0a27002f802040eaa0815041b820e4107a06cb05f08020c085a03e7017b82afc1efa08c9034482a440d8e0d4706a780a4c048a00e30074809e4173a01c10692824d40332016306208281c096a0a0907568339201070009041e81b2c17c207f903fb820e4106e0b8504108207c1036081503aa81b3421ee06c503d6819841f82069d0389830dc0fea07fb040481b24173a02910122809e41a8e0a8b034480c741d9e0bd9033c81e440e5a0fcb0574836cc0452022b036183c24150e01f5080180f4c078e0fff05e88029c169e0a8d01f782a92010300090366843dc0d8a07ad0055819841f82069d00578028c015a07f5040482b04200a06c903638020405b602df03658215c086208c107de83c7c05f20805007e83c2c133a0db68040c002401560661005683f040d3a1005036382024015e0ac1036481b3421ee06c503d681c4c186e00a303fa81fe40101) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6c703648000c1d6e016b05264022610120857041e823040a0605850198401560d3a06c1061b819340d9a080905ba832540cf200cd03968014c00aa0b1d00fa8093c0f9e07d1012483514200603a9006481b0c0ed60b00803fc0bd4063e0389046381fd4101201e700f7807a416ea0e5b04d88463c066e0d53077280dac17350063818f80e240d9a) (ReplayFast.packedGroup 1 0x558389830dc05ea07f504048351c16c20293011e808dc097e0d4b013880e041332007703f480f3c0fae00550391800e4011206cb077481d540e8e077d081b82b040616))))
def a19 : List (Nat × Nat) := [(5,0xfd07c03c01920b604c821c0f2058), (12,0xfd07c03c019209904381e40b0037), (14,0x3f81f00ce06483001700b7054826410e07903881a4080036), (15,0xc105b82a413208804381e40e2069), (16,0x7f03e01e00c906002e016e0b5057029812c08804381e40d00580280100070036), (18,0x17e07f02000fe076030813c06e02f), (22,0xfe07803801ac0ae03c81c40d006102c013c07c02e), (24,0x1fe0fd06082dc16a040), (29,0x7f03e01cc0d605c02dc15e0a604b01e407e036), (42,0x1fe0fd07c03c01920c005d02e016e0b505702a414c09904382000f207103701a00b0050027810007003601a00c005e00e), (47,0xfe07002040f2071), (49,0x7f03e01e00ce064830016e0b5054826410e07902c0100070036), (63,0x3fc1920c005b82d415209904381e40e206902c0140080036), (64,0x7083241700b704c82580c2037), (65,0x7f83f41f00f006b03241800b8050826410e07903b01a00b0028), (83,0x7f83f41820b805a82c0140040), (89,0x1fe0fd07803041700a00380100068028), (176,0x3801ac0ce064831c10e08003b01b80c205802b814009e016)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a3035681a140f5a02cf010481e2c1a9e003d006c80ce408da00390354807ec20a2000f055181a9a007308090799832ac1e6a08c0801ac00a41f8210f700048002c003a0021041d80e2c10960ab301d880edc076a031f000c80bd40e260809035581bac0e02069701ce840dc11de021b055481bcc0dfa050d0019810b4154e0ccd082582fb413820ad48019c1c040dd606fd00d381eac0d2e021b039c81b5c0caa06f9012d82274210a08d705f680aec058202cb082381d440ee60121003b8052419420279063d81f9c11fd002987e0843dc0012000b000e800841076038b042582acc076603b101d580edc076a02f50404800a40066103704778017c006a07ad001c810b407ce0aa70021801fc0efa0087034c80824155e01a7012f8426a010f077d03d68017c0f16020f06a3807ec16c20245026183e241135007f818f83df41032042d040482a9c07ce0cf5037f83b140b5e0cdc8021c017c0b520cf503be83d62007307ad002f81fe40fee07fb001c81bec0c4e0651031d81bdc19a60693010483d1c1ea60a2700d381e2c0e720d4707fe82f1405920237050680ac400ee070503d282ad2007307ad002f80e2c107602f503fa801fc0f2a010707a583d641af20699037a81d1c0e96102706a38353c1d6e0293001c8010a00ff07ad002f80c7c1096038b041d80bd40fea0b75019c8354c0626010707a583d641af20699037a81d1c0e96102706a383adc052600438526800fe02d60270801ac017c101206ed034781ba401fe020b03c581ecc1e96042d055383d7c04550033801483f0421ee00090005800740042083b01c58212c156603b301d880edc076a031f017a81fe40fee0809035181ab40d0a07ad01678082416660c65012f81a9c085a03e7066683df4155e0819028583a5a00530fc1087b800240016001d0010820ec0716084b055980ecc076203b701da80bd40d5606eb038081a5c073a08ef010d82aa40dfa050d00d38319417e606f9012f810b407ce0aae8010c20ec0716084b055980ec4076e03b50404811c4003e0e07035581bac0e0206970021800fc073a08ef039c8086c00ea0aa9037e8073c0a1a10c7060981be40efa0aa2800ec0064001602f50004843dc1f8207f50389820240d8a06cd0326830dc0d82069d03d680e240042001d033082f6c03ce00b7039182304119206cb036382f84005206cf00268067c006a0811059480f2c0646098501c080fac097e0c4308b380804040e0e01041f819e40e5a0015082f82b0c12f60033003f831ec0ee607370041c29540385007f80cf802741d6a0fff08244013601c206c8801ac1b140d960be1036681eb40cc201e703448351c046e02330122808fc05260241010781ce40d8e0713061b81c8c016e038903fc818dc0fee062305138193405ea07f503fd82cf4173a019f072e83ffc1d6e075503bc805241886030b08138048405ce0a0705058278413ca0ff90384800d404f204bf00be805c40236071f070d801340fce032b04e1801da006b023703918093c02d60e1b052681f9c006a00788014c2024071202f5005b823040d960be1046481b1c0e260c37039181b3403ce06c503d68188c0c6e07f503fc81fdc041201fb05ac8069c0eaa074703b981de405260245011b8090c038a0c4305608409c186603eb03648289404b60ac9062283f9c02d600350526400760042000b000483f040d3a03890366843dc0d8a07ad000c80bd41012001d08ae801fc0112002904088210416520aa506dc81b2407d60083005b823041bf606ca8041c002c1f8210f70004800640042001d017a80c7c0d3a03890366845740112002901e580e04097e0aa5040482ca4118e06c503d6801fc179609b1004180dac07ea030c8014c0bd4063e0389046381b340d8a07ad003f8188c0c6e0713040481a240f16073901078351c048a02370014802dc007a08c10464844641a9e0079036581b1c0d920d4b03cf82e740ee60779072e8018e20c600868014c0c7c07120713061b81b340d8a02f5040482dd40cf2072d00148230422321135036581b2405c6019f01f58459a003b031f034e80e240d9a06c503d680bd4101206cf07e88007404120063059482a940d9203eb01f48096c0366017701e6823640e8608ec8031c1b340d9e020907e881a74071207ad017a820240d12078b06a380a4c048a023701218018c016e003d046082324223206cb08dd81b1c0d92025b07f382b2200c706cd03d681a241a8e0237012281ce40f1606cf010480c7c0d3a03890311818dc0e260c37017a8202416ea0679039682c6c005200b9046082324223206cb08dd81b1c0d92077303bc8397414e9002983c581eb4001e0011069f400860016000907e081a74071206cd087b81b140f5a0713061b8006405ea080900148198417b601e703918008401160063040880f2c06460381025f82d841f920109070040236107e06788045c20240012000b017a8006421ee06c507e081a740712002905ed800840e260c37033081c8c0d9a01e703d680b6c05be00890365839a422ca0857021881b2406560d990892801240d8e011f0095836da00c700090366843dc0d8a0689010781ce41012000b017a800641f82069d01c4800a417b600210389830dc0cc2072300f381fe40c6e07f703118289c0f5a07fb05b0808ac097e0293011f808cc046e0a9704a9809c4008e004903f481f44002a071b000d80cac0fae0679069f832940706038104e180e940eaa03cf003b82c2c206e0b8503638092c00aa06cb03be802941582070903648386c033e039a802ac140c225100218389830dc0cc2072303668079c0f5a06cf07e88082411420b6101198096c009206c9019582ca4004100298005800241f82069d01c481b3421ee06c503d68006405ea07f5018f8018c22ba007f0044801541022084101e5836e4070204bf013982d840526075103ca800a41dcd0089816d80b7c0d960857041e8449c06610055800481b3421ee06c503448083c0e72078b0005800641f82069d03d68018c00fe038908ae80c7c00a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7d90621830bc18a9007f802f81a540f1601068021c017c063e038b03fa81fe40fee07fb0404818e40c9e06d10312827f40dda068f0374803fc13da020b03c581ecc085a0aa7066683df419e2022b0007802dc002202e7039d835ec16ea0a590512819ec0e5a0a22801cc00841076038b042582acc076203b701da80c7c05ea07f503fc81fec1012) (ReplayFast.packedGroup 1 0x7b067f0017c045c18c5002d802f80c7c07160713003f800b40f5a020f06a38353c047e024503c1800f42376000f005c802ec005e))))
def a20 : List (Nat × Nat) := [(14,0xfd07c03c01920c004c821c0f2058), (16,0x1fa0f006703241820b7054826410e0790348160080034), (20,0x1fa0f8078032415209904381e40b0038), (22,0x1fc0f0070035819c0c105b82b8152099044021c0f2071034016009e04001f00e406c034), (23,0x4201540a004901780b404802000a0038010005), (25,0x1fc0f807803801ac0ce05b82b813208003c81c00d005802a80f806c006), (26,0x1fa0f8078032415209904381e40e0058), (28,0x7e83c019c0c906082dc1680a904c821c0f207102c0100072034), (30,0x1c00ac04201800aa05002480bc04802000a0038010005), (31,0x2f00f804001e40d005d02c015408a038), (33,0xfe078038019c0c906082e816e0b505702a413c09904381e40e206802c013807c039), (38,0x3fc1920c005b82d413208702b010006c018), (42,0x3fc1fa0fa07082dc16a0b304f025410e07c), (49,0x1f00f0070035816e09904001e40ec07103401840b405802b815409e03a01b00bc03c01c00c0048014006), (65,0x38010006102f01600a00300100038018008), (67,0x3f81f00f0070035c1920b704c821c0f207103401840b005602780e005e019), (70,0xc005882bc08002c)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8590283820f408c2043504ac830741b2e0809023780e3c019e084d02c38484c121d0019841e810c40d9e025d03628216410120a890005847140f560fb500d38003c0cc201eb085d8370c07d60f6303448211405460a9c8007c47140ff207f703fd82024071e11db042683be4176a0ecf0494830b4001b088502484002e0a0e083d0218821640fea080906cb83ef412b2000b03308079c1f0a084500d84002e08620859040480e3c019e084d00544000e0012000b000e8000c00620009000580074001a0003000780e2c1076039d064580bd4206e0019087b82024006a0037001980b6c00c60053021682a9c0efa0075034c8196c0f2a01fa803ac1df405b607b303c58351c03f60245033882e74016e00868029c43dc00160019000e8003405ea083b01c58000c206e000901ce8322c001e0035001b800cc00c602db03d98014c0d32061d03188196c0d26069101048069c0f2a0e7d08288096c0456077303bc80edc05920245015b839740f42005b853c803da00a710f7000580064003a000d017a820ec07160003081b80024073a0c8b0007800d4006e0033003180b6c0f66071303fc81fdc0ff6080903c581ce4041e0d470122808dc2376077303bc801d413ee0657032081b640c5a06f5037d8313c144e0eb700cf839740e12019508b3834140dc603eb002980edc0f3e0ab3003c8205c163d005386a3808dc041e073903c581c4c1a9e007701958016c00a602e3034180226102e0813003fc1204068d0075800182024001602f5000e820ec071610f7000480034206e039d06458003c006a0037000c800cc00c602db03d98351c048a11bb03be80c2c05ce023f010781ce40f160fc1038981fe40fee07fb00d3830bc029201c501f581cac0f720075003f80edc15660b6b040b80b8c06561065083581bba00ff07b3016d8351c048a01a700e2846ec0ef20773011b80b24041e073903c581fe40fee105106a780abc05620077031d80cac04be025503d2825d4053e0381053e832440531007583358418420a10063816d81ecc101206ed033381a3c0dca0abd01498091400c6042d0553802dc15960f5a8031c1ecc05b606ed055e8091405260625031c81c4c01fe06e70794803cc01ce01a1012d82b2c15920e5d03bc822ac18f6015a8019c0bd41076038b081b800dc0fea071303fc81fdc0ff608090337818fc0c5606eb06bb81c040d2e06f303c381c8c144e07ab01688069c0e720033021682a9c2096089b03be8072c00870bf9052a400ce0e0206eb034b8086c05a20ba9038481eac0dae0655041d81be40066003901db803cc01ce0b6b068281a040e6207790684400de05ea07f5038981fec101206fd033681ba41b1206ff034a81bc400be0795039181eb411420cf50119808ec022e0cd9066481bdc07d6042d0553802dc16660049012f80cac19b5003580048002c003a000d00018003c0716083b01ce8322c21ee0fc103fa820241bc60011001a8050c03ce01ef03d98196c0ce2078b039c8069c006e042d055383d941136072103be8215414aa003d839781992006f080900088050c03ce067100d380e2c1076039d06458196c041e073903c581ecc03de02f503fc81fdc0cd6025b001e80edc11ba0bed001b80b0405920f670185820641026014901168199405ce0a8705fa824f2007b080900088050c03de07b3017a820ec0716103700f3819a4073a0c8b032d819c4041e066b001c8069c1ef6078b03fa8378c204e01dd00f081fe40e1607f703868289c13be0711038781fec15660b6b040b81964193e072d014b808840cca0f7f07fe800dc01e600e705088284c0e0a09e7067b8330c0e121059050380764048a08cf03bc8382c1ed208f3070d81c6423120ffa801cc069c0e720e5d01638075c16ba0cc6801bc096c034e020f039c81e2c0f66071304768431c07d60b1e801ac20240016001d0004800340006000f000881fe40fea0de3038581fdc0e1a0a27038881c3c1bda0d3d01c5820ec073a0c8b017a840dc21ee07fb033781bac17520701034b81bcc0f0e072303d581c2405a201a7039c8086c204e0037001a80edc01e600e7055982dac201e08230340825240e5a001500eb8291c028e03eb0875400de0fea0809021680f9c154e0dc304c68226c0efa0855008e829540e360f3e801ac1c040d2e021b00d380b440f56072303c381fd4101206f9084282274218e025b03a380b14058e0037019380714147e081906fe4004602f606fc8007c0bd41076038b081b80e740fea071303fc81fdc0ff60809042b810c40a1608ef046082e6c162a0b2d040b80b9c08c20465049e817040b5608fb0270812bc001e0af90892838fc05c603e906734003e0a160431042b80e740fea07fb0404837b4206a03fb01f48339c1c7d000380068002c003a038b041d80bd4001210f707e081fd40e260809030f818cc0c92069f035181aac0cba100703d681e54001e03b5028282acc18fa0db104118205c0d0a07390107800440d5202db00968035c1a8e116703b981de40efa023f0122808dc07d60d4306f480c2c029201c5017181a94000607b901958303a005b00750014c1e7c00f1001181cb81414107607f903fb810c4224e0e2906c54003e1f8206ab0006819740f2a10f7035181eb4200e0633030f8002c003a038b041d8006400120713040481ab4059e0209045080a4c047e024501198003c0d5201fb00d381dcc0ef2077d00e28350c154606a5035384144076e0ab3000880086108606848008c096c034e0209016781eb40e72014903dc8039c00c5000f832e80e2c107602f5038981fe40fee0809042b810c40a1608c105cd802dc15960727002481a9c065603e707be82ae41cda081705ad400360016001d01c5820ec003202f50004843dc1f8207f503fd820241096031f055980ed4076e03ab01d880ecc00420029001a800e4206e08ef002f8010c0f5a002d021682a9c1efa000f005b80044001a0819039d82dd406720d530189800f403f60d79034c81bd40d0610a50631400f619ea0d89034a800f40de1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10390804640f4e0507012e81fe40c460637051381b040c9a07fb074782de41aea04690235833841a060f91071f847540d9204590003820ac0ec6112b0500827c413da0ced058c82894006e02cd02718225c216a072103fa81fdc00360a41052482dfc170d0037812e82fcc1daa00e503ba831ca006b0661059181a220067021b0752400760862) (ReplayFast.packedGroup 1 0xde0d3a07f70389830dc0d86072f03fa8202400060859041e843dc0d8a06cf000c806e4235e0fe9001a82a7405ca03a5023e821140cc2))))
def a21 : List (Nat × Nat) := [(1,0x7e83e01e00c904c821c0f2058), (5,0x1fc0fd078838419c0c906002d413208703c81a40c0040), (6,0x3f81de0ed073033815c06e), (7,0x1fc0fd07883a01c20ce06482d415209904381fc0c204f), (8,0x1e00e006082dc13208804381e40d2060), (12,0x1fc0fd078838419c0c906002d413208703c81a4080037), (14,0x7f03f41e20e1067032416a0a904c821c0c0019), (16,0xc105a02c406802e), (20,0x12e05701b807e03b01800bc04c00e), (22,0x9702b80dc03b01800bc04c00e), (25,0x15c0a803f81a009e03701780a403200e), (26,0xc005702a00fe068027810006e019), (27,0x3f81fa0f8070837c1b40d406603241800a804e026410e07903801700b005502000e006e034), (28,0x3f81c00ce04001fc0f206e030816c0b005702a814009e02f), (30,0xcc05400a001a005), (33,0xb084a015006802800e00600290100038010005), (45,0x2f80b404001f80e806c02e00f007002400a), (63,0x7e83341780b005682a811802c), (68,0x3f419a0bc05682a811e02c)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f703fc83b3c0d121081036282d940e720803019980c4c126e0015036581eac003606c70875800ac1b860dc7009e81b2408f602250110801140eaa119100e1825fc039a00730023c0ea400d1004581c78202400b1002b836281eac10b201e5069a80494094606c300a3811fc003b019500ab804da00370713061b82024071e0901033c81cb40ff607f703fc83b3c0d121081036281ce40f56092f0464830fc024a001983be830c2002b084d01c7811bc10b2080902188005423b6121702d58243a002b038f042c81fd4019e1087040382014136a058707f44003e001206af07e081a740e260c37087b81b140006085903fc81fdc101206cf012e8003c0d9607ab07da8069c003a00190330802ac0e460273047580b2c04fa029103aa81d440efa0af30023807140d120015000d8253c10220845054e819e408fa03a506358202c069206c3019e80654033606c7021780bac0962113902118137405e60869041740066001206cf087b81b140d9601a707da81eac04ba0fc1034e8188c0d8206370389830dc000608590404811bc071e0ef9000c802ac0e46027305f9823ac05960287014580a4401d600e5007781d540e82077903be80adc038a0689054e84014028e0149056081eec0d8e03eb03f181b2414f60cd900ca80ffc0266040b03614006608de07f503fc81fdc0ff60ecf04da82a440031001d800481b3c21ee06c5000781b2c034e06af07e081a740006085903fa81fe40fee07fb040482a24003a06610795807ac1b8606c907bd801041022084505db8121409120007040280bcc21760f8b01ff80bfc05fa02fb054e800ac0cf2004507fe81034081603e1067082bb41e86095101af8226418110045871f834ac207d002b81d2831ac20d9000780048198400060859087b81b140d9e0f2b0544807ac1b8606c9002082114176e01e300ef8079c015606cb00d383ed40f56025d07e081a740c4606c1031b81c4c186e064d03fa82024000e06c7002981d5410360f29084d83a6c058e01d700ed8039401de0247015b800ac07d60161048d80534030a0091039e81d0c0f8207e300b1805a405ba0973047980ea4217d002b8363821140cc200ab036581c4c186e085903fa8261407fe10eb001580d2c2192004b033c80e94068d000780048000c151208590330807ac1b8606c9087b81b140d9e0f2b036583ed40f56025d040483e2c008a000700b04014e0d8e0661036480104102200ab036781b140d9601a707da81eac04ba0713061b821640fea0a9d039a8014c07d601610031831ac0cf2078d000a80b7401220075846b81d04213500638330802ac0d9e06c503658069c1f6a07ab012e81b040c9a06c3008c806541b7a094901238092c058e01d500eb80abc026e0bbd004882a1c150a004b00fe4014e0d8e0845040881984015606cb0389830dc10b207f504c280ffc21d6002b01a5843240096067901d2831ac1da203488025c1e34217900458001800240cc20859087b81b140d9e0f2b0544807ac1b8606c9002082114176e048902428078c03be00ab03658069c1f6a07ab012e83f040d3a06c1032681fec1012042f07c5823541d5e113901f581b0c07c60755041b820e419c20f29084d83a6c1e8607c701638075c03b600e5015b80534177a0185014e81ef415b50041836581b3c0d12002380758008c0f0e10c6800ec000c151200090367843dc0d8a000f03658069c1f6a07ab0357809741f82069d0389830dc10b207f503fc81fdc0ff6080901c78213420f60019055f80c741d9e06c901b1838d403d601df00228078c008203110187812140912067906708340c098a072d03e38007405f208050179842ec1b8e03ff017e811ec20060ffd079282a74013a0f4302068300c170604dd01b3812a402ba018300ed840ec149d001d83e381fec0fee000907e081a74071e07f90767802ac157e06c9087b81b140d9e0003077c81b2c034e0fb503d5809740d82064d040482a9407d601610003823240d8e001d03aa820dc10720f29084d83a6c1e8602c700eb8076c01ca024b015b80534030a07bd056e4007600120fc1034e80e3c10120abf0364843dc0d9e025d036583ed40d8a07ab000183be4154a01610003823240d8e01a701f583d8c0e260c37018e80d8c061e0679039680c440ff607f703fc83b3c1022084d042c81fd4153a0257018380c2c204e047b01f680dac003a02c70165828fc038a004980b58300a003b07c7015b80abc09a200f1025480d5c19fe085d0433820b4082e05cd01a0400660d9e06890075842042085000f800481abc0d9e025d07e081a7421ee06c5000180064003a0fb500d38003c0cc200ab013980b2c15e60689040882114009205bd08e283fa40936080307664012600060009000e83ed421ee06c503678069c0d5e025d07e081a740032000f0330802ac04e602cb057981a24108a0811013e81c4c186e0723028381fec009603e7017b83df41fd2002b0192817040b6e0049077181e3408be0679023e80e941f0d004b84048000c10b2083d0004800741f6a10f7036281b3c034e06af012e83f040d3a001900078198401560273016582bcc0d120a9d042282044051e027d013d8141c08620713061b81fd40ff606c90151811a408d604c5002580be4100a080301798268c03060b0507c88124c090a02b706708340c09a207f30031801d4060a005304ad80006000206c6803ac00240e260003042c820240862040107928141c1f82069d03fa80bac05da06c707d48428c08ad00638283810c410b2080901788014c0d8e0fa900ae810ec0952036502734014e0872041904be818340845004b839181fd40e260fe904ad8001c0e3a018100ba8012a001f046f00074007621ee0009000183f040d3a06af000c8141c107a04310367809740e260c370362821640fea07f7040483a441b2e0c1d07de8256408c206c300dc810d4087e072f008c846bc1fd20bb90000800740cc20035054e80b9408fa03a5001b83f44041205c705cb824ac05960a8b015b8171409c50037800483f04006d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa55044d4006e0e260c370404811bc071e0901033c81cb40a020859042681b140ff607f703fc83b3c0d120b65039c826d4100e0803000a81b2c0fea004b00cf8006c008a06c70113843ac0056013c8025c213408de0859036483af406290045840480e3c109a092903fd81fd410b2050104da8201c21e60483068181c4c186e046f0480819e40e5a) (ReplayFast.packedGroup 1 0x22c047c19be0c228015c1c4c186e080901c7824040cf2072d03fd81fdc0ff20ecf0344842040d96092f0464830fc0efa))))
def a22 : List (Nat × Nat) := [(0,0x1a80c0020006402a005), (3,0x1fc0fd07c03801920c0054026412c08703c81a40b0037), (7,0x1fc0fd07c03241800b604c821c0f2058), (10,0x1fa0f107083241800b5054826410e040), (12,0x6701b80c205e028013c08c03000c8038018008), (13,0x3fc1fa0f106703241800b5054826410e0790348160080028), (14,0x14f06601b00c2055028013408800c), (17,0x3f81c00ae03f81e40dc06102b80dc05e029), (21,0x3a01c00d506803241800b505802a413209604382000f205e028010005000e), (27,0xfe07e83e01c20df06d03501980c906002a013809904381e40e005c02c0154070037), (32,0x1fc0e006002b80f206e02b810006e029), (34,0x6701b80d005e02c015c0a004f024811001c008), (35,0x2580fd05e82d415806c01800b404800c), (36,0x2f00f804001e40ec05d02c015408a029), (58,0x1fc0e006702000fe07603701840bc058028013c08c03e)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x29c409c081a037108518388a009706c5036581eac10120c3f002281b24062a05ad056081d540105
def a23 : List (Nat × Nat) := [(37,0x3fc1fa0f1074038019c0c906002e016009904382000dc06802f016009204402000c001c00c), (41,0x8003fc1fa0f807603981a80cd06282e016a0a5050026412c095046822010e08003c81d80d006102c0154088005)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2319 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2319 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2319 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2319 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 18, outRef (256+i.val) < 2319 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 274) : outRef (i) < 2319 ∧ newAt (outRef (i)) = (i) := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 274 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 274 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 274 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 274 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 274 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 274 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 274 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 274 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 274 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 274 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 274 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 274 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 274 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 274 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 274 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 274 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 274 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 274 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 274 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 274 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 274 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 274 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 274 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 274 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 274 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 274 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 274 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 274 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 274 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 274 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 274 → wantedMask (newAt (1920+i.val)) = get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 274 → wantedMask (newAt (1984+i.val)) = get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 274 → wantedMask (newAt (2048+i.val)) = get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 274 → wantedMask (newAt (2112+i.val)) = get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 274 → wantedMask (newAt (2176+i.val)) = get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 274 → wantedMask (newAt (2240+i.val)) = get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 15, newAt (2304+i.val) < 274 → wantedMask (newAt (2304+i.val)) = get4 s24 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2319) : newAt (i) < 274 → wantedMask (newAt (i)) = get4 s24 (i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 8374
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-8374 < 274 := by omega
    have rr := routeEq (i-8374) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 8374+(i-8374) by omega]
    change Replay.Sat f (wantedMask (i-8374))
    rw [ne]
    exact good _
