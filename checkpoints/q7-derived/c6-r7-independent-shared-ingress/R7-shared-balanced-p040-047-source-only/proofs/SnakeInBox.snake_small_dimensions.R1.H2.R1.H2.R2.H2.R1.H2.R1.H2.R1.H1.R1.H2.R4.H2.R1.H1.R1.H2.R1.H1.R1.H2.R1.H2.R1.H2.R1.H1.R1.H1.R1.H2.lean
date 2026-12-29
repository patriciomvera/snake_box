import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x6aa495f21b416c05c022a0898224088421f0878959255c21d254895108709506aa1aa023bc054015486c0158058016811923d811604548e8239c11423908e3044c8e21c402c5152c5b8151815f05844d1058816307d01f216d81f10120049134004a012c55d03c054d03b00ea15280e9 else 0x1dfcdd33748b723b80b7b3ae8ebf1c3ca74370c7063940a6636bdac924e459516045c7171896c6b208cc1488519155c8ff1551aba13544d6135c4d9136cd506b1c45d11d44662581ac60f583d80fc43dd23e842023c9ab96a88ac20e803a10e8c3a52af42f90bec30f0c0c8ec25748dc) else (if page < 3 then 0x6af11820ea83ab0eb03ad461517f45f517c45edafc6b89acb454433d450105442450486b0d01d0600181060c26a09982630975abb40680630190065019c146416d05904f01374135af46bb1ae16b5daca6ac480c20188593950f561f00c811eece601ef4c663b88b843c347862e08b80 else 0x478d1e94bedaa418cc73545507284e5c733453c72f45252f44da47324535365453072d4ba92e94d9c5d94da10a04bd8569137c4e013844e34a7d29c6c4dafe6b352611235075123849e12584c313084c1461db0a6bf5ae36b65acc47bd03e0fec3fc10243fd101043010bc43210c5056)) else (if page < 6 then (if page < 5 then 0x4e78e815680e7f4dd54b355f9aea35d0dfa4c2958937d54ab55f1b026b98d3453b550b32a9274325cca149a526d3254ca349b0ca449bcb9d2ea91fc2e70b972e911f52e6d1f847d0b9a2e951f62a211602a4ca912a49abe6ab47ab49887c6495d255496536b6a953e21da51f11e392ff else 0x521d48b5731b396ce1b216c69b126c15ae96b4d3ee3d18f423cfcf3e3d6cf5e3d8d50e3d7cf625029b376cd5b206c65b116c11ade6b48ef04f30efd3be4ef83bd4f103c50f194f754f46b00ed953855e73b9d3c5537d5806c61b106c0dad13ab139d3b0139b4e84ec14e653a34e693a2) else (if page < 7 then 0x25ed73025fd72f25f98d75cb98d6631d8c2234c8d723508d523589165ba491b63216e824556e624656e562fc84d5bd45ab16b05b016b45ae17845dd5c917225c845db14ec53c150853d15cc56e15b56d460156d25b44571128c34d06380734030ff64004ff94009007559d0035209008 else (if page < 8 then 0x3514d46351cd64358cd62654cd60654194d6530d165f44c26309cc3e30d17df5f799095f757da636d7b32ce8b3b2d30b465ef8baf5f00bb5641d7bf5ef17a02ad4ab62adcab82b6cada6420ad92b619062b5d905641176227dc9f863756f6250c9492510945251d7335cc98de5cc4980 else 0x66cd9b23d3cf4e3d3186e64b586c64bd97564acf6f3c14f043c9cf293c919196174f2b646d965645ceb43acceb23b44ece611d8f465c995e61158f23900e3a38f8e3c638995460a4e866098e8960acd91369cd9a3648d943658e0537f8dfd6024e03658580f602180c653994b5fa4d44)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x4b852cb4b552cd4b4d30c4c4d31260499c04c4181066f581468999bc4aa5a2768952a56891a2349fd22a48ad23d48d19d05ed11c047051cc471919946619f167bd7634435115444576e42bd73c42d173a673d0ad5ce50b35ce19c95cdd9c541ad6f241c56f066e506941bd6ee66d56ed else 0x6489a0569b19246819a7d52e94d463e58ff67a18fb67918fd6799a715189465519188c623588b6955a5b503541661e5a1150498766905a0d6939a0f68fd3d14f913eb6191a044fa186568d9a006931a0268d13b54eb93ac61559e267853b04d713454d393464d2d82f675983168a19d2) else (if page < 12 then 0x576d59a56615a465e15a965eda4365e5a4556955a865e95ac5615584659d59265a9a38563959165a559065a196e65b5a3964f1554556d559555d577650957855d5a7a55d9a7b6a0da7954155115451932545d938685d934684da7464d9a15539d4e553994fc53ed4fe647d5026499a08 else (if page < 13 then 0x42199b041159a66674f526650f083ad9970392995c36b594a31499132d7d9032aed8eb286d8d525318bc236983560645b15fe85446cf9b3f6d09b486d45b526d4d68c6989a6366b5a646a359af667167a59dd67659d599358c562d58b162b58a963958f999859055e357b55f357c95d6 else 0xed8b350ed4a130ecc6c70ec97a4502540845a51672eb4bac2e48b6f2b50aa42a2ca832a08a5a28cca3228c4a3028bca2e2898a1e2875a9f5a21a9e6a716336a695e56a61a975671a96561d5656a195066a094eb51f93fe69513d5691d36168bd2e7688929668259fa67b19da44c99c4))) else (if page < 16 then (if page < 15 then 0x22a88a93918c492294b522290a17228867219c46681974658194c64f193862f189c61018185f417c45f017904fc13ed33b13d92c513d524213cd1d044804f13ec44f038c84ef3638c4613b04eb13a86c813a16510f143c44ce83c04b0c3bf0ef91bf447c3bb3eb83b938bc3b83630c1d else 0x3ddce24388ce173854e143848e10382ce0a3608d8135dcd7535c8d7135bcd6b3598c093018bf02fb4bea2f88be12f6cbd72f0cbbd2c80b1e2c2cb0a2c1cb022c00afd2be4ae92b84adf27689d8270c9c127009bd26e49a9268899e265498d59848b358548b256d946c22bc8ae22b5127) else (if page < 17 then 0xda435403300ca03201cc07281c708a01fe07e01e7079011d03cc0ef03540d309d014b04d410c037c0ce01d9b736da1b636d7db5d57d13274c9931b4ae52b84aad218485920b481d1ad46b11a1467d0e743950cb43250c242e903840dd03340c903040b4fa23e84f8a3e24f853e00f7d else (if page < 18 then 0x40b102b3558d252938b6d2db0a253188c6128dcb6022848a01b847781dd86db1ee06dc12ac5c31298553153d3c93ba47cd1e50ee51efc4f413b44e7139929134fc86b21888540d7835710e042d106c4c812ec4ac10544ce12e44aa07a01e5078843c10a041903640d703503bc0ed03b0 else 0x5f097b95edd6c35b056bf5ea57a75e8d7a25db176a5ad96b45ac97095c1d7345c957235c657155c217065c116eb5b556d35b016be5ad56b35ac572c5c6d70c5b916cc5ae969d2b38ad3537097925e090b244958253894b4463918d4ef918c450d14247811df44dd250493d13e476d02e))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then 0x67ed90d663590c655998b642d955662993e63c58f0645991564a991462e58b862d58b4622583d617186b60e97d85f51862601978666397aa5ea17f45fc987861c57a65fbd86761857a55fb98595fcd7f15fb17eb5d0d8855db576b5f0d7bb5d9d7d95da17b55f817d75f5571a5c61716 else 0x3cdd5d14b809fb43510d308d146054c90c744b06fb0c547e62a7c3040b7981a2e044bd3c2cf34275c39b0e5195b6569a2d6a5195968b1a926a4190e644591067e19f763a19d969d59d769c9a7063499c169a9a7669cda6e69a19f3693d9f568a9a4d67d1a29692da1a67799fe676da0a) else (if page < 22 then 0x14d94f918b466526d49b727b500606452ba46c0d8318c927351a92084f703ca581154f5d50fa32c8888526d978928357901ae863c5d015a2119c3cb0f3818644503e82f98a0522046a7253511728103de23249a616c83f91ae49dc19e8e2643a06c16400efe555817448cc1210fa8387 else (if page < 23 then 0xe0c37f58e154e5575153538d67954cce8e1eb587b51ad1195088e31241ccce5a58f0c2a709cf24857d300703481fa06ed247d43a3984d93212cfed272cddc2e18e2020b10d53be84ba0b04e840aec3140cc0e850bad9e954607585ec82860a582d34ca0c0c50b83e41434a0f4d1d1a8 else 0x62100002bad636145caf744fd07416a07f2202cb393ee55483e6cade550124961e87e3551c8130c7801633c02c62070f3c51ed5341ac11f00bf81934894ec45abcfba0ba05bc3b702dc411c0a2143d0b84d7d0f546c8da63614b4247357f8587d5b3150433251d569f5a8c0751a1103d))) else (if page < 26 then (if page < 25 then 0x5278e49314489d226c7b31dcc7721b40edd4ee53bb4b952e6492d24c44bd12e44c567b58c9b726dc1b6f6db5b6c6dadb6a6da5b676d99b646d89b5e00ed5b90a2c9f22e1d5530a387b41be48f51ec4e4761007ee5868a19230c7ef3278c2a30ace8c298899b3cd4f3d1fd89a80e00f9d else 0x517c6e518c423e5f3000b3bfd6fa06487a1443c396444d6652d2d7982e355f7590c94f535911d223488c221088322088800e4038d0e2c38a0e243880e18ab42acc93d250093e23408d145c517311102880a342920a1429306b41a4020408c02144d20e744e500a0047056957b527549f) else (if page < 27 then 0x3654bc94cdd35136a52bf3dfc77b2d356a65b8432831ec66d5b183813a486eb0af91fa323947a488d78d2cd940c2f743f728d045e12419eb2dd523a53c16b03b2c60e4400d9d4d6522f5a612db4c893434ab415e1268e9c23b8154406d44d5eb12b537c8d7d1ce4a5f4ab85212e407b0 else (if page < 28 then 0x1624bff4b4953f282ca0342b16a5585c07e16291d60ca86e26520f380e7c8972809112562089e2904a65471430a37315e41b190e11d98bdf5c3921f0d4034f51613df44997465d0913043882374870f3b02cd7034cd0029479d07628f990250dd45b245022931e89713888b7d1ba974f else 0x2c84ebd116d67d58d4aef35a1692260c87f34ad53a30f43f550cd35b30e166427e49fd4d6879f59312e4050162158609ff5c092064b05077008c1735becb2c17a534a429cc4e0c4886a44b4da5442969e40ec92b5dc874f118d45c2a7429c50d83a75e20b9554f0a6448a55374441627)))) else (if page < 34 then (if page < 31 then (if page < 30 then 0x5d5c2ff5504d9e2d55b750d0942f4b3934f01e555a58283ae00d54591d5c28255701654cb92d031093ab4e4cef71b682e2204162f09f88000a0d7943c8880a308c1360d9856f3c3944c2d509d53f44fd20c1d06d14803080a050b13e593e13128041073516a50b54743af0f4d10fc7c1 else 0x56bd17445d917745d57ea4a552944a4929362b96905e8508242010412dfd6b808e12c00a642a743dd0f44d810c132010235ae47955a90ba82e8046431fd184329d1cb48f17ab0f6475628407db3c043ff3400c4f09280590a9816f0048b56085ce430f198e90e107591d35a8f6a7510b) else (if page < 32 then 0x48fc03728582b6080818913f533c472827962a03dc30482aa04c8050580d1de2cd166f1f607d60acd26e0f5406b1f3d3350bbc06d48792d8473d2c45bf58b24cb074854a589d447814a627d6b762c58a0496d8af62b51dd47ac895225868d5d9902a40a10273dd4f743dd979c5d9577d else (if page < 33 then 0xd58f4843cd49a37916ad2784b261d25020625ca7d42f9473547019855350ea01f0c2c44308c1640450c268d49b52648b440e501e1d310f904050ff534808f01a4230231d56230c465224e85ec51d83290f1c05d01b006e059c754224c89801c804f5578b2a0ae51b5081166d3088c2f else 0xa604bc2d44c0e30b8c4538787e9657cede381c4105a70a9862882f1349c31031115a13a0128a4a1c4fe54a950f3d9532d2a597295a4c0b901787ed1f4c9a125789623340c8532312725a449900858e685be4a970c9154c32e966a00c954442ace6f2c9d0f60b58f592d2165a54b1067))) else (if page < 36 then (if page < 35 then 0x2b94dd93a2ccbe32f58a32b985830bc8b33084c19a15e10ef6239342447010b00e80534b2405f59707fd11ed429024426c0b7ceda01802e004955fb4d508a646b87ec1f892832e581d24d34a9953041b5075d6bd0654b084a049fe084174b46dcb2d06d0c4c3d6158c2064c135be0da3 else 0x6e01b8570e1d1f7449cd26fc9d3c7171cb97105d387019d0270cdb957595bdd7531bd27451d647259c6274c9c5972c9bff7115d547579b7b6fc1c0974adba56e85d376f45bbc7569bca6f59bc77285c9170d1ce96ee9c0a7215c907251bbd73a9bb12de88c53930b852c0c4c912c41d0) else (if page < 37 then 0x7d55f567b29f8e7b91ebc7ae1eeb7cd1ef57dd1f5c7d19f997e99f9e7ca1f487d9def77a55f5f7625ded77ade6e77b9dc778a5e3f75edda07965e1c7765e137731e817721df97969e70768dd8175e1dff7889df87635e2173b9b89743db7d72c5bea7561c2a6e35d006fd1b7a6e45cfa else (if page < 38 then 0x822e08882ae042828600282be00a808e0ae7ed9fb57f8a0c5805608e8019fe47f3a010827e06380060098021fc382b5fb982c60207fa20b780fa0b67f2e0497ff1fef81c201681b60917f860778225fb382c9f337c39f067e05ecb7a91fab7b11f197c6df0f7d01ed27a95e967ab5ef8 else 0x835a07c834209581120d480ea043816e0a77f4207f833e07d8305fdd7f7a0727f55fbc7f9dfd8823dfb27f1e0178271fd97fd1fd37efdfd680d1fdb809204b803dfe97f25fc88355fd47f1a0a27f15ff37f5e08c))))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 5 then (if page < 2 then (if page < 1 then 0x2b1e068025600314603a82f09129004706573f7771c264f0a70a80a945e03b03c01001101301409c1e12aa21712a0e459208008c21168d00204523122d08717928504416e3c408409d09e09f0a002502602702902a00700800a00b3026e8058 else 0x1ad02148c03010810906806403947a04c09b0ae47012419b15717e06c0d802301d03155008f4891f35334740203a03980726c10990864860740832dc5380330ec5805270431c30c30460691591dd17002c5890d10e508107701b7611151ac10b) else (if page < 3 then 0x28d4b105110027526450d0f900d47e57d06705050802d08847d0e700e0c213a00f04d10c51063507319a00c0121a21a01a11a31a40ed52a10518e00919759019619819952f56d0ea44222f0f243f03850107606b09202e04046706e0c43900f7 else (if page < 4 then 0x1c905654401c5995ac5580280041b41b11b21b31b545b1781300ca05d15505e05f0600610b904804904a04b05a2934830a21820180710530e85155a65665322b914d5954e72610820c10550af14a05c53f5b751453458357f13d45f4ed472223 else 0x520da07002207b3c804e6c60de1e407f0b60db2134f018652d12b05b4682f51850ce0d408e4f221c3e30bf02459f0a60eb1d91da1db1d80663b84ef52c5560ee5a447f07514e52954f1880df56755e57a4f45a80345aa30403d1c81c51c61c7))) else (if page < 7 then (if page < 6 then 0x5552eb06f1de3490fa52b59822522401903e0fb1060e652e17a5285933a650a3c557e3bb0891d411b53607e66708d08550901521218f54d54c1400372e52101fd1fe1ff20013659c5ba18123b2362a45915110ab0be1c42f253950713e078505 else 0x5023807b63897b77b37b831a48846005700555c37c0363062b850028c45c6074ff3015a10aa59e0595a50a158f58520b21d05407c1285bc0e00e10e20e30ba0bb0bc0bd1893bc3ff4ec56c56f22131712f2f42343c711727213b17f1582ea49e) else (if page < 8 then 0xe91e92fc5d00fd2a51b018a17b10d3c35841044ea01f5b559776500049b0011022671ec29204201712507938214223f1e31ae3bd16916707a51901a0358450cc2ff1af78f7686887045a953708b2070b514558d3072093ba17639e2ef5622de else (if page < 9 then 0x37301615a4e659657906329921f1a65a35355164ee28b55151331404f03201e59453c18b1ca1a518d59a5b157858b02f5775ae18c3101ee03f2b023a53b0d915f3155486682c65601354f64b459d5630c047357b0411bf1120dd09a74e1e26d6 else 0x7ac6760c726917c49520106a06d4eb5170062c92c71dc1f43c93c00fc13761322e49122b))))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x869744102a0ac391dc8b561b175d0715a2c1a47c880862c44a0fc07020f80240a02d221ad3c1f8627c62b1a8fc111d85d4dd7963e5782609ca20a0292a8ad2dca300c042600501a4c6d0f70ec1a7aded else 0x4d5639619d4edda78d41114894485a2945f3713d5f48393c6d22250138792d11a0d0788e6583a0e93a8eb3b4cb4b4e2694006d4fe3399e36d3f2f4b38b5392a47538ce4394e60d44f06413149e681c85) else (if page < 3 then 0x48d4764d946559639e589613472a5896258962583347396258521a70b42e0bd2096258960df68c0c0340e03c251d203176589625896258960870de5819d275841d7325859cb00585c58010164d01181e else 0x962587ee455cd7a2e25820258962589608d96258961152705547c907fcda2b97111c2065d986659a43537812584cd3e8586c9625896128962581225896129961d5960ee962589565896082140ac33e0a)) else (if page < 6 then (if page < 5 then 0x9614231258610ab962589115183e5896258960ef62a58962584b8219619c962587907196258962589625896258596589625861a5810a589620596258962587d8a8102581e87b96172269f3961ea960bc else 0x60c6e962537dd6f054f0961c496258962589604b9601296258962587725876e5896258962589625885658962589623d135821be583b25896258962589611135258960cc962589603a72658961e196159) else (if page < 7 then 0x81a58962589625896258962583c8f63ccf43d5f974dde1fc419625896258962368989d278a127ca096258962581c0a424c9425c95962589625896258570998961d8a1f86490e961304aa58960de53a58 else (if page < 8 then 0x54d54556589625896258962589624819658962589621b961e8962587fa58962589613677e010903e9617c132494711d4791b962589616696258962589625896258962273fd0340101409461443196258 else 0x782589625853618962589614c96188962580625823a4205e589025896258962585dd7630258632588de5867d25962589625808a58962584c95d0715696258962586825871a5872e58962589625894552)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x96258962589625896258962582ee589618596258962589625896258952587a658960ba9625834658962589625896258962589603c9625896258962589625896258962589625896258962589625896258 else 0x962589625896258355af9625896258962589621996258962589602396258962587e94b96258962589625896258962588e2589625896258385e796036962582fdad8c6589625896258052589625896258) else (if page < 12 then 0x75258961fd9625896258962584ad89961459625870a58962585f981962589625855e589625896258961c09605896258962589625896258962589625896258962589625892e5892a11962589625896258 else (if page < 13 then 0x962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258961b89625862e588522e962589621c9625896258962589625871db096105960026a658 else 0x96258961b2962589625896258962588fe5896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962585ee5896258962589625896258))) else (if page < 16 then (if page < 15 then 0x96258775915a1c59611996258962589625896258962589625896258962589616c962589625896061961c3962589625896060962589625896258960819625896258962586f2589625896258961e2961be else 0x64258962589625896258962589625896258962589625896258962589625896258962584925896258962589625896258962589625896258962589625896258962589625891d3a61e585a8117d65896246) else (if page < 17 then 0x2325896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258 else (if page < 18 then 0x44cb62be5896076962589625896063824c1960729625896258962589612c212589625896258961b630c2c961ac3c65896258962589625896258962589625896258962589625896258962589608f96258 else 0x96258962589625896258962589620d962582fa58962589625896258962589625896258962589625896180962587b258962589625894a589625890658962589607d96258199b79605b962583825896258))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then 0x6aa589625896258962589620e961099612696131462323098f939f29625834a3c96258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258 else 0x32a589622985e5851057735648d0c7190d696258249704bd175e49b4416e14e589625896258962589625896258962587665893633364c88be58524a7962582e6589616b57cb250e5850258961bf229ae) else (if page < 22 then 0x315692d6588210a8ea2287e58962589625896258636582458e9625896258430d79625882dc1962109610b961b396258960f9961165fe58962588c06843e5856d5a962589621396258960fd9625896258 else (if page < 23 then 0x962589619b9614f96258326587c2589625888e589621e960fa9610673908960d8691148d6586a258485a683150962243ed787be3b34e2a5b41f5289668a5872258886581265896258685f431a5896054 else 0x9625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258961fc9625896258962589625896258962589625896258))) else (if page < 26 then (if page < 25 then 0x962589625896258962589625829a589625896258962589625896258962589625896258962589625896258962589625896258962589625890e5896258962589625896258962586ae58962589625896258 else 0x96258962589625896258962569625896258962589625896258962589621258a5896258962589625896258962589625896258962589625896258962580c25896258962589625896258962589625896258) else (if page < 27 then 0x9625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625806e5896258961d09625896258962589603d else (if page < 28 then 0x9625896258962589625896258962589625896258962589625896258960019625896258962589625896258962589625896258962009625896258962589625896258962589625896138962589625817a58 else 0xce5896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258961cf9625896258)))) else (if page < 34 then (if page < 31 then (if page < 30 then 0x962589625896258962580ca58962589625896258962589625896258961d1962587ba589625810e5896258962589625896258962589625896258962589620296258962589625896258962589625896258 else 0x962589625896258961b96edbd962586ea58962589625896257962589625896258962589625896258962589625896258962589625896258962589625874a5896258962589625896258962589625896258) else (if page < 32 then 0x9625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258 else (if page < 33 then 0x96258962589625896258962589625896258962580e2589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258 else 0x962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625875a589625896258))) else (if page < 36 then (if page < 35 then 0x9625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258 else 0x9625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258) else (if page < 37 then 0x9625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258 else (if page < 38 then 0x9625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258 else 0x962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258962589625896258))))))
  (v >>> (10*(i%64))) &&& 1023
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x12708bd4829c0520279302980cc03601700a004e0229302980cc02e014009c0440069302980cc036014009c044006a7033809c00f4e037013801f380dc04e007ce02f013801e9c052027003e7014809c00f4e037014809f380dc052027dc052027003d380bc052027ce02f014809ef014809c00fb80bc05202792845e4a115a905280a404b2403200d005802801280880092405200d0058028012808800924052019006802c01400940452405201900580280128088009240520190068028012808800924052019006802c01280880094a02d0128017280d405a025a5014809400b94052025002d280d4052025ca03501480975014809400b4a02d0148097280b4052025b4052025002ea02d0148097c81640720198c026007002000c8058028008b202100c8056c8084032017b201900b80562c09601b0078030017009001a2c09602b0078030017009001a2c09602b00d803c01800b804a2c09602b00d8030017009001a2c09602b00d803c017009001a5c032017003ee01900b801f700f806402ff00c805c00f1404a00d003801800a80480091404a015003801800a80480091404a015006801c00c00540251404a015006801800a80480091404a015006801c00a80480092a05501a8056a80d402a0059501a806402b2a01900a8017500c805400ba8074032015e806402a005,0xf710f5b0f2c0ec80e640e000dd10da20d740d460d170ce90cba0c8c0c5f0c300c020bd50ba80b920b7c0b4d0ae90a850a2109bd095908f508c608980869083b080c07de07b107820754072706fa06cc0668063a060c05de057a051604b2044e03ea03bb038e0361033502d1026d020901a50141011200e400b500860059002c0000) else (0x8203d0168076f408203d01afd02080f406b0407a035016fd02080f40770407a03b016c081e4082039b903c8104073e408203900cf902080e4053e408203901af901c80dc033e408203901bc101c80dc0530407203701acdc2533605b01d807c03801b80c804d3605b01d807c03801b80c802d3605b01d8070037019009802d6e037013805fb80dc04e017ee03f01b809e6a1299a02d00e803c01c00d40640249a02d00e803c01c00d40640149a02d00e803c01c00d4048014b501a809402b6a03501980975019809402b33092cc80e403a01b00d00660220094c816403a01b00d00660220094c816407201b00d00660220094c816407201d00d00660220094c816407201d00d80660220095981cc06a0339784a65c0ae03700c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003b780bc0560279684a65806c01e00c005a02a0120032580ac03600c005a02a0120032580ac03600f006002d0150032580ac03600f006002d0120032b40da02d012d680b404a00dad01680ac04b2b092cac22b5a0ab01680ae5406a01d00b805802b011002a540aa03500b805802b011002a540aa03500e805802b011002a540aa03500e805c02b011002b580bc05a02b9402a007003001480980480089402a00d003801480980480089402a00d003801800a404c0089402a00d003801800a4048008a903480a404b52069014809f480a404e025,0x1060103210030fd50fa70f790f4b0f1c0eed0ebf0e910e630e350e070dd90dab0d950d310ccd0c690c3a0c0c0bde0bc80b640b000a9c0a6d0a3e0a1109fb0997093308cf086b080707d807c2075e06fa06960668065205ee058a052604c2049304640435041f040903da0376031202ae024a021c01b8015400f0008c005d002e0000)) else (if page < 3 then (0x52c24b9a0cb026812e9406a02d013809804b021002a940ca035013809804b021002a940ca035016809804b021002a940ca035016809c04b021002b5816c09e04bcb02d81340979604f026812f5813c09a04bb604f026812e92141a484be92129f206902c8126900c803401400920460220023240b2051024e48164092045c902c812408f64092047022d1c24f4606301980ac04e024011c08546063019809c048023810800d4606301980ac048023810800d4606301980ac04e023810800d8e057023801f3813c08e007c7024811c00f3c092047003d1424b4406201900a804c0240114085440620150098048022810800944062019009804802281080094406201900a804802281080094406201900a804c02281080098a0550228017140aa04d022e502a813408b8a04902280166812408a005ca04d024811682137a084d68212fa084b682129a08466800c0040010407c0380180082800c004001040780380180082080fc07a021fe03f01d80defc0fe04101fff02080fc03ffc08203f017c101f80bc03ffc08203f01bc101f80dc03f0407e037017ff02080fc0777a07d01e80b6f40fa04101efd02080f403b7a04101e80b7e810407a02d,0xdcf0db90d8a0d260cc20c5e0bfa0bcc0b9d0b6e0b400b120afc0ae60ad00aa20a3e0a0f09e009b10983096d090908a5084107dd07ae078007510723070d06a9064505e1057d051904ea04bb048d045e0430040203ec03d603c003aa0394037e031a02b60288025a022b01fd01cf01a101730145011700e900ba008b005d002e0000) else (0x1f40ba055026fd02e816c09bf40ba05b02ad6422b5806c01800b205602a0120031b207902c8067640f2059024f902c8124033b20790308167c81840b2019f206102c8127c81640aa019f205902a8127c81840b2055d903c81640afe40b205700cf902c815c093e40c205902be102c815c093640ae05500cf902c815c0ab840b205702af903b81640afae05902b805f5c0ee05902bd902b814c08fe40ea05902aea81640aa015a901c80b405602a014c084012a903480e405602a014c084012a903480e405a02a014c084012a903480e405a02b014c084012d3039815c0a7cc0b6057029d3c29b4f0a0d3c253fc0de05f027d380dc05e028013c09404600753819c06e02f014009e04a02353819c05e028013c09404600753819c06e02f014009e04a00753819c06e02f014009e04600767813c09600fde04f025803ef813c09600fde05f027812e9a149a685069a12fa684b69a129fa06d02e8136980cc03601700a004d0250112980cc02e014009a04a0220032980cc036014009a04a0220032980cc03601700a004d0250032980cc036017009a04a0220032980cc03601700a004d02200336813408a00dba04d02280376813409600dba04d0258036e8134096045,0xe110de30db50d870d710d0d0cde0caf0c810c520c240bf60bc80b9a0b6c0b3d0b0f0ae10ab30a850a570a2909fb09cd099e096f0941091308e40880081c07b80754072506f706e106cb06b50687062305bf055b04f7049304640436040803da03c403ae03980382036c033e02da0276021201ae014a00e600b8008a005c002e0000))) else (if page < 6 then (if page < 5 then (0x3c81dc0ea059f703c81dc06fee07f03c81dff81e40ee037fe07903b815ff81e40ee067fe07903b81ceea133ba03d00f807503901900a8034f503e81d406bea07d03a8157d40fa07903afd03c81d406bf40f2075032fd03c81d40e7710a0dc425fe207103480c7c40e206f036f883bc0e206fef03f81bc05fde07f037813ff81bc09e02ffe06f03380bff81bc0ce04fef03781ac09fbc0d604f017ff03781ac05ffc0de06b027ff03881bc05ffc0e206f027f681b409a02ded03e81b405bda07d0368137e81b409a02dda06502680b7e81b40ca02dfa06d0328137881b409a02dfa0710368137881b40ca04dda06b02680b7e81b40d602dfa06d0358137c81a4092029e903881a4093e40e2069014f90348194053e40d2067014d7c24b5f08bd781bc06002f81680ac04e00f6f81fc0be04ffe05f027807f7c0be057027ff02f815c09ffc0be05b027ff02f816c0af5d08afe83740fa05dae03700c005d02d015009801cdd03e817409bf40ba04d00eee81f40ba055,0xba60b780b490b1a0aec0abe0a900a620a4c09e809b9098a095b092d08ff08d108bb08a508760847081807e907ba078c075e0730070106d306a506770649061b05ec05bd058e05600532050404d604a8047a044c041e03f003c2039403650337030902db02c502af024b021c01ee01bf019101630135011f00f0008c005d002f0000) else (0x2040fe079030c081fc0fa0618103f81f40f37f0bedfc2f37f0a7dfc29b7f0a4dfc2837f097dfc2537e07f02000fe07a03b01b80bd7e07f02000fe07a03b01b807d7e07f02000fe07a03b017807d7e07f02000fe07a037017807d7e07f02000fe076037017807dfc0ee05f01fff03b81bc07ffe07f03d80fffc0fe07b037ff03d81bc07ffc0f607701fff03d81dc0bf7d0bcdf42e37d0a7df429b7d0a4df42837d096df42537c04001f40f407403601700797c07e02000fa07a03a01b00b97c07e02000fa07a03a01b00797c07e02000fa07a03a01700797c07e02000fa07a03601700797c07e02000fa0740360170079f40ea05d01efd03a81b407bf40f607501efd03d81d40bbf40f6075036dec24b7a07d01f80f60720350168075f607f03d81afec0fe07d03dff03e81ec077fc0fa07b02dff03e81ec0d7fc0fa07b039de429b790a4de428379094de01f008003c81d80e806801c7c81e40d2059f206902c80e6040f206902cfc81e40ea059f207502c80e7c81d40d2059f903c81dc0b3e40ee06902cc081e40ee059,0xc520c230bf40bc50baf0b990b830b6d0b570b410b2b0b150ab10a4d09e90985092108f308c5089608670839080b07dd07c707b1079b0785076f07590743072d06c906650601059d053904d504a70479044b041d03ef03d903750346031702e902bb028d025f02490233021d020701a301740146011700e800ba008c005d002f0000)) else (if page < 7 then (0x1520a7043809f9c1520a7043db82a414e027b7054829c10f5e0a9053809f9c15e0a9053d782a414e087b705782a414f7a0b50568296e416a0a9052da02b01500a50510210049c80b405602a014a0a20127202b01500a50510210049c80b405402941440840127202d01580a505102100495a0a504280979415a0a5042da82b414a025e505a82b414b6a0ad0528216a414a085012da82a414a085ad054829404b5a0a90528216d415a0a9052f0030014209e04e0260041ac0b604f026012e0920435b0278130097049021802dac09e04c025c12408600b6b02d813c09804b824802dac0b604c025c12408600b6b02d813c097049021802dae0b704b805f5c12e08700beb82dc12e087d704f825c10f6e09f04b821e6412e08700bda02701300950490210029a809c04c025412408400a6a02d013809804a8248029a80b404c025412408400a6a82d412a015d504a821402b6a09504280575416a095042ea82d413a095d504e825410b6a09d04a8216d413209500ae702b813c08f045021801d900a804c022410c08400463029812c08e044021c00d880a404a0230110085002404102079020c081e40c20418103c81c40830207d0308106040fa071020c081f40f20418103e81e40e30207f0388106040fe071030c081fc0f2041,0xecd0e9e0e6f0e400e110de20db30d840d550d260cf70ca10c4b0bf50b9f0b490b1a0aeb0abc0a8d0a5e0a2f0a0009d109a20973091d08c70871081b07c5076f071906ea06bb068c065d062e05ff05a9055304fd04a704780449041a03eb03bc038d035e032f02d90283022d01d701a701780149011a00eb00bc008d005e002f0000) else (if page < 8 then (0xf205b02d01660a204900cbc81740b40598288124032f205d02d81660a204900cbcc1760b3019f982dc166033bb05b82cc067e60bb05b82ceec16a0b3019f982ec16a0b3f305b82d4167760b705a82cfc01800b105702b0150030ee05f02c015e0aa053023af81600af055029811c02eee05802bc1540a604700bbb817c0b005782a811c02eee05f02c015e0a604700bbbc17e0af047f782bc15608fef05f82bc1577e0af055823ebc1560a7047df82bc1560a7ec05e02c015a0aa0520232f01600ad055029011802cec05802b41540a404600b3b01780b005682a811802cec05e02c015a0a404600b3b415a0a5046d682ac11a02ded05682ac11b7a0ad05580b7b417a0ad055de82b415608dad055829411bd40ba05702b01560a20455d02b81580ab0510228055d40ae05602ac14408a0157502e81580ab0510228055d40ba05702ac14408a0157582bc15602bbb05782ac057d60bb05782afac15a0ab015dd82b415602beb05d82b41575e0ad05580afac15e0ad055dd82bc15a0abe805c02c01520a60520222e01600a90530290110028e805802a414c0a404400a2fc16e0af053f302d815c0a8053828810d6c0ae054029c1440860137302d815c0a8053828804dcc0ae054029c1440860137302d81500a7051021804dcc0b6057029c1440860137382dc14e087e7057829c10fce0b7057829edc15e0a7043f382a414e027,0x10040fae0f580f020ed30ea40e750e460e170de80db90d8a0d340cde0c880c320bdc0b860b570b280af90aca0a9b0a6c0a1609c0096a091408be088f08600831080207d307a40775071f06c90673061d05c705980569053a050b04dc04ad047e044f042003ca0374031e02ef0299024301ed0197014100eb00bc008d005e002f0000) else (0xe5066832418baa0cd0648317f81800bf05d02d815c03efe06002fc1740b604f00fbf81800bf05d02b813c03eff05f82bc13ffe0bf05b82befc16e0af04fff82fc1760afff05f82ec16f7e0bb05b82bf0417e0b701ffe030017a0ba05a0270079f80c005e82e815809c01e7e82f415a03dfd05e82d407b7a0b505680f7f417a0b5056de82d415a09dfd05e82ec07bfa0bd05d82b7f417a0bb05ade82ec16a0adf806002e416c0b404c00e3e01800b905b02a0130038f806002e41680a804c00e3e41820b901ce082e4132039f905c82d4133f20b905a82a7e41820b905bfc82e416e0b5b905b82d4133720b705a82a7d817c0b805b82c812c036f605c02dc1640a604b00dbd817c0b805b829812c036f605f02dc1640a604b00dbdc16e0b3053fb82fc16e0b3bf05b82cc12f720b705380dee416e0a704bdf82e416e037bf05c82dc12f780b805a82c814809401a7a02f01700b50590290069e80bc05c02d416409401a7a02e016a0b20520250069e80bc05a82c814809401a7a02f01700b50520250069ea0bd05a80d6f416a09501adc82d412a035b905a829412b7a0b905a80d7d417a0b905ade82e416a095b5059829412b720b50598256f41720b5059dc82dc16a0b3f205d02d81680b3051024ae816c0b40598288124032,0xecc0e9d0e6e0e180dc20d6c0d3d0d0e0cdf0cb00c810c520c230bcd0b770b480b190aea0abb0a8c0a5d0a2e09ff09d0097a092408ce089f08700841081207e307b407850756070006aa065405fe05cf05a005710542051304e404b5045f040903b3035d030702b102820253022401f501c6019701680139010a00db00ac00560000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x1e80dc06c03541a40c402a6e03601aa0d206202500a9e80dc06c03541a409402a7a03601aa0d206202500a9e80dc06c035418809402a6a831412a055f506a83140abba0d50628157741aa0c504afa83741aa0c5d506983140abaa0d30628257d41aa0d3062ee83541a6095f506e83541a7ba0d50698317cc1ae0d3029f9836c1ae0d3f306d83541a7ae0d5069814fcc1ae0d5069ed835c1aa0d3f0070034419c0cc0640143781a00cf065031811c04eee068033c1940c6047013bb81bc0d0067832811c04eee06f034019e0c6047013bbc1be0cf063f603701a00cd0650310119b80d0066832818808c02676034019a0ca0620230099d80dc068033419408c0267603701a00cd0620230099d60cf065812f6c19e0cb025f5836c19e0cbeb06d8334197d00d8068032418c0c40446c03401920c60620220091d00d8068032418c0880247403601a00c90620220091920c706282275c18e087023f3835c18e087d7067831c08fae0cf063821f9c1ae0cf063e4831c10e047e7064831c10fae0c9063811f5c1920c7043f3835c1920c7cf064831c10fae0cf064831f5418a085022f2835418a085d5066831408baa0cd0628217941aa0cd062e4831410a045d5064831408baa0c90628217941aa0c9062e6832418a085,0xea50e4f0df90da30d4d0cf70cc80c990c6a0c3b0c0c0bdd0bae0b7f0b500b210af20ac30a940a650a360a0709d80982092c08d60880082a07fb07a5074f06f906a3064d061e05ef05c00591053b04e5048f0439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x7883b41ca0adf1076839419bfa0f10768397c41da0eb056f883b41d60cdfd07883b41d7f00e907303901900a8034748324152069f10748324153f20f107482a7e41e20e9064f883a41ca0a9f10748394193e20e907382a7c41d20e7064fc83c41d20e7e106f03701b00d00500182000e106f03601a00a00304001c20dc06c03401400608083841ba0a18083841be0a1e106f837414301070837c1bb0107f83841bfc20df04f817ffc1c20df02fff83841be09fff070837c19fc20df06b817f841be0d704fff83841be0d7e106f835c19ffe0e106f836f841be0db067f0837c1b60d7fc06e83681a80cc04e0173841ba09d02efe83841ba05de106e833413bfa0e106e8337841ba0d502ef083741aa09dfd07083741abc20dd06a8337f41c20dd06df083741b60cde106e836c1abf40de06e036c1a40ca02d708364192059d906a83240b3f20d906b8267e41b20d7064f083641ae0c9d906b83540b3ec0de06c035c1a40c602b6f03601ae0d206302580adec0de06c035c1a409602b7b03601ae0d206302580adec0de06c035c18c09602b6f835c18e097f706f835c18fbe0d7069825fdc1be0d7069ef835c1a60c7,0xd730d440d150ce60cb70c880c590c030bd40ba50b760b470b180ae90aba0a8b0a5c0a0609af0958092808f808c908990869083a080b07dc07ad077e074f072006f106c206930664060e05df05b005810552052304f404c5049604670438040903b303840355032602f702c80299024301ed0197014100eb00bc008d005e002f0000)) else (if page < 12 then (0x1f20f507481e7f81f00f707903981ac076fe07c03dc1e40e605b01dbdc1ae0b703bfb839c1ae0b7ff07b835c0effe0f706b82dffc1ee0e706bfb83cc1ae0b7ff07b83cc1aff20f705b81dfe41ee0d703bfc83dc1ae0b7ff07c83dc0eff80f807a83c81c80b403a7e03e01ea0e406a02d00e9ea0e506a82d7f41ea0d503afe83d41aa0b5fd07a83941abf20f505a81d7e41ea0d503afc83d41aa0b5f507983540ebea0f306a82d7f41ea0f305afc83d41e60b5f907a83cc1ab0007883b81d80e806802c3c41dc0ec07403401600708003c41dc0ec06802c00e10007883b81d00d005801c2000f107603a01a00b00384041e20e9038c041e20e9058c041e20ed038f883b41d20718083c41da0e9f107783a40e30107883bc1d30107883bc1dbe20ef07683a7f81de0ea073033815c06ef107782bc0dfe20ef06781bfc41de0cf057ff83c41de06fff07883bc15ffe0f1077833fc41de0e7057f883bc1ce0cfff07883bc1cfe20ef07582bfc41de0eb067fe03c01da0ea06602b00d9f80ed07503901980ac0367e03c01da0e406602b00d9fa0ed05681b7c41da0ad036f883b419a06df1076833415bfa0f107681b7f41e20ed056fe83c41da0cd,0xdc50d960d400cea0cbb0c8c0c5d0c2e0bff0bd00ba10b720b430b140ae50a8f0a390a0a09db09ac097d094e091f08f008c1089208630834080507ae0758070106aa0653062305f305c3059405640535050504d504a60450042103f203c3039403650336030702d802a9027a024b01f5019f0149011a00eb00bc008d005e002f0000) else (if page < 13 then (0x71c08dc5062714089c10606fc17dbf01f6f4179bd01e6e4071b705b6dc06db505a6d4069b30596bc05dad0566b4059ab0556ac055a90546a4051a705369c04da50526940499904c65c12d9700b6541299500a4001fe0fe07e83f01f60fa07b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03541a80d306903301960ca4001fe0fe07e83f01f60fa07c03d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03541a80d306903301960ca4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03541a80d306903301960ca4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707303941c80e2070037c1bc0dc06d83681b20d706b03541a80d306903301960ca4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707303941c80e307103801be0de06e036c1b40d906b83581aa0d406903301960ca4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707303941c80e307103801be0de06e036c1b40d906b83581aa0d406983481980ca4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707303941c80e307103801be0de06e036c1b40d906b83581aa0d406983481980cb4041f20e1040c041f20f1070c041fa0f1070c041fe0f1060c041fe0f1070c041fe0f9078c041fe0fd060c001fe0fa07b03b81bc0be8003fc1f40f607703780fd0007f83e81ec0de05f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07e8003f41f40f407603701790007e83e81e80ec06e01f2000fd07d03d01d80bc03e4001fa0fa07a037017807c8003f41f40ec06e02f00f90007e83d01d80dc05e01f3f41ba0bd03efe83ec1ba07dfd07d83b417bfa0fb07a81f7f81f80fb07903a817407aff07d82ec0f7fe0fb07981eff41f60f303dfc83d4172079,0x17371721170b16f516df16c916b3169d16871671165b1645162f1619160315ed15d715c115ab1595157f15691553153d1527151114fb14e514cf14b914a312ab10b30ebb0cc30acb08d306db06ab067b064b061b05eb05bb058b053404dd0486042f03d80381032a02d3027c022501ce019f01700141011200bc008d005e002f0000) else (0x2b805c00bac04580b2b005800ba804580a2a005000b9804580626003000b93045fe83c41be07d038817fe41e20df03c81c40bffa0f906481f40f2049f907883240f2071024fe83e415a07d03c80b7f41e20ad03e81c405bf20c905681e409202dff05982b40fe033016fc83c415607903880aff41e20a903e81c4053ea0c905481d4092029cd06482a409a049014e5832415204b02480a73c16a0a902780d4053e20ad05481c405a029df05682a40be02d014e682b415204d01680a72c15a0a902580b4053920ad054812405a029b705682a406e02d014d982b415203301680a72c1560a902580ac053920ab0548124056029804201008203fe0fefe83f3fa07cfd83ebf607afc83e3ee0f6fb81dbea0f4fa81d3e2070f783bbde06ef683b3da06cf08183be05eee8373ba05cec8363ae056ea8353aa054e9834ba6052e7833b9a0cce5832b920c8e481238e0c6,0xa6a0a480a260a0409e209c0099e097c0967091e08d5088c084307fa07b10768071f06d6068d064405fb05b20569052004d7048e044503fc03b3036a032102d802c102aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000)))) else (if page < 16 then (if page < 15 then (0x320090023c0020008ed8146036ae05180bab805c023ac05180b2b0058023a805180a2a0050023fe04c01f8031f809803e00638013006000c6b02600ac018d404c01500319c09802700633013004c00c6402600900189802180630013004000c5b026006c018b404c00d00315c0980170062b013002c00c540260050018980118063f80fc013fc03e004f58126056d602b004f50126054d402a004f3812604ece027004f3012604cc8049812320090013c0049810300080013b604980dad806c013b404980d2b812602eae017004eb0058013a8014004e601260189800c004ff811607efe03f002ff00f800bd6045815b580ac00bd40458153500a800bce027002f3011604cc804581232009000bc004581030008000bb604580dad806c00bb404580d2b811602e,0x936091408f208d008ae088c086a08480826080407d507a607770748071906ea06bb068c066a063b060c05dd05ae057f0550052e050c04ea04c804a6048404620440041e03fc03da03b80396037403520330030e02ec02ca02a8028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x300086040fe05b01f806df80b603e00db5816c05601b6a02d80a8036ce05b013806d980b602600db2016c04801b5b010c06d800b602000dbf816807e01a7e02d00f8034d605a0158069a80b402a00d33816804e01a6602d0098034c805a0120069800b402000d2d816803601a7f02b80fc02efc05701f005dac0ae02b00bb5015c0540176702b809c02ecc057013005d900ae02400bab808602ec0057010005d6c0ae01b00bad015c0340177f02b00fc02cfc05601f0059ac0ac02b00b3501580540166702b009c02ccc0560130059900ac02400b2b008602cc005601000596c0ac01b00b2d01580340165702b005c02cfe05401f8051f80a803e00a3581500560146a02a00a8028ce0540138051980a802600a3201500480146002a0080028b605400d8051680a801a00a2b815002e0145602a0058028fe05181fbf80fc023fc05181f3f00f8023f805181e380146060e0030008f580ac023d402a008f20146048,0xb0a0ae80ab90a8a0a5b0a2c09fd09ce099f097d094e091f08f008c1089208630834080507d607a707780749071a06eb06bc068d065e063c060d05de05af05800551052204f304c4049504660444041503e603b703880359032a02fb02cc029d026e023f021001e101b2018301540132011000ee00cc00aa00880066004400220000)) else (if page < 17 then (0x112009a403200992009002d2009002e401200592009003d2009003e40120078e027003c700b801e700b801e3803c00f3803c00f1404a0058a015002ca015002ca00d002d401a00587003c28016180163002cc00b6005e005e046efc48611bf45e7b4c593af8569fe07e01f80f9fc0d603f015bf01ac07c02b7003580c0056fe06a01f80a9f80d403e0153581a805602a7f03380fc04efc06701f009dac0ce02b013b5019c0540277f03300fc04cfc06601f0099ac0cc02b0133501980540267f03200fc048fc06401f0091ac0c802b01235019005402467032009c048cc0640130091fc07e021fe01f0087ac056021ea01500879c04e021e40120087fc0c003f0103f018007c0206b03000ac040d406001500819c0c002701033018004c020640300090040,0x925091008f008cf08af0890086f084f0830080f07ee07ce07ad078d076c074b072b070b06ec06d706c206ae069b068906780668065006380620060805f005c1059205630534050504d604a704780449041a03eb03bc038d035e032f030002d102a202730244021501f301d101af018d016b0149011a00eb00bc008d005e002f0000) else (if page < 18 then (0x47021c5021fe03b019f102080c6080c4053c406202d82031016e202d014f101880be080c405f880bc053880bc05b3808e5011c101080670808403b0404201d8403a0198202100fc201f00cdf00f803ef807c02ff00b803ee807402b0807402bb605bbb01dcf807e7403b6c077d807e9804f3009dc0275009e88146c406342021a2021c4043880261004d1006e200d8401b4401f8803e1007f80363c01f3c05e00f9e01f007cf007801ef007801fe00f003c68036680b401b3403a00d9a00d002da00d002f401a0059600bac017a00b,0x6770663064f062f060e05ed05cc05ab058b056a05490529050904f604e304c204a104800460043f041f03fe03dd03be039d037d03680353033e03290315030202ee02db02c902b702a2028d027802640251023e022b0217020401f101dd01ca01b701a601910170014f012e010e00ef00da00b90098007700570038002400110000) else (0xcd05682373413a08dad04e82373411a085ad04682167411a085cb045d5822e3c1171a08bc9054822724132089c90448216a411208599044821724112087a9044821f1c14e087c704b821e9c12e087c7047821e5c11e087c7044821e9c11208797044821f1414a085c504a82169412a085a504682165411a085c50448216941120859504482168c10f260878b043d182164c10b1608587042eb02580afd81ac057ec0da06bee067013ef033809f2811404bb40ca025f3039f581af9c0cfec0b604bbe05b025fb02e816ee816c097c40a2049c2051024f102881370814409b4409a049e2051027e1028813e8813c0934409e04d96043,0x7a8078607640742072006fe06dc06c706b2069d0688066606440622060005de05bc059a057805560534051204f004ce04ac048a046804460424040203e003be039c037a03650350033b0326031102fc02e702c602a50284026302420221020001eb01d601c101a0017f015e013d011c00fb00da00b9009800770056003500140000)))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then (0x68833c19bf60bb055fd82fc1777e0bb055df82ec167f60bd05dde82ec1577a0bb059df82f4177e20c1058f882c4153820b1054f882c415b820b1056f882c415f620af056d9828eac1474e0a3a5051f08304143820a104cf0828413bc20a104fd0827c133be09f047cf825c11fba0bd04ede827412bb40ba04f027012408adb05ded822eec117b6093bb049ed827eec13f3e08b9f049ed8276ec13b3a08b9d049cf82774c1276609397049ca824f401600a00470230111620a1b1044d08226c411b4208d8d044d0823e3c1131e08dcf057823f3c13e08faf04f823f3c11e087af047821e7c11e087,0x73b071906f706d506b30691066f064d062b060905e705c505a30581055f053d051b050604f104dc04c704a504830461043f041d03fb03d903b70395034c03370322030d02f802e302ce02b902a4028f027a02650250023b0226021101fc01e701d201890174015f014a01350120010b00f600e100cc00aa00880066004400220000) else (0x2fc0fe04001fc0f407903a81b80b203efe07c03dc1e40e605b01fc0f3b80d806a83481880b502a7883241520a60520220051f20f107083601ae0d0064826412e0600244001d00e106c035c1a00c9050025c1100600244a015006801c00c005e029003fe83c41c20d806a8340140060f907883b81c20d005802a40e1b00d706a83401460880388144091f20e806a834019a0c90630122f008003f81f40f206802480e006e03500cca00d003801b80d406002f01680a4011e00c003f81c40d805002080e006002f0104001e20ec06802c00f2069014d0415006801c00c0052024004460146098030812407002000b00235814609e04c025fe41700b5051810407a02dbe05802bc14608e01f803e8c11207d02080f6fc0fe04001fc0f206e030815c07d40074028c11008003f81f40f2028b883f81c00ce06502000fe07d03b01b80c205e02c014009e042009002afc0fe06502000fe07d03b01b80bc04c025810803c01c009002bec1e60b3f707982cfdc1e60d3fb07b83cfd41e60b3f5079834fec1ea0f3f707a83cfac1960abfb07582afbc1d60abef075832fb41d60cbf7073829fdc1ce0c7f7077839fa41ce0c7f7074839fbc1d20e7f50728297a41ca0c5f50748397cc1cfd60e7f3072f383976c1a60cbfb06f836f7c1b60cbdf06d834fec1ba0dbdd06d832f741b60d3df06e836fc41c20d1f10688327c41a20cdd10668327841a20cf,0x102a0fac0f490ef30e9d0e130d7b0d170cb40c510be10b7e0af30a7509eb0987092308b20876082007ca078e071d06ac05c604fa04d804b6049404720450042e040c03ea03c803a6038403620340031e02fc02da02b80296027402520230020e01f901e401cf01ba0198017601540132011000ee00cc00aa00880066004400220000)) else (if page < 22 then (0x5501a807d03c81840b00550220053c01da0cc05601b7a01920b805a826010207803881040310006a83241400980300174031d00d506803241700b0054822010e0480147403841aa0c905c02c01520880438120051ce0c905c02c015208804380a2020f807082040f0041cf064829812c088043801b5010c08402a66021810804cb404302100691706c01800b205602a0120031e20ee07603a01a00b003f81bc09ffa0f107083601aa0a003064831c10e0560277e83541a00cd06482300da05dc004e02000b804101e00e006002000e80500190007e83d01d80bc055827813809204501f3f41f20f107603401920b00386683241600ad0500238111800860420102b010c0840164cc0e406a0330190084022e806c03401920b805802a411008702400a2000ff07e83681820b805a82c014009c049022ba01700b505682a4110028fb06f82fc1380920457c83541700b504c8258110018e105c026412c08803c0120031a00b0050022c111fc0f706b01e40ef4105701b807c030017809801dc008003081700b005001e008003a01400650413805c01e008003a0140067403541920c60530258110087024001ba01aa0d00648318110048a6033015006c02e014008802800647821c09c02ee506482b41520a604400a22e07203501980c804201170832413209604a0220031500a704380dc050027e806c035419a0c90440122e016a0ad0548298110028a082b00d803c01800b404800ced05a02941440840168092e016a0a805002040f206102000a26012e08701b806002f4c06603200d805c028012008800cd506482e016a09904b02200315008604200a26010c08400c5b0218108036c80430210091b00d506082d41400990440063e817c0bc05d82c81557c07e03841ba0d504001f40e806c01e7f83c41d80e806802c00e1460630158090047021009c00d0107883a41bc0d0067831811c04e9402a00d003801a80c00520059602b00d803c01a80c005a02900645c0b403a00f007002400a,0x16cb165a161e15a1153d14b3142913c6137c132612f712c81299123511c5116f113310d010390fae0f4b0ef50ec60e970e400db60d1e0cc80c7f0c1c0bb90b7d0b410add0a5309ef0972091c08ab087c082607cf0779073006da0684062005ca055a051104a0043d040e03df03b00381031e02d502570201019d012c00c800570000) else (if page < 23 then (0x1fc0fa07b033019008402200f007002400ae406a03301900b404201d008803c01c009002bf01da0e706602b00fbe20ee07403841820b00387f83c41dc0e807082c00e1c009803c8164093da0ea072033017a0b504e81b2000ff07983b81b60d703f7f83e41e20ee06802c0152070a0030010004101f00f0071fe0e105f028013e099043807bf41c20c105f02e015a0a0ff07883841b00d70500183a01b00d70678324110048e106b83541820a2050021810807e03e0183fc1f20be05b82d4126036a9052828810c08401a8097e01e00e004001fc0f207603881a00c205802080f0070030e405a02b014a0860426682c014607d02080f7fc1e20ec074034016007903480a6e01600a303480a25009904481a0070030014809bb81bc0db068033c19a0c604751c084022009002800c004a403200d006102a814009a04900478038010007103601840b005702780c005e0208c01840b005702a80dc06a02900cca015006801b80d406002d014809a000e106c03541a00c505002540c1e20a302080fc06ffa0b805a82c814809401a5801fa0e006e836c14608002c015404170078028c10006e0340140083f00f005c02c01460680145f01ea0dd04001f40e204d02080d6f80fc04001f40e805c026810405bf00d605c028c12c07901b5800fe07903081700b00500278082000ef07403841b00d006783241880a00300122f80f107682f414608003e81d00b803cff078835c1a00c905180bc01f4e0a4033819005e02e81600a004f026812408c00e0046b02d814609e04c825c06fc00ce06401840bc05c02c014009e04d024811806002000700225007902480e006e03501800bc05a0290044a01500a303c812407003701800bc011fc0f706b02d8146037e004c01840bc05802a814009a03801a8064011f40de06e036c1a40cafd07c83c41a00c905e82e016009903c01c2df164c13c09c00f0073f41e20bc05802b414608c94814006002000700300115809803601600aa03c01c00d406002d014808003200c0045a02a00e806801e00e006a0300148090028008d604302100ad5c08604200bb8010c0840305841e00ac04001c40d605001800b404800ce006a02000c205b02c015c0aa0500220080029e20e505c02d41520880147f83601ae0d206302580adfa0f807883701a80d006683041780b404601f00e804c,0x1aa91a20198a194118eb1895185917f6179f173c16e51682162c15d6158014f614a0144a138c134312fa128a124e11ea1187113010bf10280fb70f460ed50e990e430dc50d610d0b0c9a0c290bd30b620aca0a4c09e9093708e10816078b070d06c4062d05e4055a050e04b8046103a3030c02dd02ae027f01f4015d010700b10000) else (0x8003fc1e20e106e036c1b00a09402a00d003801a80b4052008fc07603001680b0056829013808c01e00b3f607f03efe02d010007d03a01b00b803c01c00d4048014ec06082ec1700b005682801180400165801c008003f81840b805702801269009904481a00b0050024811aac0d603b01840b0057027812402d4006002000fa04101c00d4060020a003000fa04101f00e0060020bb05a82c015a0aa05202300590006082d41600ad0548280081fe0f107403841600af0384001fe0fd07883a01820bc05781c0081dc0be05e02c015e0ad055029005c02cff07e83c41dc0e805802b40e1dc0de067832818c04e80030417c0b505802b41520a0a0030010007d02080e005a0208003c41d80cf05802bc0e14003f81f40e204101c00dc06a0209402a00d003801b80bc0520088a810804401200500180097003f81f40e206e034014009a030a0826007002000c8058028008fe04001fc0ec07102f013c08203e01e00e00414107f02000fe076037017807d0007083781b80d80307c83c41d80e105802a40e10107c83dc1b00d7063826412808800c7a03601aa0c404a01f40ba04dc0054020008203c01c00dc06002f0148090011920c6057829812c0870037f83b819e0c606082e8142092047022809db00c105c026412c08802c80e75419a0b505682a4110085ff07c830417c0b00548280081f009804001e40d005802b80e006e02000c80225c10e01900be4a31082e80755608c035813005e02c015c0aa04602280800320160045e02ac0f806b02000f207603401780b005702a811808b5504c02100b004401c00900320140040017801a807d03c81840b00550280110040014ef07603a01a00cf066832418808c0440130091ea0f306f03601ae0c602b7403841aa0d0064822010a048ec07083541a00cd0460214099aa0bc05c02d41640a401a5e02d41640a9052026410a034ec05d82c015a0a404600b3b01c20db068033c19a08c0266e03341780a004e8252000fd07d03b01b80b503e4001f20f607a035416a09903c5a026012a0920468053e41e00e905481c40dc06c02c01400920460180022000ff07083701b00cf0306a8324148094046022010b9a0c90520250110085cd06202901280880428013e41aa0b8050026411008500c5c41980c803601a00b80580280134092044,0x1a5819f41990190618e3184c17cf175e16fa1689161815b4155114ed14971419139c133912f0128c122811d1116010fc10a510340fd00f390ed50e8b0e350db70d540cbd0c670bdd0b7a0b240ac10a2a09fb09c90917086507da075006b906630600059d054704e4048e042b03e2038b032702de023a01e3018d014400ee008b0000)))) else (if page < 26 then (if page < 25 then (0x74238183981c806603264c31182d806d840bf60ae0175e82df8288045798b7a0a20115bc2d3827803d6f0b2609c00e5a62be8270039648afa09800c64c31182e8075bb8d8a0da02d6c706d016b631a741a8054d3e0d402a6c634e833809da7c19c04ed3c67506401234e19cc190048cee0c802476b07f01fbb583f00f9bb8d8fb18d3fb10d3ba78cefa70ceb930c4b928c47920c43888bf7880bf3840bd37e0ba3690afb5a010c0840030012000ff07c83c41d00d505c02dc0f14102800c004000e0060022fc1700b705a82cc1600a904a82200517c07e02000fa074030813408202d8003fc1e20ec06782c00e14f02800c004000e0060023841ae0be05b82bc13e01ef806002000fa079034016008203801a80c0033d80bb05a82c015a08c0160097841ae0be05b828013e08e00f6b82f81700b7059029806dae0d506082e016e0b50548266800c004001fc0820380178083fc1fa0f407882ec15a07cf106482e01520a60144b015807d02680f006002d01250018008003f810407802f0105f81fc08003f81e80ec05e017dd82dc1600af056829811c02ebe05d82c015e0ad053023805d29060020008203e01e00e3901680a80528288108035014fa02e016e0b505682a412e09404400d00517e08003f81c20dc068028010007f03c81d80dc05701f5e41fc08003f81d80dc05e01f7e030010007d03c81b00b804101a80c0041820be05c02d41600ad0548298080028be03f010007f03e81b00cc06402e010807802200f007002400a8003e41d00d806082e016e0b005382800f0040,0x11e7119b11691137110510d310a1106f103d100b0fd90fa70f820f500f2b0ef90ed40ea20e700e4b0e260e010de90dd10db90da10d890d710d590d410d290d110cf90ce10cc90c8a0c190bc20b450ad40a7d0a2609d0093908d60873081d07ba0756070006b7065305ef058b052804c5046e040b038102cf026b01e1016400980000) else (0x3841b60d806b83541a00a00305bc2be827813802100ceb033818e0980238062500a803400e006e030014801f7817c0a004f825811d4c06602100d805c02701100480140060025f01f80e106e835410007d03d01b0079ae0c905b829811c088043eb831814c09f044021c00d930b4e0ba051027807402200f6c035c19e0c906202200917e07f02000fe07d03b01b80cc06402f813c08403e011007002400ad806a83341920c60440122000ff07d03d81bc0bb05b81fbf41d80b505802b415208c0167e83841ba0ba04f02481154c06601b00b8050026811005bf808604201f3f810c08403f538210050027f107481a664112048af81c80d406603201080455d03901a80cc064021008a5607203501980c804201149c0e406a03301900840229281c80d406603201080451503901a80cc064021008ab205a01d007803801200551c0b403a00f007002400a99816807401e00e00480152b02d00e803c01c009002a4e05a01d00780380120054940b403a00f007002400a8a816807401e00e00480154d07501e80dc06c03581280554107501e80dc06c03581280552907301d80dc068033811804d7907301d80dc068033811804d4107301d80dc068033811804d2907201d00d806803281100494107201d00d806803281100492906d01e80bc05c02d81480957f06d01e80bc05c02d81480954104f017807c02000f805801d2f02800c004000e00600229a050018008001c00c0045e40a003001000380180088c814006002000700300117d02800c004000e0060022fa086023009802c00e004001e82086023009802c00e004001e52084022009002800c0040016f2084022009002800c004001682084022009002800c0040016ca15a413009200c004abe02481140120055922b48248025648114086042002800c004ad008a04200280095a0114086005001ba183c80e5c0c1d40e607201a80cc064e8470307503900d4064,0x15ee158b153f14f61492144913bf134112eb1295122f11d9110010aa10460fe30f8d0f290efa0ecb0e9c0e7a0e580e010daa0d530cfc0ca50c4e0bf70ba00b490af20a9b0a4409ed0989092508c1085d07f90795073106cd0669060505ae0557050004a9045203ee038a032602c2025e021201d301a10148010900ca00a5004c0000)) else (if page < 27 then (0x1e80bc05b82d414809401a7f03b81800b605802bc14c09e04701fc06e02ef607083601ae0d505d027813809604902280adec0e106d83601ae0d504b015bf41e80bb05c02dc16a0a401a7a03701b00d506482d410a054ec06e03541a00c906002300980409602b00fa06c01800b404801dec05e02ec1600af0568230059aa0c905682a4128088042ee02f016a0a004e8216500ad05282140d003801800a40117e07f02000fe07d03b01b807602ffc06602600e206d00c6803241600ad050023810b7c07e02000fe07d03a01980c805c02100f004401e00e00480157e0bc03f81f008003f81f40f207603701b40d003e01c5b02a012e08703f81d80d003801b80bc052019ae05401fc0dc06801c00dc06002f0148038011780b0056829011807d03681369c0ce03f81780a004f02300be000fd070836c1b00d70307703841a00cf06302e8138092047022809dc20df06782e81380920457602f01600ad04580b3841be07f02fe4023c09c04801753019807d03a81b00a004d02200f4019c80ac054029410e02d014cb815c07f01800bc05402600753819c07f028013c0940460074001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707303901c60e2070037c1bc0dc06d83681b20d706b03501a60d2066032c1940655f01f808003e81e40d805c01a80b7b81c20d7067832411c04ee106a832415a08604201f40e206dd506482d415a088042fc030417207801ceb832414c08e04380d8031d00d806b83401920880438123d017e0bc05d82e016a09401a7b03781ba0d806b835418c0c502b7703841ae0d0067831811c04ecc056027011a08a0427a03841b00d506202d413a054fe07c03981bc0d806b831816c09603b015b781ba0d806b835418c0c504b015bd01c20dc06c035c1aa0d0050027412e08d03001529c146070837c1ae0ce06481b80cc056028013c090042007001a9c0e106f835c19c06e028013c08c00ebc03e010007903a01a00ae038b50528218108029012f2035019808402d0148094044012005001a880d504281900a8048022810b841b80d806b834014009f0306e02f014009d04a0233f01f00e406e03601aa0c405a02500e8054bc03e017208003e81e40ec06801afe03e01c80d405e02e016a0a404a01d00697807c02000f207603a01a00337807c02000fa07903b01a006a029f407083701b00d706a834014009704a01800a93405a01f40f203c01a80b4052014a6037419807d036014009a044016ef035c17c0b7050027c11c01e,0x1cb11c5b1bc41b2d1aca1a671a041994193018cd1877182e17bd174c170316ad15e1152f14981401139e133a12e31259120311ba118b114f10d1107b10170fb30dbb0d4a0cf40c840c3b0bff0ba90b460ae30a730a1009c7096408da086a07c606fa067c061805cf054604e2047f043603ac033b02b1024d01dc014500d400630000) else (if page < 28 then (0x9b02d80fe07602080e006e02600b7883b81d00d005802bc15a0a605282380e002ef306e03601aa0c404a0153f41e20e807082c015a070b705a82bc15a0a904400a2dc16a0ad0548298110028d705b82bc14c088043811f1015a0a904a022010b0007e83d01d80dc05a82b40f96808403a011007803801a809002800c00400166c0b603f81e408203801b809802d64c19804c9402dc15e0a703400e0060029004660130042019fa07b03d01e60d20595f81fc08003f81d80dc05b01f56809402a011406801c00bc05a029010802ac9838010a0600117883241700a90520220051f20f106c03241880880246a02d00fa07903ae242df8288045c80a803e81b00d0065026812407003501800a79018a0b40540294144035014f6036c1a00cd06202300992805401a006a03001480980117c07e02000fe07d03981b0078035fe07e03ec1e40ea03d548224031d20c803881a4091bb81900ba02400e8039dc0c805f02c015408e02400bb401600a7050023010fdc0de06b834019e08702756804500a4014009ad008a00c80280130007083601aa0cd0500183f01ba0cd03e8176d383681900ba04f01238419e0b004f8230111c20d0058027c11c08c0446c633a8320091d20c805481a40912e05701b807c03001780a400fbc0d0067832819208e043813afc0fe03f81f40ec06e02f00fa3009801c009404001900b002000bae0c905b82bc110087f606f03601ae0c905b821c0ad5a011400a00300138a055026e770a7036819c06e02f014009e04d0237302d815c0a8053828805e029fa07703b01d60ca0554001c20d806b834017a0ba05002481140608003841b00d706782800c1aa0c905a8230110085012d3819c06e02f014009e027003df81fc08003f81f40dc05e01d80be8c0c90438158090047021009ff01ae0c9053023811008703e00daf80fc04001fc0fa06c02e00ec05b2805401a006a02d0148067841a00b0056827411c088,0x161c15ab151414be1468141213bc1366131d12b9122211b1118c111b10ec10a3103f0fb20f730f1d0ec70e8b0e590dc20d5f0d090ca50c340beb0bc90b8d0b410ade0a950a3f0a0009c1096a092e08e208990843081107d50771070e06aa063905f0058d054e052b04ab044803ff0374031d02c7026301f2018e011e00ad00560000) else (0x1fa0b0055029011808604200b3c414607902080e6520ae01f00c005e02a013003bf81f80fb05181fff81f80fb07903a80fe07dec05802a8118086042010407a02cf807a03001780b5054029013009401c00d2d813c09804b824810c084e805c02c01520a204400d005c02c0146501ec0e406603201380960420115301e20ed056817009a044018c001e20e806682c015a070ee05e82ec1600af055023805df80cc04001f40e806c02e014009a04401e0033841b00d706a83401740af04e024811e08a0307f83cc1bc0d706a832418c056eb06582c015e0a604700ba000ff07d03d81bc0af03f7c82c01520a60520220051f20b705802bc1520a404400a3d81e60de06b83541920c602b64a2d2828813a03a011007a000ff07b03b817c0ab04f027012408a03f59306a01535018a0540228016000fd07a03b01b80bb03e4001fa0f407883701760ad03e7402dc1600a90520220051ae0cf05b82a4110087ce064831410c05402766832418a08602a53819c06e035817809e04d02364012002400a00300124c0a603300d805c0270036b833c16e0a6047022010fd80bc05a82c015a0850167402c013007902080e4050018f606f035c1aa0c604b015bc41ae0cf057817c08fe20cf05f02bc14c02e9403c41d20c901c00c0052026004700300130021b260c80247e83d01760b705a82a4148034f106c03241880a9044012310148094046022010b4906703300fa05e02d814009e04d02301133815c06e02f014009e04601f00c005e026cc05e829411a08abd0593051027813802200f00725c0ae03580f806002f013003bfc1e20e106c033c1400608003c41d60d005801e40d2029a0813c09203001780800180088003841bc0d806a834017409e04902280c15a02500a805282280d003801b80c005200aff07e83ec13c09c049022bb419806d02600b6000f907883941a00b005681c3141680a8052828806a029f106d834019e0c6057823809d0007883ac1a00b005782b40e1d00d706803241880880244001fa0fa076035417807c,0x174116de16a2163e160215ac153c14b2145c13df136f130b12b4125111ba112310c0106a10130fbd0f5a0ef70e9e0e130dee0db20d5b0cf70ca10c580c0f0bd30b6f0b260acf0a790a2309c0096a092108d808670838081307b0075a0711068605fc05c0055a04f604a0043c03d8034d02c0026a022e01ca0174011100ad00570000))))) else (if page < 34 then (if page < 31 then (if page < 30 then (0x1e20d006682b414008e0444a015004101b80bc0520240047883b81d00cd05681c3cc1aa0bc05d82e016a09401a7883ac1780b005782b414802ced4703a4035c18e08703401400920440044001fe0fd07083601a00ba04e02140c1fa0d806a834818809402a7f83cc1c20d806b834812c0569802200e004802000c805802800c0040017e41e20ee07603401600708003f41e80ec06e036816a09e04902280f95a01920c7045013c08e00ac00200018009f20f1070835419a0a0030593060010003c01cce03701780a004f02300c004000e0060023f41e20ec07403841600708b035c16e05f02b00d802e0120037b03781ae0d5064825810e056f406e035c1aa0c404a0153fc1d60be05802bc15a08e01770828c0b34606002cd341f808003e81e80d805c01e50413805c02680f006a02000e8066d815007f03c81a007003701780a402c008a0040417a08003e81040700300104001fa0f4076037c1b80db03e6002000a004101e00e00600200070030011fc08003f81d80dc05e02080f807803801800825204f02680c004000e0060023f41b40bd056827812408af105e828c07bfc0c004001fc0ec06e02f010407c0380180083fc1600a304700ba980cc03601700a004d02200168c092009b5051826012a015bd056028c08203dfd07883841b009d0307602f015a0aa05200b3241700a905181e005146040b805181025006801c00d405a0290130023501920c50518116680b403e81d007003501680a40292805400e006a02d01480980119806c02e014009a044018008001c00c0046b833818e0a3023f8028c0d0040e106e81f40bbfc0f005f02c014602e9402d015007401e00e006002a0120050013f81f40f6064024811c08402200f007002400a003eb032018e0a3024ff03f41f00e106f03601a00c005002000c1fe0fd07083701b00cf03058028c0f204101cff030017e0bd057027807d4104f01fc09e03e010007c02c00ef1051810407e01f,0x164d15f71593154a14e71484146c13fb137d132712c4123a11e41159110010d1107b103c0fb20f5c0eeb0e880e320dcf0dad0d8b0d270cb60c2c0bbb0b570acd0a3609d2097c094d08b6087a081607f407b8077c073306ea06a1068c066a060605ca055904f5046b042f040003d1038802fe025b021f0195013f010300ad003c0000) else (0x3e014408604201e36819c0cc0658228095d40da066032c11404aea06d033819608a0257503381980cb045012bc81b40d606a034c125e40da06b034c124052f206d03501a60920296d03581a80d3049014bc81ac0d406982480a5e40ea0730390145440920450218109d40da067033019608ae606b033818e0860237303381900c7043011b901980c806282100897c07e02000fe07d03a01ac07802de806b83541a00cf064828812408a042ca015006801c00bc052007f406e035c1aa0cd05a82140a979028013c05e0290100030011580a803601a007803801680a404800c00474035c1aa0d0064828812408a0428123a01ae0d5068032411008502464d06b015bc41bc0c8057821c0ac04e0245f81fc08003f81f40d605e01f00bf11836817407f03e81ec085aa0cd05a82a414408a042da705402880b403a014008803daa0cd0520250110085f107703a01a00b003e81b405b7c07e02000fa07a03a017005b2e05682ac0dc03e01800bc04c00ebf03f80fe07d03c819c0bc03e017ed835c1a00cf063023809c04bf1074033415a07f03780bfb01aa0d0066832811804cee06b834019e0ca047013abe022e580ac03e80c005a02a01200328812608a02d00e803c01c9904480a2800c002080f80700350168083f01800bd05602ac13803c8c83300d806b028013c09a04400650410007103701b00d005001878833c17c0b705782a405d2805401a0082037014801e480b5054819006802801280880094106601700a004f026811c088030010003001126042019806c028013808800dfc0e406f032013c084022009002800c004ec05e02ec15e0ad05200b25c0ae03f81ec0ee030017809800fec0be05e82ec1700b704b00da1810800bf807483981c80c80546ee2be836814409e04e024811405a01100780380120055bc2be836c03c01cc9457d05d028807402200f0073d20f1f683f7c41b00c906302a4110048,0x15da159e1555150c14c3147a143113e8139f1356130d12d11295124c120311ba117111001083102c0fc90f650edb0e5e0dfb0dd60d730d020ca90c530bed0ba40b410add0a6c09fb0998094208ec0896087e081a07c407a2073e06e80677061305bd056604f5045d03f90370031a02a90246022401db012700e80082006c00560000)) else (if page < 32 then (0x3b81ce0de06b834019e08e0276701c80d40660320138084006002593054028805129028013406002d0100038011fe0f105b82c013008e01700a404e018003ea02140a800686042004fd81bc0d806b824c0add80dc06a833419208c0265040a0030010002c011fa0f507503981aa0a29602b00d603c01800b404800cbe05b82c015e0aa047021c05d580a803601a008203801a80b405200c0047202d01500a5051021006a0059804380600090007f83f41e20ed07303701aa0bc051021c0f9d40ce066032c11404f026f602c015a0a404580b2000ff07d03b81ae0be03f7e83c41da0c0043021010004d01c00d4052020c005602000d804d02080e006a02d014808300100050026810407003501800b404000e00475036819c0cb04501ac09f800ac04001b008203801a80b405202000666021c098004c004001e409204101c00dc05e0290120083fc1bc0d806b832416e08702b6002a010006802080e006a02d0148080011a808702a0013fc1e20e1068033c18c0870277e83cc1b80d806b8354128054ad20cc0490132b48350124054c605782a412c088043fe83c81e20ed073028bd81bc0d706a829c12c08702b6ee2be82880b404201d008803c01c8003fc1e40f107403981c80ad05101c3f41ea0ea07302d4145d00d806b83541920a20508248114048e406a033018a055002fc83dc1de0ea07202dc145aa0c90520288128092046022810bfe0f207883bc1c80a2ff07b83a81c80b705175036819c0cb045016c09ffe0fd07d83981c80a2ff07d83981c80db0516d03381980cb045013c09bd40da066032c11405b026eee2c98288084022b2a0a2021008b981ac0ce063826010c018c90510248114089cec64d021674325810b3919240859d8c960c002101033a192418004202064d0600108081d00b805802a414c0a40510248115520a20490228113fa0fb07303901960a204f027012408a,0x15aa154714d714a5144113b713881366131d12c7127d123411d0116d10e3108010510fb90f630f1a0ec30e2c0da20d0b0cb50c2b0bfc0b720b0f0a850a5609f30990095e092c08e3089a083707c4074606fd0680063705e10571052804df0489044003f703a1034b030c02da02840248022301fe01d9019a015b012900b9007d0000) else (if page < 33 then (0x2a010a019004e002fc16c0ae055827807dd00d706683241100850246ef03901a80cc064de810406b9e0c905782b4140088042f402dc15a0a90440214051fa0ec06d02b415209e04280b38115f414405a02100e804401e00e6c632583200900428003f41e40f107703a01cc0d0058028a500d405b02a010a06802a0104053d40ce066032c19008a0268122000ff07083701ae0c90307f83f41e20ec07083541920b005101f00e15008602300e0060029013009002c00e004001ffc1e20e807082bc0e1b00d406803301920c6044021009180084040011008203c01c00c004802000a0030010005ee07582c015e0ad053023805dca0d806a83401920a90440122580ac03e813406a0300168093e81e60be05e02ec16e0aac005a02000e804101c00d405a0290100053e01d00c005a02c01520a404c0220070028e0607203501980c9c0c1c807203501980c90c084011c30210087b10ba20c8024010b2615f41b60ba05100e804401e00e74035419208f044021c0914e06701c80dc06603201780a004f026811807401c002f4035419e0c9044021c091d20c905401e40d32906a832418a0840120050018008002e40210090004e807302c015c0a9052022010a028003cb015807d026810406a02d0124001fe0fd07883ac1d0070ee05d82c015e0a604700bbfc1dc0e1068031813008702700626c0b603b00f807603801b80d404dfe0f107783b41520a404c02140500188003fc1c20dc06b83540c141056829410a06801c00c0052008ce06601b80d806b028013c09a04602200380195008401400135010805400270028810806000251026012408a043006000d4408a04302100b403a00f0072c983681740a204f0270084022c9859305d028813c09c0117f02100fc004980420060009fa0f107703b01c20b00387602f015a0a904280b3001000500268104070035016808001c008ec06e03341920850264a0150098034010406e018003c001fe0fa07983781ae0be03f7903981c80cb05802bc14c0a204700bbb817c0af056829811c02e,0x1756172716d1167b163c161915c3156d150a1497145813da1369130612af1225118e114510d510240fc10f5e0efa0ea40e1a0d900d510d050ce30cc10c820c0f0bb90b070ab10a7509f709c8094b08e70890083a07ca075906dc06850614057d054e051f04e3048d042a03c4036b033c030d02b7026e01e4019b013700d300560000) else (0x5401a00a004f01c00dc06002f0148080018008bf03f810007f03c817809e04b02080dc01fd80bc056829014202cff07083681a00af056829813c08e044021c05dfe0bb05782b414c08e0177f83b81760af056823805dfc0f8073035817c0b805b829812c07601b7f030010007f03b017809e04101c00bc041f40f607a03cc1a40b705ae2505d00eb1182e816c03a01b6e833015808d0438033f41e20ed06a0314109e20d8068032418c08803c81a4053fa0fb07303901760a2f107483241800a704001fc08203801780a4040008ac05401040634105401a00700300148098011dc0be05d82bc15a08e0177f035816c07903bff03580f207701be703300c2051e006703300c0051ddc013ff07e83c41ce0c905802880e1e20ef03f81bf0417e0b603f80ffd81b00d7069032412c08702b6a83401920c605402200f2069014fe83ec1e609e04e021eb4828812408604250410804401a80b40480190040017681760ac04f027010e02c0024a418008003f810407002f0105001ae0c906002a011008704001fc07003001400835c1920af054022010e03601453821c052027a704380d805c027fe067030010007f03b01c40bc050027811808203e01c00c3f819c08003f81d80bc050027811808202fa083380fe05e028013c08c02ffd078832415207f037813ecc14408a0430213a01700a9044021810803601700a25c0ae01f00c005e02a013001efc0fe07782000fe057027810406fae0c9053025811c088043f883601a00c906202200f2069014ca01fa0f106d035815009e04281a00ac03801a80c00520088003fc1e20ec06802bc0e14006002000fe04101d80e006a0308003fc1f40ee06f02dc0fd58072035019006e02c014809c00c004fd07883a01c20ad0387403601ae0d006482200d2047bf03f810007f03c81b80bc04101bfe83c41b40ad054827810a02ce807083541920880428122d0150074034010407003501800b40520140047f82fc08203ffd07882f015a0a404600b2000ff07d03c41c80de06b82f814407eff07e83dc1e20e406b83401600a203874035c1a00c904402140d2045,0x1817178016f516ac161515bf156914df145513ff13da139b135213091299125011ac117d111910c31087104b101c0fe00fc80f650f360efa0e970e270dde0d9f0d2e0ccb0c670bc20b5f0b300af40a3609ac094808f208b6084607e20771071b06ab05ec0595052404cd0450040703a4033302d0027a01e301b4015e00e000630000)))) else (if page < 36 then (if page < 35 then (0x7e03b01800b405802b414809c046010406a02cfc07683301920c506002140fa07903a01540a004d02080d7f018008003e81d00d805c02080f8078038fc06603000fa07903a01c40b805002681100820350187e033018007d03c81d00d805c028013408804101a80c3fc1f60e607202ec145f80ec06e83001680b0056829011804101a80b30016c08003f81f40f204101c00dc06a02600b5001fa0f106002b41500a404602000d004101c00d40600290100023f41d80da05d82c015e0ad04f024811808a0166002a00fe0790340104070037014808000f6c08603f81d808c04101c00dc04c016007002000f800b603f81e408203801b80c004c02000b6c035c19e0c905802bc1400880428123d81e40ee07503a01c80c6053028b9c1bc0d806b831816e09602b78839c1b00d70648220091fa0f106c03241800b4054028811808804302101000680240104070020002d102781380860420018009fa0c005a02c01500a2049023010c08404001a007002c0100013f41d40e607203701b00d706a8288128054ae04f027010e0840170012000ff07d03c81e20e406b82f814407ea003000fe07902080e006e0300106702000fe07103601a00bc050027811806000efe07e83841b00d7068033c1800a00400182a010806802200e006a0300148050018008002ec03581a00ce064831011008602b012000f6c0a803b01a007c03801b80bc05201600461105d00ead814409e04e024811408401b0012d8150076034010407003701780a402c008d806803241680a8052828811008402400d4052005fd07603981c80d505e02bc15a0ab0510278138092045021c0f964c1ac09c02b4a015006801c00c0047d80dc068022c10c08402650018007f03c810407002f01050018007d03c810407002d0106b0338198056028d3019806b02e013c09a02db7057829c10c06802300e006002900b003800fec0e106c035c19e0c904b015bf41e40f1072034015e0a203c81a4053fa0f106802c00fe06f034de419c0a803401780a004f02500e0060029007002000f9c0a803f81a00bc050027812807002f014803800ffa0f106d03381920bb056829014009e04602170010007f02801040700300178080018008003e703301580510166a0338198054028dc02dc15e0a905202200513605b01d807c03801b80a4032007f1067832415e0a00460223f41e20e1066832410a04cfd07602d41600ad04280b29a0ce05401a00bc05002781280700300148038010007ee05f02bc1540a60177f02fc08203f8003f41f40f107303701780a203e01d6800fd07d03c41c20d506002f016c0b504001040700360107f83c416e0b0057823810e02ef106802bc14008c044021ec983681760b40510278138034,0x1f071e701db21d281c771bc61b7d1ae61a4f197618df185517b1172716aa163a15d71581148f1439136e12e4128e1210119f1108107e0fe70f5d0ed30eae0e3e0db40d100c450c130bc90b730b0f0aab0a6f0a180981091e08a1084b079906f5065e05c7058b054f04f90488043203dc038602d4028b025c01de011f00bc00660000) else (0x1ac09c04382100ac004cc05401b00d005c0280134070030014808001c008002ff030010007f03b015c09e04101c00bc0410007883b81a00b003e81b409bf20f107083601aa0c905002541100600247983541780bb05a8290128034a603300fa05b028013c09a0440067083601ae0d5068028013a06002fe4831815e096043809e9c0e106f835c19c07f028013c08c02fa003f81800b405702000fa04101c00c0041b00d7069032416e09604381dc0b34107e03841ba0d504e021810808003f81d00cc06401e008003c014bf03f81e20ef05782000fe07d03b01d40da03ecc06002000fa05c028013408804101c00b4041800a804001f40f206802080e006a0290100017fc1f40f306b83541a40b505978827813808604200a4013fc0f706b81e40efac0c0054029410007d03401580700350100023c41ca0d8064822010a0488003fc1f40f6078837817c0af8003fc1fc0fd07e03ec1f40f707b03d01e00ef07703b01d60ea074839c1cc0e407183881c00df06e036c1b40d906b83501a60d2066032c19407883a41780b005682a811802cbe03f01980ac05402000fa07402e0104051b60d806b835419a0c404a0152a014a08501a8097b81760b0057829814202efc067033010007d03a01b00d605c028013c09a046022003bf01e20ed06002b410007d03c81d00b804d022010406a020d006703241760b005682ac14009e042fb83a81cc0e406b82dc1453605b01fc0ec072035019008404101c00dc05202700b002800c004a603300d805c026810c019800b403e81e408203801a80c004802000a7083701b00d706a834018e0c405002500c0054d604e02140ac006da0560278138085016001b601aa0d206202500fa07903a8167001500a503e81e409204101a80a4040008ae05401b80d003e01c00c005e029003fb03d01cc0e406902ec15e0ab0515a02a00fa07403400e006a02d0148050011f80a804001f40f206802e013407003501680a40114107e035019c0cc06001fc0f2054023010406a0300100038011f80cc06002000fa07402e013408804101c00b7c41d20e106e03601ae0d005a82c015a0a4050023010a0600167e030010007d03c81d00b804d02080e005a020be830010004101f00f0071f80f806703000fe07d03c81d00d806802e013c08203c01c00c004e007c005a02a0100074034010407003501680a4029f80ec06002d01600ad052027011807d02080b3c41d20e106e03601ae0d0056829014009c04602140c002cec070837c1b40d705802b414809c049023011402c9403d81dc0bb05b82bc15009603400e006c030014801e520fc07c03000fe07d03c81d00d005c02080f00717907e033818008604001fc0fa07402e014009e04602080f007002d00b003800f2907e03e018007f03e81e40e806802e010407002dfc05602000fa07402e01340820300168093e018008003f81e40e806802080f0070037fc06602000fa07402e014009a04402080b6000ff07f03f41f80fb07d03e01ee0f607803bc1dc0ec07583a81d20e407183881c00dc06d83681a80cc06583280f107683381980bc05802bc15a0a4047823011404f02680b35019c08502a003f38150085014003ea010c06802300e0060029013005801c007,0x24a9246023af232522c1223721d4216320f320aa202c1fa11f311e581dc01d291c921c2f1bd91b9d1b061ab01a4c18201795173216f616a015e2152414a71451137813211297120011c4116e10fe10740ff70f870efd0e590d8d0cf60c2b0b940b3d0a5809c1092a086c07c807160671057104cc044203b8032e010200c6008a0000)) else (if page < 37 then (0x1930c460c802d012008403abe04001f80f107403741a00b005682000fa07402e0134079b00d703f81800be05902a013c09003a00f00700300120057083781b00d506682800c13405a01f40f204101a80a4048014a605041c20d806a83401980a003f81800be05002781340880300100030011cc0ce064031c10c04f003e002d810007d03b010407c03801b80d404c016fe06703000fe07903b01c40bc04f02301040700370186a03200f20590240067c41b80d0066831015a08c0264b01f80f807083601aa0c805a02a414a09404281d00a8048020f88320152085024010407a035f107603a019e0b005781c3c419a0ad0500238111fe0fd07883b01aa0bc04f027012408a03e5f81fc0f105b82c015e0aa053023810007f03b017805de60d705f02e016e0a604b00dbfc1e20d7068032010e04e02464c2be82bc15a0ab051027813803a0110078039800a804001f40d004101c00b4052020002e9c2e88320090042c0040014009a04101c00d405a02000b801ff01d80c806002d015209c046021409002cfc07603001680ad054827011808503e80d4059fe0fd07d03c41ae0be05781fbf41d80da06402a413c08502400b3f41e20ed064030010004801c00d4052020be03f01e20ed05682000fa07402e00f3f41d80d5068032010a04c0247e03c41c20d506481f001a00594032418c0af054025810e06801c00c0052008e106f03601ae0d5068031814009604a81800ad4006002000fa04101d80e006fd00b005682a414c0880348097e018008003f81f40f206802080e006e035f806002000fa07903b01a008203801a80c0041ea0ea07303901aa0b50516b03001680a804e021c10807d03c81a00ac0410148082020f107483841800b6057829813c08e02080dc05de20e106c03581aa0d0067028013a06002b7f03841be0da06b033813c07ffe07d03d81980c804202080fc04401c009002b4a029002da02100fa079022010406a02900a003000be20ee07403401600af056829811c08d03800bbc41de0df06002bc10007f03b017808203e01e00e3f81dc0c005b02c015e0a604f02380820370175341fc0c005402000fe07d03b01a00c805e021010407c038014808802400a0047f030010007f03d01d80bc04101f00f0071fc0f806002000fe07d03c81d80da06802f015c08203e01c4a01500a503400e00600290040017f81800bf05d02d813c07f020c001fe0f107703681a00cc06002d81500a6051027813808e043821010007d03b01a00b804402080e00520160027f83c41dc0bb057829811c02efe07c033018008003f81f40f207603a01b80d005c028013408804101c00dc019c20d505a82b414009d0466b03500f205900cd041fc0cc05402000fe07d03b01d40dc06802f014009a03801800a4018005a683f810007f03d01d80bc03ebf83300d805c028013408800cbf03f810007f03e81e40e406402f010807c02f01100480140060025a02a00e806801e00e006a030014805000b7c07e02000fe07d03a016c09a03c,0x222521cc210d204f1ff91f881e951e3f1da81cf71cae1c4b1b7f1b1c1ac61a7d19f3194118de187b17e117571718168e1604156d150a149a14101392132f12cc1234119d113910d6104c0fb50f5f0eae0e090d7f0d1c0c860c630bd90b420a9e0a070907087d07bf074e06eb05830520042103cb038f029c023801d400fb00710000) else (if page < 38 then (0xb260f1070835415a0850267883841aa0d006682b41180850266c035c1800790308167fc1cc0e4070835c1aa0c906302c015e0ad053028811c0560177e83a81cc0e106c03541a40c40510153c41da0c0056826010007902e00d406002000c7003601ae0c003c81675c1920a904c023810e03600c7c03a01aa0c906002c01520a404c023011008501c00a3801b00d706002a00f20599404601920c605782a013008703400e006002901000640100058c026012e08701c009404001900400163009804b821c07002000c8050011fe0fd07d03c41ae0b705781fb7715f414407d02d010808203d01d008803de20d506803341940ad04601335c192098044021c06c02e00c4a01ae0c9054023810e07903400bc05202700c00230010007f028013c08203801800bc04000c0047f83c41ae0c904c023809c018f306e03601ae0d505a82500a9ec0be05c82dc16a0a604b00db541920c0054026011808504001a007002d0128080031dc0be05d82b413008e0170063b817c0b0053026011c02e00c5402180d004602080dc052019007001e640f2059f805402000fe07d03c81a007003701a80c0052008002ec506d01fc0fa07b03301900b5740afa0a204f0270045fc0df05402000fe079034013c06e02f0148023841b80d806b833c140060be03f010007d03c817009a035016ff83841b00d506682800c14806401a00a004f024811000fe20cf05d82c015e0a604700bbe01980c005b02000fe07d03c81a00b8050026811008203801b80c004c016bc05302800f8066030010007d03c81d80d005c028013408804101f00e00197e07f02000fe07a03b013c07df80f107083741aa0c005a02c015a0a404602000fa07902681100820350160082820fc04001f40f407403600f38181f40e406d0330137e019c0c806002e410007f03e81e40d005e028013c09204602201040700350070023841b00d505002040f206002b0107b01c20d5066823010a04cda067028813c09c04381380090007083701b00d7030017ef014c0a003e01980c004001fc0fa07903881a00a004d02201040700370185f02ec1600af053023805c02b9602b00fa04d02080c005a024e106c035c1aa0d005c82dc14009f04b025410e06002b5f02f00fc07c02000fe07d03c81d00d8068032010807803801100780380120054a01f80f807883b41c20d806b83381800be05b82bc15a0a8050027813809204501fc0fa07903a01a00c004f02080e006a02e014802000fe40f107683a81cc0ad0515041fc0f106002d81600af054027811c08404001fc0f4076034010407003701700a4011b40b505802bc15a0a404f027012408c04500b2ec16a0b005782b414808c0167a02f01760b505802b414809404600d0059e80bc05d82d41560a404a00d2980cc036016c0a004d02200b40194106a832015a0a804a0230110085034014009203801800a4010007c005a01f40f204502080e006a03001000170015008003f81a008203801780a4040007e040c805d012007401c,0x221421bb214b210220371fba1f231eda1e771dc61d701ca41c261bb51b521ac51a6219ff195a18c3186017fd179a16e91686162315a6158414d3146d1421138a133412c3126d120911a610b40fc10f5d0e5e0dfa0dae0ca20c320bdc0b790b220a2f09cc096808b707b7060105ab049103fa0397030d02aa0239016000d6004c0000) else (0xfd07603981c20df06d03601ae0d506803241880bb05802b414409e04902301140880428150091f80f106c035c1aa0c906002a010c0790340164091d80e807283541880b5056f0835c1a00c9045813bf81e20c005b02c01500a2045821805df40f306b835416e0b5ec05a82c015a08b0167f03b81800b605782b414c09e04982380fe02efa079835c1aa0d206002d41640ad054026012803801a7083601ae0cf064824c0adf40f1075836819c0cc06002b411408604202000fe0380180080018008f107383601ae0d00648310091f40f1075832815e0adf107283601aa0d00648220091fc0fc07d836817407f03ed0419c07f02e814009e04d02300c004000e0045382820ce03f81740a004f02681180600200070022000ff07d03d81bc0bb03f00ff000fa079027813408203801800b404000e0046d02d014409e04e024811408601a001a820fc07603001680b0056827011808503e81a008203801800b005200894813c09a030016808001c008e106a834019a0ca06202300994807203501980c804201a00b004a0220027883a41aa0ce06483001680ac054028813008a04281f40f204101c00d0052019003fe03841aa0d0066830010a08003e81e40e805c02080e005a020fc07c03901b80d806a831016809403e81e40a980080027813408203801a80b404000e0044641f80f806702000fe07d03c81d00d806802e014009e04600c803a520fc07c033810007f03e81e40e806802e013c09a046018008003200e0045041e20e906482600700300148080032014004001f000fa079028013408203801800b404000e0047e03b01aa0c005a02c015a09504281f408202cfc067030010007f03e81e40b804f026811808203801a80c004000e0047603841aa0d0054023010a04c0147f83c41760af056823805de20d806b83541800a804301e40b204800c7e03b01aa0c005a02c015a0a804a82140fa074034010407003501480238183f01f00f107483981c80ce064830015e0ad054028810a08003f81f40f206802e013c09a04101a80a400f800a804001fc0d004101e00e005e029003f7c1c20d7fc07883b01d00d006702c015a0a404602000fe07d03a01c00b804f026811808203801800b004000e00470307e03c41d80ea07483981c80ce06483001600ad054026010a07f03c81d00d406802e00b0030007b260f106482b410a07d02e8156000ff07e03cc1e20ee070835c1a80cc064830015e0a804e02600f20680300170040018003f883901c20d806b83001500a204c021810006802b011807002f010006001ddacb2612907883541a00c004282000a004101c00c005a0200070022c983f41e20d5068033410a04c,0x1e641d311c8d1c371bee1b711b281adf1a4819971941185c17f917b0174d16f7165f15ba155614bf1442135c12f81295120b10ff10340f9d0f130e3a0d470ca20c0b0b740a8f0a1f09c9093f085a06fd06730650050303c0035a0233014100660000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2480 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (8407+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 8407 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 8407 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 8407 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 8407 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 8407 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 8407 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 8407 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 8407 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 8407 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 8407 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 8407 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 8407 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 8407 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 8407 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 8407 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 8407 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 8407 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 8407 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 8407 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 8407 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 8407 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 8407 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 8407 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 8407 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 8407 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 8407 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 8407 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 8407 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 8407 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 8407 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 8407 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 8407 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 8407 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 8407 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 8407 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 8407 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 8407 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val) < 8407 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 48, refAt (2432+i.val) < 8407 ∧ rawSeed (2432+i.val) = rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2480) : refAt (i) < 8407 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_19 : i < 1216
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
    · by_cases hp9_14 : i < 896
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
          · by_cases hp12_13 : i < 832
            · have h := seedPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := seedPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
      · by_cases hp14_16 : i < 1024
        · by_cases hp14_15 : i < 960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
        · by_cases hp16_17 : i < 1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases hp17_18 : i < 1152
            · have h := seedPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := seedPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
  · by_cases hp19_29 : i < 1856
    · by_cases hp19_24 : i < 1536
      · by_cases hp19_21 : i < 1344
        · by_cases hp19_20 : i < 1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
        · by_cases hp21_22 : i < 1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · by_cases hp22_23 : i < 1472
            · have h := seedPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := seedPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
      · by_cases hp24_26 : i < 1664
        · by_cases hp24_25 : i < 1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases hp26_27 : i < 1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · by_cases hp27_28 : i < 1792
            · have h := seedPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := seedPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
    · by_cases hp29_34 : i < 2176
      · by_cases hp29_31 : i < 1984
        · by_cases hp29_30 : i < 1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases hp31_32 : i < 2048
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases hp32_33 : i < 2112
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
      · by_cases hp34_36 : i < 2304
        · by_cases hp34_35 : i < 2240
          · have h := seedPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · have h := seedPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
        · by_cases hp36_37 : i < 2368
          · have h := seedPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases hp37_38 : i < 2432
            · have h := seedPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := seedPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8407, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2480) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8407, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2480
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x903044781c440d720cdd0781829c40c62052b04cc82674178e0e1705318409c0d36115f08508439421260aa905b28151c0a12050107f583f5c1f7206bd066d8121c0cfe06890345843c40c96068f027d8199c0e061127033d8198c26ae032b035283ae41dba135501f68191402220119044b8180c0c1a06650335819dc22b606b50339848a40c750711848182b5411ee10388380c25b412e60711072184cca0c0b0a0909ac840ec0df20a99010f80884044610950302826640e820a2f050484d640e820b67066d826fc13820cdd09a18279c12e2096f056a82a6411ee08e306078390c090e0aeb05138455c05de115902978157c0a8e10f1038084d5c070a125e88acc067c15d60903066e8279c136a09ad082383c3c1fe6104908c484d4c0b16018b044582234226e115a88abc25c412de01210610804640e02059d01f0444de112e08e3016380afc16fe0215008b8417e00320ca68607c282426b2096d04b984d24144e071102948161c098d0a27866d8279c136a09ad054c821f415aa08f704718240c20bd0741866e8279c12e2096d04d6826fc15aa08e3054c82ba401f6046703a08120c0afe03cb01e884144144e0009027b814bc0a5211a3057541d06135a09bf066e82b5415d200fb02338279c136a097104b682a64181e074101e88161c0e2106058504840ec0df20a9901118425419ba09e709ac81bc4136a097104b682704135a09bf043e82b5411ee08e308af8428415861093055482d94090e048305758240c0e82060505d08336c2686105f874f83dac26aa070709ab84544022212db00968445c1116115a874fc240c13ce0973056a815e4268e135305868360e1136132085d0c18b420c90605857582a6404461095066e8279c15aa08f70504814bc09de04e102ac815541b060e17053183dac0b160605066d84d0c269e13550525839c40a1d060585758240c19ba105f077682c341ce2033f044d84d541d360605044580afc22b6005f064d41d0612060cdd054c821f415aa08f7047182ba4181e00fb008f8119c025603cf074f84c84000a0dd08256c2824207606f9054c83da4134209a70256829c40c62052b04cc826741c2e04fb08af83faa095b0a09081d81be41ed2134d03a082e8415d6090304d5826cc153211dd056a823dc11c60cdd025682b4c2073010108998049c18361321001b83746112e115a85d0c269c13420e430519c14a409f904ad8504840ec0df20f69056a8238c17420dd10256828be0906057f09ad412b61412103b037c8266416ce0cdb07b4826ec137a0cdd09a18263c269a074104d98268c134e09a1054c8088c15aa1137027e813ec0abe0e4302568173c0a8e1039028683dac21e205f70517828cc26a2072c889bc2824207606f9066d83da4137609bd066e84d0c13ce134d03a082694134609a704d082a6404460ad50297814a415d61039089b8121c095a051102a38154c21e205c1053181cb40b3a11c709a783daa226f09a704d084d2421171235027c437461412103b037c833741ed209ab04d982a6423ba134d03a0826f4134a09a704dd82684043e0221011182b5411ee08e308af8428421260aa9024182bac1ba20cdb09a1840e41ed605cf09a784d5409f600fb0399814bc023e0111098e804b4222e089908ad8001423cd103987b481d04137a0aeb07ce8279c135609b308ee82b5411ee057909a384d2c0b8a0b0d0445843341842011508ad83b0e02520da886e8c268c134e062d077683eca1b0709e7066e82b5411ee0a0908e38298c16ae0559066d8267c113a131c85d0c279c1412103b037c83374135609a704dd8268415aa0a99047b8238c0e5e00fb008f8119c1742099306e88120c09fa04f905138360a1ba3099304d5826ec19ba0ad50397803ec08ce09a304d382684153208f706078360c09fa04fb02568178c147e050c86c1c337415aa052f02948301c1ab20aea85d0c26ac13760a09081d81be419ba0ad50397803ec08ce09e704d982a6423ba134d03a08087c044208f704718428421260aa902438120c1ba20aeb048182e841ab20891061b8225c1ae7115b068dc0014244d0ba183a08240c058e01b9066e82b540e5e00fb04d18269c13421047078783fcc20920c07015e814bc040604fb02f183bb4147e0cdb07f882dfc0a8e0899061b81c86030601ae837cc259c1741043b898b807a4006612f3050484bec1da212cb09ae829c41d5a0631029583554116a099104ca82664133a09d105e38409c08760933037881c2c0df2135903908477406020d7302ed8346c268a070b0180824cc0df211dd037e83f1c0bb608f704b88457c1b060ec308ad82224006e03670043804940242011f08a88308402320103054a81c0407c2061306bf816b4000e1039025743b0e0bb6070b037c823dc12660897084583ee4226e061304818223c08c20ec28845c225c09ae0fc1053d80cac1c860aeb04818223c193f0c9f058a83bbe00620e7f8435802221b070933037c847740e1608f704b8844cc24ae012300928456c1eb600890380821ac00da003101f180cac0b2e1156868dc1c2c0df208f704b8824cc0b06045d09a980f440c260d1b0530844ca1ae70ae908ae83f1c22b1043b8295839fc08760ad507b482a6419b60ad304d08269c23ba0301027d83f1c0bb60ae8821dc150422be052b050482164126a107f08eb81214174209c506ec812cc21c6050902808141c1dde0a7b027f84bdc065205dd02ba810ec0f3a0ee3040281ecc1ae607dd044b823c4266a0d82821dc41fc0a56063105048437c2306043b018081fac211607c2821dc437c089a093504e2841fc235a0615022c827c413de011f009180494052e1323001880224010e0d0b08db800d401ae043b03ed446b620fe0935098d846dc235a1338898dc437c20fe132f099182fb22307118303ca81e8c0f3207ab098d80c0426510e7f88af814ac1412058309af82b541ed20a99066d82684134e11dd0180813ec0bb605d907f581cbc22ba0c0f07e38456c1cfe128301d081cb226bf0935024284d7c1389) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2c7014b806e41f8e060304bb81cec0e1e0a090481830dc0c0a060d0248810e40c66055b05e38409c13a209d302a3815040a760825035a843341b19043984bb828241a16044d02b9817e414420a2902f1813ec09aa043908cc827440d69043984d78274c07fa0d07021c41ad612ee09e7050484664239609c48306c13dc144605ff82ff84caa0c0b00fb01848279c0a5e12b100c4c0624056d060384bb8282425fa081a8256c4c5c03d2069100f081a540066066f0979828241e0a0683032c84c3c25f6069f076881a5c0cf212cb0326810ec051a0291014180a1c207606bf035981abc0d5606f9056a82a6411c608f7011181aa4095a087d04b9826b412e209b509ac81a1c0cba0605033081bf40e02) (ReplayFast.packedGroup 0 0x873))))
def a0 : List (Nat × Nat) := [(196,0x2f80fc04001f40e805c026811407800d), (540,0xa083f01e20e907083601ae0d5064030016e0b405782b41500a6052028813009404282000fa07903a01a00c0054027812008203801b00d406403001700a404e02000c8038010007), (541,0x7883601ae0d5064830015008603c81a00b2048), (598,0x3c41b00d706a83241800a804301e40b2048), (767,0xfc07a83a41c80dc06c03541880b404a01f40f2054), (769,0x7883841aa0c80568214098048), (858,0x7883b81d20e106e03681b00d705782b414c0a404f027012408a042818005c02c), (892,0x3a01c20d5068032410a048), (896,0x7083541a00c904582180a804c), (904,0x6002b014409e04e021810807d03c813c09a03801680a4040008), (912,0x29c0ce02f01740a004f026811801c00d), (1303,0x3c41d00e506a832416a0ad), (1305,0x7083601aa0d20668310128054), (1488,0x3fc1e20e106e035c192060), (1615,0x150098034014007003001480800320140070030010007), (1677,0x2d010807d03c81100820350148064018005), (1721,0x2d014409e04e021810807d03c81100820350148064018006), (1729,0xc003e81e40a004f026810407003001780b4040008), (1768,0x510278138086042013c01e004), (1855,0x12805401a0070030014805c010007), (1871,0xfa07883ac1800b5056822c10c08403e81e409e04d01c00c0040008), (1889,0xa082b80dc03e01800bc052007), (1911,0x12808c02a013006801c00c005202000c8050010007), (2095,0x14104f017807c02000f806401c007), (2117,0x3a81cc0e406c03541a40c405a8288128054), (2203,0xa083f013c08003f81f40e806c03301900b804f021010404401c00c8048014007)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82503cf8088c19ae109504118180c043e0221043e8200411ee08e303868203c0efe07df007d8047c024a0127016380d7c0306088f011d800d41ebe0e9d00558372c057a0ccf002f802640546009081b0c27441a290183840081e7c11ee08e301118335c212a082303ef803ec023e02c700dc8087c0442087d03868203c0e72077f050480d84118e09d309608157c103a0547044b8240c186e0ecb00cb8060c057a0d4300d682dfc10da02d7065343b2e112e00fb008f80b1c0576131d05bf821b41c370117065340d861046080103ef803ec0f3e08f704718047c058e120104bb8279c043e0221039c81c3c0e1a073b06478203c0efe036108cd84b14032e020302bf830fc1b9602bd062180a7c05460c47082583e34109a0c5d06e1836ce18a209c3063540d7e1c12094901af834420e83079f01118335c212a08230301825dc13ce021f011082164100208f7047181ce40e1e070d039d8323c1412052f0291814b40ae60361019280d6407ea0741041283324023e11510610804140fe207cd063884a3c1cc60a2d06d94332613ce079f039d81c3c024a0129009682d5c138a0d4b066483636018e07cc8664c225419910d4b83f883406022211168664c1e7c10fa08f703bf8045400be008d002583324130e0a2d088b81fc21993005f04f38203c0efe0a0906d48386c04ae0253066581714103a092102bf815e413120d2d0613c128c1ed50b57847b8114c251e03cf03e680e9c022a005f085341d0613ce0a0905b38150c0c5a0a8b05bb827441c26057f07d38114c23e903f584118279c043e0221066b8200411ee08e303868203c0e76073903bf81c3c01f60c07008f8162c058e0b5705cc80aec104a09c5046483b2c16fd03618411825dc13ce079f010f8088419ae087d0400823dc11c6080f039c81dfc0fbe00fb06038047c0b1602290092804ac058e0b5708bf80aec104a035f01b080a740546104b08de8023401a20ad104268000c00ca00bb06e180fd40fe100b583cf821f4100208e3039d81c3c03d2003309798282425f60ed10965802d40f6e0741053883ab40c62052b06aa82744204e09c5041280c0422d60fc703f881f7c07d6032502ed8115409ee0a9984a6810720e83079f043e8200411ee08e305048208c0612113307e38048c024a07df00448021c1eb60f1f0192801ac10d608670036800ec007207cd03f8800c413c60a990134835fc0e8204f7027d83d64092204d7040d84c841206081d06a5815040b4a04cd06968128c2005074183cf820042266012507ad81f3411ee008900368219c0612052903a08206c13de132107188303e1206081c854cc1f7c064a080104718208c226602c7018482164101e073903bf815cc0bf2082503028206c12f20a988302c04041ebe023b059b80af40406029d030242a66100208e302b98208c22660101018481c34101e073903bf828241036132d07ac82e7c11a205d302c48178a0ae70801041180c240a5e052908d18206a016b079f043e8200411ee08e3039d81c3c006612f3050484bec13ce09770301802d414e20ead0318814ac1aaa058304c882744178e102704e283af40a820825040e80c0422d61283044b8240c0fe207cd023580e7c07ca03cb07fc8379a016b0977040081e7c11ee08e3039d81c3c03d201e1001984bec25e60ed109658208c061200b50145809a404ce07df019280d64144e0e7302298117c0e82011f027d8049409aa0f5b078f827140f9a07f10063c261c145900b584008208c0612060304bb821640f3e087d047b8238c101e073903bf8031c064a0359005a817e4104a06fd02b9804042266023b08d18048c024a02c7010180224010e0f5f015e801ac10d60039014e800c40c0b0cc90007415ce12ee0a2704008238c1046030903cf8180c06b200b502fc82094250607cd08b581fc4064a09e7047b81cec0e1e0a0902b984a3c1cc60a2d04e2813540a7604fd027d82f1c092205cf0302804841d8e0119071c83bdc0b5e0a7387b58288e070a03de8302c1f3413ce097701ac84a3c0e1e0a09039d8289c1cc60a2d02fc8209410460309030181e7c10fa08f7047180494052e02c700448379c1452086704378181414450a2d8464827440a8a04710680428a60bce11db06854289e13a6120e8511c279c12ee035903e684a3c0bf2082501928208c0c06073b038782824138a0e630466833fc09aa053b04cc813f409f60bc702898143c1e86049102e782884079a03c901d08117c1ed602bd025180a94103a0fdd02904288613ce05af01f180f7c077e042f0213810920dfb087d047b8238c01f6011f009180494011200870065c21ac0196003082b9c0d64064a097704f3821640e76070f050481bf4234a099904e88274c062a09c50248813540a7604fb02e9815cc145a0a2b0289402d61002082301848279c0f3e08f702978468c0e82045301e780e7c074e09f904fe81f3425060a73002f82254104a00b7005a818b40b460fd883a0c14b40a46079f040081cec0e1e0a0904e28232413a20b670412845ac250607f103e6811c41cc60c26837ec279c0f3e080105cc8114c0b5a05b501e780e7c13f209fd03e684a0c0c1b0fd904124031e1002082301848180c12ee079f043e823dc11c6070d040781ce40efe0a0903ef83f1c01f6011f009180494058e0d6900448021c1eb6006b04358219c10de003f03e6800c4000600c7021c817e4104a0605015e8178c16fe063304648045c25460ca682f1c0b1c052e0d0b02f1823242531060584118279c0b160197011884994261a081c82fcc18b4204d05e3816380af4052e1299016980b54194d0439807d8279c0a5e124708b94031e1002079f041180c2411ee08e303ef803ec023e0125078f81fc41eb607cd043e8022400da0d6907e3825dc13ce073b038782824018e081d06a5815040b4a0e310817811c41c2605b508cd845cc13a612c08063c1f7c0f3e087d0400823dc104603090471803ec023e012500438048c0112086b00188031c06520f1f03f883d6c0f9a006d0433835a40871) (ReplayFast.packedGroup 3 0x27ec4b14187e0c4301ac80c940bf20825084a8208c0c0609e7042c81e7c0252012d01638332416ae0d4b0466833fc09aa053b04cc813f409f60f4302488173c1b86019701018060c057a0107071c815e41ed6060902fb814840a2604a308334060e053a018286e1c208c1a2a00f700828041c1b860d59042683b2e057e0e9d814e836b6053e104c868ac208c101e02b7015d808a4053a02a3082682ebc109a0f8f062a836b206bf08230400823dc01f6011f009480b1c2402035f04e18114c16ae0c6b06ac83d7c109a0ccf86e58413206bf08230400803ec0e76070f04e28135409f6041906ac8301c1b9602bd01018060e053e02a30055c413425010099850480d840bf2))
def a1 : List (Nat × Nat) := [(76,0x7c03c41c20dc06c035c1aa0c806002d015a0a8051021410007903a01a40c005402400e0032007), (85,0xc805d01c80d4066032012007401c), (90,0x1e20d806b83541900c005402140f206802c8120032007), (99,0xe106b82dc15e09f), (101,0x46016a09801c00d404e0250100064010007), (193,0xc805d01fc0fa07b033019009001c), (431,0xd8a0fc06e03601ae0d5064030016a0b0056829013c09c04a023010007f03c81d00cc06402a013409003801a80a4040007), (432,0x3841b80d806b834013e060), (506,0x1f80f106d03401900c0056829013808c04001e40e806902e013409003801a80b0052019), (540,0x17c07e03c41c20dd06a83001680ad052023010007d03a010406a02c), (638,0x57d0a083c41d00e106e03601ae0d5068032016a0ad054028813c09c046022810a08003b01d00e006603201800ac05402401040700340160088032007), (697,0x7e03841ba0d506403000f207402400e005a020), (753,0x2820fc07c02000fe07d03c81d00d80680320108078038011008003801900b004801c00a), (764,0x3fc1e20e106e035c1aa060), (770,0x5f01f809404001fc0fa07403301900a804d021010406802d0110054024004), (774,0x8003e81dc0d706402f80fc048), (894,0xc005a82a013008003e81a008203801a80a4032007), (928,0x1e20e106e83601ae0d5064030015a0a8051021410007903b01d00d206002400e0032007), (1296,0x2020f107682dc16a0af056829814809704a023806802e), (1297,0x77039c17c0b705802bc11c02e), (1299,0x1c20d505a82b413a08c), (1300,0x2f00fe07b835c16e08003c81d00d0019), (1302,0x1c20d705b82bc13e08e), (1337,0x3c81dc0ea07202f816e0b0057828811c02e), (1356,0x7a03141780b5059025010a034), (1451,0x25c0c805d82d41600ad05202300fe04802080b0052007), (1543,0xce064014409a048), (1555,0x3c81d40e406b833c18e0a2), (1639,0x38185f01f808003f81f40d806a0330190078035), (1664,0x26c0b603f81d808203801b80a4032007), (1674,0xc4217c07e032017408003f81d00cc06402e013409003c), (1701,0x4d81900b603f81d809004101c00a4032007), (1734,0x3841ae0c805b827c09002e), (1750,0x1c0c0fe07d03d81c80cc064), (1753,0x3771a7417605a), (1761,0xc4217c07e03201740b0056829011808003f81d00cc06402e0134090041), (1805,0x14104f01fc0bc041010007c02c00e), (1870,0xe0607f03e81ec0cc064), (1893,0x1c0c2f80fc04001fc0fa07403601980c805c)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb845f802ea009f08e500274014611ca00508026c23940099005584728015200a708e500294239e14120a6e8460c280c14d50143847e8050a027708fd009d405e6110a017880bac221402e900778473801da00f708e7003d4055611fe015480a8c23fc02a108bd847f82a2202a708ff00a94053e11fe014e80a0c23f40281013f847e804fa027b08fd009e402f6117e00bc8008c22ec00210023845e8008a00f308e7003c40706118201c080e1c2304038501c5846080712038f08c100e3405de110a017680bdc221402f50027845e8009a004308bd001040096117a00248014c22f400510015845d80052002f08bb000b4004e117600128007c22ec001d0b3584b282eda1653085b05de42c5e12ce0b88857ec2d840e650aef842c82e1213af09d705b4427b613da0b78852ec2ca414b90ab184ec82d7a0f170b3503c542ab616aa0b3a8551c279c162d0a79842d82bba14b3096b053c4277e12d60ab084edc25a4155908b784ec82a8a076309dd01d840c6e12de031a843fc227414b10319843f80c62080709df020140ff613be03fc8200c277c080103ff84ef80ffa07f709df01fd40dae13b2036a81b4c276406d1036784ec80d9a06cb09d901b240e3e13b6038e81b1c276406c503b984ee80ee2076f09dd01db40ed613ba03b481d9c27740765039584ed80e52072709db01c940e4613b6039081c6c276c0719038b84ed80e2a0b270afd02c94163e15fa058e818bc216c062d03e9845b80fa214b70a5b075240cb61342032c8198c26840661033384d080cca065f09a1019740d0e1346034281a5c268c0695034784d180d1a09a708b9026940d061346034081a4c268c0691034584d180d12069b0e2d01a642c8613420b8e8578c259c170d077b859081dea15570b59075340c4e06260af0854fc3aa40ee10335819a82a7a00d30069055543dc612e60f7c87b7c25cc1ef50f6d84b983de21ecf097307bb43d66134e0f74878fc269c1ee50ed184d383dc21c1309a707b743446134e0f6c8676c25cc1ecd0cd183c583dfa199303ed0332817bc0d6203a3032d81a240ce6076b05fc8199c06b20651034c81aec0d2a07230499824d40de60c8f063781d4410e608f703378259c0d260659098781a5c0c9a012500448379c10d608670437819540c92067f0664826c413a6031f06c0841d40c8e0d7f01ed80f5c0d160f6702e58290c0d4e0677034381acc0d1e06428664c14e41372053b050682c640a260117024a8329c18d7021503b14314616ce062d02d08274c260d0b9f8439823dc023e0125016380224056e02bb003580a74255904c384b38475c22be097704998279c141207610240841ec0b0e052506758130c079a0763051e83f442615041783b281c8c1266093503798323c18de076b09848406c0eb609e703b682d9c0a86062d0256822d413a60107071c8161c0af2053907b58283416e205ed02cf816840a26076303aa81274112e1304818ac0d640e460933049a81bcc191e0c6f03b584c240eb6030903a781d741f32084d03a8823dc12ee0967042c8279c141200fb025681db42622075509478105c0ec20b9f045a822cc11b608df06b18261c17f6109b08768212c18820c79058c8116c063e0e3908be80c5217f70873009280b1c01120087015d801ac007e0b7e85cfc1dac0eb600fb018481d4410e608f704f384bd4180e011f01e6808a4046a012501d080224138f006b06414105e06b2096704f38161c170e0417071c412b60ea2087303ad823dc16ce08b504c88047c024a1007004483d6c1fee07588006c1c8c1266093503798323c18de076b098481d3c0eba0f99042681d442036087303ad823dc12ce11d708af825dc13ce0a0903ab803ec001a0609025682d9c1ac612c102ad80d840eda089d03b180c6c0c660b9f08c980224010e006b08cf800fc0b160bfb01e680f24074209c7064182e1c045207608006c1d5c0e460933049a81bcc191e0c6f03b584c240eb6030903a88259c1f8e119d08d5822d4001a076105b382e1c173e076c8256c1dac0eb60757007d81c8c1266093503798323c18de1309018481d3c0eba0f99042681d4410e6096708eb8457c12ee09e70504812b40ec2060905b381db426220755083a81d8c12060b9f08b9845f41c060dd9098942e7e01f608f704b3838241ad20dd908c9429c60ed6075b03ab803ec061208f704bb8279c25ea011f03a0c409422e5060983b581d6c0eae00fb0184823dc12ee09e7045a8274c25ea011f0812845fa095b076b03ad81d5c01f60309047b825dc12ce09e702408161c0a660dd908bf835a4024a1193008f81db4016b08b505b34026625e60a09097d83b442596131700198078403d204ad071581c3c0e72073b0386820040f3e0a9306468238c11ee0c87005a80a340522028301438335c04460221010f802640c120a710318814ac133a0bc705318409c0b8205470924815ec104a10cd075c81f7c022a032503e683f042251060983db8216410fa0801047181c34101e073903bf8208c0ae601010899817e40246012701638209409fa032503a08223c2346023b07e78080c0c11074184008208c0202057302fc82094226602c707af8282406c20739038781c340e760c8f040781dfc10360979024684cb4173e11cf02c480af4122e029d082683344109a020706358231c18a212550962413f6104607b70400828240fbe1051001a80ca42066081b04bc81234173e035f82be834420133079f010f8088404460cd7042c821f4100208e3039c81c3c0e1a073b06478203c0efe0a0904f3825dc0c061095041181d040bf2082501b080264064a0359051384b14187e0c43062383e3418ba0c5101af813f4234601010899808ec040601230163818260c0a02bd00188148600320b7e827ec25dc144e0359050480d840bf20825084a8208c13ce080103cf823dc11c6080f062d83e440e72070f038681cec191e077f027e80484023e0c2100858045c020a07cd063884a3c19d904fd83bf81ce40e1e070d039d8323c1412036104bb8289c09f9) (ReplayFast.packedGroup 5 0x1201074842d7612da0d2a818dc22740635040384d28100a07fb09a501fe41006134a040081ffc269407fd03fb84d280fea0773097101dc40ede12e203b681dac25c4076903b384b880eca16b3035708e642d5600d210b485a9c435421a5046982348432a0f130789080e42b0623b60ac085a5c121c1d410b43825383a62063b031d075841e061d1a07808598c3a1c1d4d0793873c81e4a02730139072742cae1d020ea6852bc39f41d4d09e181208383213bb096d070f4082604120db483c3c1e1c1bb9057182b8836aa044b022506e24112e08960d3683ffc1ffc1f1509d983ff83e220c6b12cb05ba40dfe0ae2103a8189c18d40625033585d880cd200d3037f003441e3e2112110a839ec1cf41f7d077183b883fea0ef7074507de41de60ffe0f8683bac08ec13b209dd011e817ae1d56077482f4c3a9c22160793008a83a4a0bcb077904f083ada0baf0a5707534175608be0eaf0753409b611f20ea68135c09ac0bae026d02ea81f920b1b05eb02f4817940ef500fd8753803ec0f1e00f903ba8276413ba00fd02c683aaa127b01070753424de127a09370767807b425960a968593c039c1d4d0a5185a183a9a05fb02fd05284293e120a0b268442c2214149d0303818182d72162708f10589409de04ee0c0a858fc075c175501d980ec82eb216030905059542816140a0b008489c244c17190b078184830aa08870443060040c16060a0bca8072c0394177d00e9807482eca13ff09ff05d24280614020b308566c23bc1695090d848682c7a03ab01d50583418a60c520acc85a8c10f418190b4d81848301a164b087705d442c6e13220bba8585c242c17010b0985b182c2a15ef0a07058d423a611d20b24857ac258415ed0adb80f282e9a11eb08f5058442b3e12c20af4855ec2584159d0a7784b882b6a11c308e1055e414660a320a768532c23b414c90a69817d829a21693043d061a42cfe13c20be08317c18bc17c509e984f48301213cb09e505fa4146e0a360bc28597c3aec165d0b23875982c8a0a4f0527059f42bee061e0afa85a3c25cc1f010ab9842d82ae214cf08e90533418ae0c560c388186c0c3418650911848882fca1673090f05e74076e03b60bee8071c038c17a90b33847882d1a15ff01d505a442a8612220b4c8483c241c16650a6d818582ce214bf01e5057f40c4606220aa0845cc22e414d90a5587598297a05ff02ff052a4294e05f60a52821fc10fc18450b3d85f883352167709e705ef42cb60c5a0bfe8579c279417b50adf84f482f9a15b309e905da4112608920bb884e7c273c16d50ac784f582dba158b0a0105cb4258e12c60b82854dc0d5417350a9182e982e4215130b530795429be167a0e968535c27fc16a10a03850382cb213ab0a03056f425a6140e0ad8847fc257c15e50447822382b1a11fb0cd505624239613aa0a90845fc25a4153500918441802420127088300494025611060094804bc220c012d004b84728012a018308bf0060402fe117e00be8061c22fc0185))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8490622831241f1e0c4d05af82db4023e01190088822d40eb20d63067f8445415f20e6306348318c0c6605af022684a5c01a60d0501cf828240abe096704bb84664096a0509028383c44167d0b5f877a8315c10e60125016380224057a0dcb003580a7c20950b11807d8099c061208f7042c8010412920d6908d982c44024a02c304678236c2136) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x97704f3834e408760485097f81d5c03ce015f00ae8099c01f604ad03b684c440eaa0b11058b84c5406420329011e8161c0afe0dd308bb83a5403fa020301b0831cc18ee) (ReplayFast.packedGroup 0 0x43b863783e64109a0ef5062b80c240ea20931080d821cc11ee))))))
def a2 : List (Nat × Nat) := [(6,0x1f80f107083601ae0c906002d015a0a8051026010c08503c81d00d006002a8120070018), (7,0x45012805401a007002a004), (8,0x45012805401a006002a004), (9,0x45012805401a0070030015), (10,0x45012805400e006002a004), (11,0x45012803400e006002a004), (16,0x45812c05601b007802e006), (17,0x45812c05601b006002e006), (18,0x45812c05601b0078030017), (19,0x45812c05600f006002e006), (20,0x45812c03600f006002e006), (37,0x49014806401a00b004a004), (38,0x49014806401a00a004a004), (39,0x49014806401600a004a004), (40,0x49014806401a00b0050025), (41,0x49014803401600a004a004), (42,0x4900c803401600a004a004), (52,0x53821c06e027), (59,0x49814c06601b00a004e006), (60,0x49814c06601700a004e006), (61,0x49814c06601b00b8050027), (72,0x4a815406a01d00b8056022), (73,0x4a815406a01d00b0056022), (74,0x4a815406a01700b0056022), (75,0x4a80d403a01700b0056022), (76,0x1e20d806b83541800a804301e40b2048), (90,0x3fc1e20e106c035c0c0021), (93,0x4c816407201d00d8066022), (94,0x4c816407201d00d0066022), (95,0x4c816407201b00d0066022), (96,0x4c816403a01b00d0066022), (97,0x4c80e403a01b00d0066022), (113,0xa001fc0fa07102080dc06a020), (114,0x30015008002080f006e03001780a4048008), (116,0x3e013008003c81a00b005701b8080032008), (126,0x5181b407a035), (156,0x6a031408a005), (157,0x51018806402a013008a004), (158,0x51018806402a012008a004), (159,0x510188064026012008a004), (160,0x510188054026012008a004), (161,0x51018806402a0130090045), (167,0x51818c06602b013808e006), (168,0x51818c06602b012008e006), (169,0x51818c066027012008e006), (170,0x51818c06602b0138090047), (186,0x52819406a02d0138096042), (187,0x52819406a02d0130096042), (188,0x52819406a0270130096042), (189,0x5280d405a0270130096042), (224,0x5481a407202d01580a6042), (225,0x5481a407202d01500a6042), (226,0x5481a407202b01500a6042), (227,0x5480e405a02b01500a6042), (234,0x3801a8080030816c0ae0550280110040014), (236,0x15608c035813005e02b815408c045010006402c008), (237,0xab03580ec06102b813c092016), (260,0x6e83340fa05d), (274,0x7483200e2069), (309,0x7c83d40fa075), (310,0x28c0e2031), (315,0x17e08003f81c20dc068028010007f03c81b80ae03e), (382,0x17107f038019c0ca03f81f40ec06e03081780b0050027810802400a), (383,0xbf03f80fe07903701840ae03e), (385,0x1f00f007001fc0f207603881a00c205802080f0070030), (386,0x3f80fe076038817809e04101f00f0070020), (390,0xbe03f00fa074030813408202d), (392,0x5c02d41500a004081e40c2028), (393,0x808384102041), (394,0xfc07883981c80e106c035c1920c005a82b41500a204c02140f207403401800aa03801a80b0030007), (395,0x18c0a604b0238110087), (396,0x1900a804c022410c084), (397,0xce057027811e086), (398,0x5a828c12a015), (406,0x1a80b404c0254108014), (407,0x1a80b404e026012a014), (408,0x1a809c04c0254108014), (409,0x16809c04c0254108014), (410,0x4b821c06e017), (416,0x1ac0b604f025c10c016), (417,0x1ac0b604c025c10c016), (418,0x1ac0b604f026012e016), (419,0x1ac09e04c025c10c016), (420,0x16c09e04c025c10c016), (421,0x1ac0b604f026012e086), (422,0x1c00c00508278138098), (431,0xfc07c03c41da0dc06c035419a0c405a02500e8054), (433,0x1c80b40560294108024), (434,0x1c80b40540294108024), (435,0x1c80ac0540294108024), (436,0x1c80b405602a014a024), (437,0x1680ac0540294108024), (447,0x7483240f2069), (453,0x1cc0b6057029c10c026), (454,0x1cc0b6054029c10c026), (455,0x1cc0ae054029c10c026), (456,0x1cc0b605702a014e026), (457,0x16c0ae054029c10c026), (458,0x1cc0b605702a014e086), (472,0x1d40ba05702ac11402a), (473,0xea05d02b015602a), (474,0xea05702b015602a), (475,0xba05702b015602a), (476,0xea05d02b81580ab), (500,0x1e00c005882b81580a8), (509,0xf205d02d8166032), (510,0xf205d02d0166032), (511,0xf205b02d0166032), (512,0xba05b02d0166032), (513,0xf205d02d81680b3), (523,0x1f80f107303901c20dd06c035c1a80c906002d415a0a8051026010c08504001f80d006002b00e0058018), (541,0x57d07e03c41c20d806b83541a00c906002b41500a204c024811408804281e40d006002c8108082038011006002400a), (543,0x35c1aa0c105b82d4152099), (545,0x4001f20e806c030416e0b005382800f0040), (547,0x3e41aa0b504c8258110018), (548,0x36018209904b02200b2039), (549,0x6082e40f0039), (564,0x6082fc0fe03f), (598,0x7f83c41c20d806b83001600a804c02000d006001e00e0030007), (609,0x38183f01e20e106e83601ae0c906002b41500a404c02140fe07903a01a00b804c02400b0030007), (617,0x1e00e006883381980c8), (638,0x9603f01f00f107083701b00d506403001680ac04282000e805402400e0052020), (652,0x1f20f1070835c1a00c904c825c0c0048), (653,0x10107c83dc1ae0c704c8250110018), (656,0x7f03e81ec0cc064021008803801900b8048014007), (659,0x16007e83741b60a304001600aa020), (696,0x7482a40d2048), (710,0x7c83dc146077), (711,0x1f80f007683901980ac), (713,0x1f80f007683a81980ac), (746,0x5e82d414603d), (747,0x5182240fa03d), (754,0xff056828c11c02e), (756,0xfe07802c014603f), (757,0x1d80bc055029014602c), (772,0xfc07883841800b4056828413008503c81a00b803801600a4030008), (788,0x3fc1fa0da06082e016a0b0050027012408a), (789,0x7f83e41e20e806a82e016e078), (791,0xff07e83c41d00c105e02bc0e0040), (794,0x7001e40b2049), (926,0x15a419804c), (928,0x2820fc07603741800b405802b4118085034010407003501800b0052008), (952,0x164c150028), (954,0xbc05181f40da04d), (956,0x1934180040), (957,0x15a41a8054), (960,0x6b032018e0a3), (963,0x2c9838010a060), (964,0x7002100c0004), (965,0x1f00d605c028c12c036), (967,0x2fc08203f), (969,0x7f03f01f60a3), (1023,0x33b192c180040), (1087,0x17c0b0057828c07e00f), (1090,0x5f81fc0ca04001fc0fa076037017809804b0210078038012), (1115,0x1da0b4052821005a024), (1116,0x6c035c1aa0a304401c40a2048), (1118,0x51818c056024011c04e006), (1119,0x3541920b805a826412c018), (1120,0x3e41d00d5066832418c048), (1136,0x1c008003081700b005001e007402800c), (1138,0x3601aa0c105a8264110018), (1139,0x3e41e20ee07082c0152070), (1140,0x25007902480e006e03501780b4052008), (1146,0x2c20f005602000e206b02800b404800c), (1150,0x38417009904b01e0090018), (1151,0x39c1920b805802a410e028), (1155,0xb001fc0f206102e016009e020), (1158,0x38013006102f01600aa04d01c00d4032008), (1160,0xb0038010007f03081700ae049), (1161,0x7c83c01d20a903881b80d80580248118060008), (1179,0x28c0f2059), (1182,0x5e828c0fa03d), (1201,0x3e41aa0b8050026410a018), (1204,0x3f41f20f10760324160070), (1251,0x70307503981c806a03200a404e007), (1255,0x3fc1c20be04f826410e01e), (1258,0x3f41aa0cd06482300da05d), (1259,0x1fa0e106082f81700ad), (1260,0x33a1924180040), (1261,0x1c20c904c8258128018), (1262,0x6602f414a08d), (1263,0x1ca0c905682a414c028), (1264,0x7683300da02d), (1266,0xec06082ec1700ad050023008002c), (1268,0xc105f02e016a0ad0548298080028), (1270,0x1e20ee0740384182070), (1279,0x3bc1d80e806783341920c40460220098048), (1280,0x4001de0e8070836019e0c906202800c0048), (1281,0x3fc1e20d7064828c05e00f), (1282,0xfd07c03c41b80d406683041780b404601f00e804c), (1319,0x38019c0c803081780b80580278134092046018008001c008), (1320,0x78828c07e037), (1321,0xa003a014608803f81f40f2028), (1322,0x8c028c13006102480e0040016), (1323,0x78828c0f2039), (1324,0x1e20c90548298148028), (1325,0x1f20b805a828c07a02d), (1326,0x1ac0b6051827812e037), (1327,0xaa03500fa0790308154088014), (1330,0x1e00c003f81c40d805002080e005e020), (1331,0x12803400e006e03501780b4052008), (1332,0x2f007f03e81e40d004901c00dc06a019), (1333,0x3b81bc0db067833418c08e), (1334,0xbe03d41ba07d0388134082035), (1335,0x5c01e00a304001b80d0050), (1336,0xfc07883741800b4056826010a079034017007002c0148080030008), (1339,0x2000fd07a03b01780ab04f027012407c), (1340,0x19e0c90530258110087), (1348,0x4a013208903400e0060026), (1352,0x4001f20f606a82d4132078), (1357,0x2f016a0b2054826410a034), (1359,0xc905c028c0f0028), (1360,0xa403200d006102a8134092008), (1361,0x1fa0f105e02b414608c), (1365,0xcd058028c0fa03d), (1366,0x1f00f005c02c0146028), (1368,0x1520a5043021006a025), (1372,0xe806a832418c0a604b022010e048), (1374,0x1d00d806803241700b0054821c090028), (1376,0x7f03dc0f2077), (1378,0x3b01c20db067833411804c), (1379,0x3fc1f20f10770340152070), (1382,0x3c01c008003881b00c205802b813c05e020), (1383,0x1d00e106a83241700b0054821c090028), (1388,0x3fc1f20c105f02a4140040), (1389,0x1c00d403e81e40c20550280110040014), (1391,0x4001820b505682a4140040), (1399,0x19a0c40520250110085), (1400,0xcd0648290128085), (1401,0x4001820be05a82b41520a0), (1402,0x1d00d506803241700b0054821c090028), (1403,0x1fa0f9078832417a0b805802640f0070), (1405,0xe806482e016a09804081c4082018), (1406,0x1fe0f905f02d4126036), (1407,0x8c01840ae05501b80d4052019), (1408,0x14e0a4033819005e02e816009e04d024811801c008), (1411,0x3e018007d03c81a00b004101c00d4060019), (1412,0x1ae0d5060828814008604201f80f8060), (1413,0x2e20cc06401b00d005c02c0134092044), (1416,0x1f80c005a02b41500a504281fc0fa079034015009a04902080e006a02900c0048014008), (1417,0x15809803601600aa03c01c00d405a0290100064018008), (1419,0x1aa0c90520250118085), (1421,0x1fe0ee06783181820ba050824811404e), (1423,0x1780ab03e01ac08003c81d80d005e02b815408c045), (1424,0xb404c025411a014), (1425,0x128054028c0f204901c00dc06002f), (1426,0x2aa09804201600880380120064028005), (1427,0x5181e4072037), (1428,0x1920c6057829812c087), (1429,0x78828c07e01f), (1430,0x3fc1e20e106e036c1b00a0), (1431,0x17c07883b417a0a304001f40e805c), (1432,0x58028c0f2039), (1433,0x9402a00d003701a80b4052026), (1434,0x1aa0cd05a82b4152085), (1436,0xb801fc0fa07103701a009a030), (1437,0x3fc1fa0f107703a015a070), (1438,0x52013208903401600a0046), (1439,0xee05f02f015e0ad055029005c02c), (1441,0x6b831c146047), (1443,0xfd07d83981c80cb0510278138092), (1444,0xbf05b82d41660b00548254110028), (1445,0x648314146045), (1446,0x1f80c003e81e40d805c02080d4060020), (1448,0x1e80b705a82b415209704a0220068028), (1449,0x700338198051), (1450,0x53821c05c027), (1452,0x52821406a025), (1454,0xcc056027011a084), (1487,0x70307e030015008003f81f40e806802e013408203c01c00a4040007), (1533,0x14107e02a010007f03e81d00d005c02100f007003501800a404401e00e0048014007), (1576,0xff07e03cc1e20e106c035c1a80cc064830015e0a804c01e40d006002e0080030007), (1589,0x19c09803f817c03e018), (1636,0xb7c2000ff07d03d81e80f007203881c00db06b835814107e03cc1d40e106e83601ae0d406803301920bc05b82d41600af05682ac15009804281fc0d005c02b01040700340100070030007), (1640,0x7c0218108078), (1654,0xea06d03381980cb), (1672,0xf206b03501a6052), (1796,0xda06b03501a6052), (1896,0xf206d03501a6052), (1935,0xf206d03581a6052), (1964,0xf206d03581a80d3), (1971,0xea067033019604a), (1974,0xea06d033819604a), (1975,0xea06d033019604a), (1976,0xda067033019604a)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x933049a81c8c0de60c8f0637838ac12160873047b825dc13ce11ab08bd80adc02320111016180b240eb2008906f3821bc1c62016103b18124c233e0e2502208174c131e041b01e080f92023b12cb0498824cc126a0937080d81d740e9e072303798323c18de0f99042683bd418ae075b018484bb425f6000d07158079c1ca200a3018a81db412ee0a27019280d6425fe090b050481d4413ce011d0145809a404ce0e7300838114c2622056103aa8398c145a0759008883044200d011d8498824cc126a101b03ae81d3c0e4606f30647831bc1f32084d077a8315c0eb60309018a81db412ee0a2701ac838ac25fe090b050481d4411ee09e7020b83a54059e036102b08117c079e0385045a82284023a0cff026182712070b09e703ad80c2414120933049a81c8c0de60c8f0637838ac25fe090b04988406c062a076d01b08158408be0e3902bf815e412ee0a27019280d640ea20873047b84a0c22d6043b03aa81d641386053b067f8398c1afe0bc704cc8173c0b5e128707b582fac070a011901ef4158612ee0a27019280d6412660935039181bcc191e0c6f071581d441262101b043981d6c11ee074f03ae84c440eaa128f080b833fc116a099909438047a082f0977051380c9406b20933049a81c8c0de60c8f0637838ac1216075b03ae81d3c1f32084d077a8315c0612075104988406c10e608f7020b8117c01ee010506ac81584138609b9067f843b4116a0999042584a1c18820beb063c8045c1631056183a7824cc126a072303798323c18de0977051381d6c0eba0f99042683bd418ae01050639831dc10920c4501ac8117c079e030903a8823dc1262101b021d82284023a04c3080b83d24057e02c3067c83d6c0eb207550731828b209870751094780e9c0eaa005f073d83d6a08770977051380d6412660935039181bcc191e0c6f03a881d3c1262101b03ad81d742506116b03aa81d64251e0e6305168405a082f0977051380d640eba074f0499824d40e4606f30647831bc1f32084d077a8315c0ea2075b047b824c42036131105cf81d54116a08db046f84a3c19fe0b5f07318405c16da0a2d008881d62062b032501ac828240eb60977049a824cc13ce0b670316812b40a8605f904cc827441c260101022f803ec1c4a03cf027684a2a01470933049a81c8c0de60c8f06378394425fe0a0903ad81d740e9e0f99042683bd418ae030903a8824c42036087304f381d5c04ce00fb025681db4162202cf08d58028a059f0f99042683bd418ae00fb0439823dc032e0e9500fe8080c06c2023d009280b1c01120087015e8372c00d6003f06d6408f6108e0b6d008f8426c022e08b5063a833fc18ee0c6904248314c188a0c4f07c88312c18da084b04d7802e618820e1c8051c1d5c12660935039181bcc191e0c6f097f81d4410e6075b04bb8279c0c1200b90294845cc0afe00a2805cc279c0eb60ef5062b80c240eae00fb025681db40e9e072303ae81bcc0ea208f7013382e7c11be08db05fd82db402220759008c84c440eaa0a09043984b040ab607630319811342326008906f3801ac233e0c2509568162c0172092105cc80ff2014709e703ad83bd418ae030903ab803ec095a076d03a781c8c0eba06f303a8823dc04ce0b9f046f8236c17f60b6d008881d64023208a1045384c440eaa090b0504821cc08721173016180b2c047a057900448379c031e0dd30437801ac1c62076308cf805b40c660c8302ae816740ac2054708a781702001b12fb097684b2c0eb6075d03a7824dc12660935039181bcc191e0c6f07cc821341dea0c570184824c420360967021d81d940396130900f38075c001a11d708af8105c059e00a3024081224234e0de88051c1d6c020207510439823dc19d60dd903b18463c0112008700518467a059f075b03ae81d3c12660935039181bcc191e0c6f07cc821341dea0c570184824c40eca000d04b38475c22be041701ac81a0c26120a0904238406c12ee09e7018a8130c16c2045f007b804141c7203cf06ac8161c0af20f6b0167822d4114e08b3046d804dc16de036109608157c238a0b81829d8405a026f09af04d4826c4063e0c750712831dc026e084900c58311405960b7987a480afa16df0b6f029c82da618f209c30349c4514188102cf84f381d6c0eba074f0499824d40e4606f30647831bc1f32084d077a8315c06120a0903b284c2416c2045f071c815e40b0e097701ac83564079e0105007b8366c0cbe0695034981a7c0d2e0751047b824c42036066f032c819e41e0a128308b58198c0eaa066b03ac84a3c18a210ed035e8212c18820c7905b482fac023201170167830b4163102cf833b81d640bde06b101f6819940746065b033581a240eba074f0499824d40e4606f30647831bc1f32084d077a8315c12ee09e701ac835640d420673033382fe40ca2069903558259c1412130f035f81aec108e064d0782826a4136209d3018f8360418ea11150323835fc07b603d5063b81a2c0ec60ced02e58290c0d4e0655021a821240d0e06b3034780cfc188a064907a4818f4057e06a9016782dd604860b3885b7c2c6416d709b9029c42da60bde03ed035081aac0d3e06bf03ae81d3c12660935039181bcc191e0c6f07cc821341dea0c5703a8824c420360873047b80494058e0cc9004480afc06c2086b043380a9416c60b19080b84054022e04dd029d83e44194e0de305d18313c042a0495063042d8e13a60d6a85b0c0d6412ce075d03a7824cc126a072303798323c18de0f99042683bd418ae075103ad823dc1262101b04bb82e7c262208b50453822cc11b608df03aa8358c251e098705af82db4021610ed04258310418f20b19018f8116c1c4a0d59009b82bc41cc90b5f843980494058e0089004380adc0576006b049182dfa09870a0904bb81d840986048109354105e0eba074f0499824d40e4606f30647831bc1f32084d077a8315c1262101b03ad8279c0eda0ba1025680404082d043b84b384bb4141212fb096581d6c0eba074f049b824cc126a07230379810ec191d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x76d008e804040476131103aa80f04116a08db067f8130c11be11ab0167831cc05160269063b839cc1092045306228405c1cc60f49051680ae40eb202c308034130e1d2a01fd010180d8416320c69063c8314c1882043b86278212c082f0f91062540f0610e608f70990844cc070b0867086e40b3e0eb6030903a88040426220755011d80c9406b2) (ReplayFast.packedGroup 0 0xd84bb84bb425f60a090006838ac03ce0e51097f8242c0146035901928289c062a))))
def a3 : List (Nat × Nat) := [(6,0xb260fc07883601ae0c005682a0144098049022810a08003e81e40d005902101040700290110060010007), (92,0x308164c14409e04e008803c01c), (155,0x169c1f80cc05a829014409d046022010a08003f81f40e806c02e01540a004d021008803c00c), (286,0xb2614007083601ae0d5068030014409e04001fc0c005a021010407803801a80c004401c), (450,0x14105401a0070030014803c010007), (480,0xc005401f40f2068028013408203801680a4040007), (523,0x19d8c4a042), (541,0x1a78c22042), (609,0x164c1c20da06c035c1a00a204e01f40c005d026810804401e), (841,0x17a417403a), (1457,0x1c20dc05e02d413a085), (1460,0x5bf06d8288074022), (1461,0x3f01ba0d4066027c13805c), (1463,0x2c983f01ba0d4066028813805c01d008803c01c), (1466,0xb801fc0fa071034013c09a030), (1468,0x31185f01f80da05d02000fe07d03a01b00b8042), (1472,0xb260e106f835c1740a204f0270084022)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b1033f818e2054f02cf007c825dc13ce08070471820e406120ff503d284a0c0fa60359094781bf422d607f7040f8259c22be11d7047b8282420fe0935049982164132209d104e9827140a7606e7015383a54178e0923087d8172c1d8e02650091804940112008704358012c00620059019382344001d092381ac81f4c103e096708af8475c1fea093104914172e06b2030903d2823dc11c60ff5083f825dc21f603cd076380e840246012500dc80a5c1ed6008905148137410d6086704378144c006204950193820bc15e20827088d84cfa054f02cf007c825dc13ce08070471820e406120ff503d284a0c0fa603590947824d4126609d304e8827140a7606fd08b581fdc103e096708af8475c141205cb01348099404c602a705e382736141e0a0d050884d1c1ed6092b82f7843ba054f099101ac81f4c103e096708af8475c0f4a08f707fa824c413ce02a70491c15e40b6a0f6b0257812c416ca05ef026e8252c093a1185028782884003e112c8153c0d640f4a08f7047183fd41072081303c1841fc12ee0859087d80f34020e0ec701d08048c024a02c707b580224010e05ef026e80fb410d6006b00258378c00620ccb015380c9c05720af101148209a0b9702cf007c825dc13ce08070471820e406120ff503d284a0c0fa603590947824d4126609d304e8827140a7608cd037e845ac0fee081f04b38457c23ae08f703a181c541412107f04988216412460bc7050781494141a0a1109a38209c1ed605ef01f68143c0a260de3000f81254093a05cb088d84614105e112d08c0824ac0b16132708cf800c401ee010501938003c19760117010a8329c17d5092b84f3843ec079a010702078467c184a03d908fc4248e12ee09e704038238c1072030907fa81e94250607d301ac84a3c126a093304e982744138a053b04c8845ac0fee081f04b38457c23ae08f7040981e0c1412107f0498818cc1246058702bc816d4104e0f6b0257812c416ca05ef026e8252c093a0e4508c28143c264a0de705104248e061208f704bb8216421f603cd008383b1c07421193016383dac01120087015b80aec1242006b0491824ac266106e7829d818b40b42047302f983e7c0c4d00f984038238c1072030907fa81e94250607d3040f8259c11ee081303c181d0c0e2a107f04f38375c0fca00fb008f8048c024a008906b48021c10d608670437800fc00620009000182bc4104e11a908b282d9413a6056b007c8065c0bc502cf840f8259c22be11d703bd83fd41072080703d281c5414120931049a824cc10760b6705d0818b40a8609d104e983a54059e09c5029c845d409020ceb025984614105e0ee5096681fdc0c4305f3067240b3e1076080707cf8283c059e0f6b07d3815e4268e0d950310842642112107c8167c20ec0f4a08f702f682dc40c460e5d02d184224236207d2808ec279c13860b9902c3814e201f30807041c80c2411ee097704f381f9401f60b4d008f8162c266d004186b48466a001b0931049a824cc126e12cb03ad81bcc0e460751047b8323c18de00a300068160c0082076700eb8077403be01d3072881da41c560ae30295828240c620ead04b3812140df20d39045a82f1c23ae0dd902598158c0eae0f9505c5835440eda0457087180c04246e06148020c4b2c12660935039181bcc191e0c6f0051800340b06075d03a7824dc1f32084d07cb832440ea20931080d825dc13ce12ed097d828240c620ead06aa804740eca01cb00f3838ac12ce11d708af80b3c030a06e7002081d5c06b2045d01e8803e4116a0d6306c8815740ab609cd0588403e60eb6030103a881d3c0eba128308b581d540eb2039f00638405a0083075b0180824cc126a072303798323c18de0e2b04b3818c41aaa0a0903a8821cc12ee09e7007c83f1c00821311045a81d541ac6107502ad8261c16231121067041b9e1d5a063105048160c0ea209310499824d42036087303ad825dc13ce076d05b383e840a860ef1045a8115c183e022f03ab80d641f62051781d280f42045f0fc705fe80c3c024a1083099e83ca2030b0933049a81c8c0de60c8f0637838ac12ce115f08eb818c41aaa0ead05048160c0eba074f07cc821341f2e0c9104988406c12ee09e7088881d5c0dce05170020c1d6c06020933049a81c8c0de60c8f0637838ac03e6096708eb828240b060873047b8279c0082094d06b4833ac1bb204b3014a806dc0ec60ee501498225c12060273013a8350c02da104b009a832bc030a022f058a8403c116a10cd05b38347c1d1506e784bb81db41f42054307788184608ae060f81e581826074a056184fc80f76200a0f6a8167c24cc126a072303798323c18de0e2b00f98259c22be11d70318828240b06075d03a783e64109a075104988406c0eb609e7018484c24059e06e5037380404201e04ad03b684c442316075503ac8381417ae0f6b03b18240c078208b506b18156c130e03db01ee8183c0c221053067040b3e0eb603090499824d40e4606f30647831bc1c5601f30318835541412058303a8821cc12ee09e7088881d5c01f604ad03b680b3c0a2f108705cc83af4062b09d106c940b3e01f6030904b3823dc129a0d6906ec804940586029505b68342404e60275016a84ab4058101f3888981d82023b12cb0499824d40e4606f30647831bc014612fb000684bb40c620d550756828240b06075d03a7824dc1f32084d077a81d441262101b043981d6c11ee097704f384c5c25fe0ae302958242c116a09d1081382f1c1d7a09c503b6815040602128303b181d54112e039f01e880f2c26060d688051c4b2c03c601f300f781d9c1c56051703b4400362596075b03ae81d3c126e0933049a81c8c0de60c8f063783e64109a0ef5062b80c240ea208f704988406c001a076700eb8077403be01d3072881da41c56048505048259c095e0dd90259834e40ac6014d03ab83d941a121237014a822d41eb6107503aa400362596075b03ae81d3c126e0933049a81c8c0de60c8f063783e64109a0ef5062b80c240ea20931080d821cc0019) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc248202c18cc0d6606ab041781a2c130e066704bb8279c06b2128f03288197c12ce130f035d81a540d2e0691049a824cc1e0a09c5018f8116c0c8e0af10712819cc16c60e3901e783bdc1a1a0d7f03448209c1f3a048902a98162c0b7205af01d180f5c07aa0f6b020282e8c14860a3f0343819ec0d4206a903538196c0cee06550332812740d1e) (ReplayFast.packedGroup 1 0x40f88c0819fc081e058b02da816e40b5e06a108cf812bc0d5206a7022f8252c09120647033d8461a081f03c901e68103c07ae))))
def a4 : List (Nat × Nat) := [(6,0x1e20c005682a010a0790340164070018), (32,0x2500fc07603001680b0056827011808503e81a008203801800b0052008), (81,0x59306c81e40b2018), (124,0x7e03c41c20d806b83501800b405682a013008503f81e40d005402400e0058019), (142,0x3f01e20dd06a02ec15a0a404e02300b802c), (194,0x7e83c41c20d806b830015a0a204c02140f207403401800aa04801c00b0052018), (249,0x7e83c41c20c904c0214098018), (279,0x8003fc1fa0fa07883901bc0d706803001760b005402880fc079034010407003501680a4040008), (339,0x1f80f107083601ae0d406002b41500a2050826010a07903401800ac05402400e0058019), (359,0x1f80f107083601ae0d406002b41500a204281f80d006002a0120070019), (394,0x4001c20d806b834017a0ba04f8248114060), (494,0x4001fe0fa07503981c80de06b82f814407e), (514,0x10007f83f41e00ee07203801b80db06b835019808083f01e20e607203841b40d806b835019c0c905b82d415e0ad051023c10a07402b015006802c), (519,0x10007f83f81fa0fc07d83e81e00ef07703b01d60ea07483901c00dc06d83681a80cc06582020fc07c03d41e20d806b834019c0cc064830016e0b505902c015e0ad054029814808f046022811008604281fc0fa07903a01a00b804f026812008c04101c00d806002c014805801c007), (651,0x7603ac1780bb05802b414808c), (688,0x8003fc1f40ea07303901bc0d705d82ac14407e), (772,0x8003fc1f40e607203781ae0bb05682ac14407e), (775,0x8003fc1f40ec07303901bc0d705e02ec1600ad05102300fc02c), (776,0x8003fc1fa0fa07603981c80de06b82ec1600ad05102300fc02c), (784,0x8003fc1f40de06b82ec16e07e), (883,0x1fe0f107303901c20db06b82dc15e0a2), (1173,0x3e81e80f306b834816e0b5), (1254,0x7a03c41cc0e406e836c1ae0b705a82bc15a0a2)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12cb03ad81dac0612075f001980034152e0961037a81c940e4606f30647831bc014612ed05048126c0962056b025984bec0ea20fe103a781d7413ce093706738121c1bd2088b007c813cc09d601cb00e4813d409e205f901b081db4039e045d045a833fc0ab612c102af816c40ec6054700e881d5413060da106c081d64089e1017091c8114c1a6210da80e8c4b2c0eda06f5039281c8c0de60c8f06378028c1fc20751043c8045404a612c303ac80cec23d20c0901494073e152e0fe1091381d5a01f312cb037a81c940e4606f30647831bc0ebe0033000682a5c093600a304b08339c1bd212ed0504812cc090e075b03b580c2409620a2502b58457c25f60fe103a8821e410b608f703a781d7413ce0937007c80c2c08ba08b504598236c11be0b67067f8073c06ba003703048260c1b420d8103ac8130c04f2011100e88451c256e10b7067784884202e05ad0468c114c1e2901d1842d80cf403a20ae700134182625960751001980034152e0fe104f381bd40e4a072303798323c18de00a30976828240ebe0961024d812c40ad6076b007c824dc25f604b308af828940616045d045981d6c11b608df045a82d9c19fe01cf0021800dc06ba08a10673837a4111604870184823dc0e9e075d03aa8045403f2033b030480494052a0199005b82db408be06fd09a184d541ed6057901e483aac131a03a906788233e00c60d44837ec37a414120f990426826bc0986018b02c580acc04520eab014980e940c23027506414182625960fe1037a81c940e4606f30647831bc0ebe049b00518258419ce0de90445812cc090e0751043c8216c0e9e075d049b80224216e0061096e833bc14f20b7f04c681d8c144e025302618405c11960453093d83564240e02e280fcc1d5412c20fe103a8821e41b2e075907648356c067a0253053c81d8a039f12cb054b83f840dea0725039181bcc191e0c6f03af8126c014609610673837a4111604b3024381d6c061212fb097681d4410f208f703a781d740066093700438049405d6029500cc8325c065601cf03aa8260c1b420d8103ac8130c04f20111095a407de05660b6c80e7c045416da00f7007d8004c03f20cbb00fb80a84041a01cf060b41176152e0fe103af8282412c2049b02598457c0962056b051280c2c0dea0725039181bcc191e0c6f0673837a40eb6030903ae81d3c1f32084d03a8821e410b608f704f38495c06b20125014b80224010e10b701ae8010c19de045d05b3816e41a6a12dd0678809e400ce0755014984a4c04c60dac82e5c114c07e20b9c82dcc3f841116089d04c2830dc0993090303b1411760ebe049b042d825840ea210b7067782824096206f5039281c8c0de60c8f063783f8410f2074f03ad81d7413ce099104ca8274c1a6a12dd067881d54251e1231080b8115e0a760e1281acc25840eb61151089a84b7a0617075b0184828240ea20879047b81bd40e4a076d05b382e840c5a0543045a8274409de04ed07098478422ea0453073980114010e02cf809280484045f078f0842403e625960a9707f081bd40e4a072303798323c18de075f024d8028c12c20ce706f48222c25da0a0902598121c0eb6076b0184812c40ad612fb03a8823dc006607570542800f4244e11e10133803ec024a02c3014a8034c01a208cf045a8236c16da0d1d047d82d9c03ee076d09008331a006712cb001981d6c014300ed03a8400361262093504998279c126e000d00f8807d420fe01e100f6802840b0600f9040484834107a082103d38238c11ee0ae30295828240c620ead04b3812140df20d3904e882f1c237211d70259845240ac607e706a8813240a7a045708718403c213e0e0101858049417d900f980508160c001a01ed083f807d403d201f104bb824c4126a093304f3824dc25da00990504818c41d5a07a5040383fd4103e0d5504718259c23ae115f007c81f9406b2045d01e8808bc0602128308b581f4c0fee039f006382712045f083b07d08150c0c120ef0807cc18c41aaa0ff5040381e941d5a058304bb824d4126609e7007c80c042506116b07e381f4c0fee00c708b68271201f3080703d283ab40c620a0902c1825dc13ce083b07d08150c1de2022f030840286001a01ed00f0841fc03e209770965802841012120d041e820840f4e083f0471823dc14120967037c834e4061207e7007d84764023e0b17000480c84264611b88050c003403da01e1083f807d403d201f10498824dc259612ed004c81e94100e083907fa8207c11c608f7018480b3c250607d3007c83f1c226607e500918049406b200890043821ac10ce00a10018830dc064e0af1041381226223609030207c262c054f05a5069e403e61fea0807047181e94059e116b03fb819ac10720309094181f4c0cc60bf9040f8259c22be11d7035f828240d3e06830337825dc13ce06590326819e401f20359037e84a3c054e0d6305b3841d4130e06bd0244809a4081e0e95034d8156c0abe053b02024122614120935049980c7c138a053b04e68157a063f0359018f8109608b60d7e8207c1a64103e08070471820e406120ff503d280b3c250607d304b3841d4105e068b05b381af4141209e706b18261c0cce097701ac84a3c0ca2065f08b581fdc0cd6066305fc8457c23ae06bf098781aec0d3e0695034b81a440d06066f049a824cc0cb20679078281aac081e055d02ad8364c14160673071c80f3c1dee09c502c38162c074603db01eb80f541ed6031f03448209c1f3a06a1032d81a9c0cee065502f780fb40c8e0e250212835fc0d0e06b10332810d409120441052181424003e067b035981a3c0d02064903214103e0d560699040f8201c11c60839018483fd40f4a02cf094181f4c12ce1075041782d9c0d7a0a0904f38358c113a066701ac845ac0fee066b033182fe422be11d7035f823dc261e06bb034f81a540d2e06910341819bc12ee09310499819640cf206330359810140a76055f050781494141a0a1109a38209c0d1e0f6b02f780fb40d62050f02898378c003e049d0324844b4081d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc8f063783f840ea20879042d823dc0e9e075d092b80d64024a029700448021c052610b701ae809e404f60cef01e482e640eb2045b05c08367a0617058704bf81bd40e4a072303798323c18de075103a781d6c0eba09e703b682d9c1742062d02a1822d413a209d302928495c202e117502298183a039f0751047b81d5c001601c9807d8480a01f3) (ReplayFast.packedGroup 1 0x7ee18a60c690150807ec041e02e3017c80bac1e7e04f186148021a09d7075b018482584093606f5039281c8c0de6))))
def a5 : List (Nat × Nat) := [(6,0xf106002b415008503c81a00b2038), (25,0xc005401e40b2039), (80,0x15009803c8104072018), (124,0x7e03c41ae0d506002b41500790340164090018), (228,0x5a02a00fa074034010407003501800a4028005), (231,0x2d015009803e81d00d005502080e0030005), (232,0x3f81f00df06b83481920a804382000f207403401780b204f02080e005e018), (251,0x14006002000fa075036810407c038), (252,0x73035c1920b605702a014409804381fc0f206801c00c003000e), (253,0x34f83f81f80ec06d02ec16a0b005682a011808003f81f40e806e034015409e03e01c00c0052008), (279,0x4001fe0fa07883901bc0d705101f808203f), (339,0x7883841ae0cf06482bc11c04e), (359,0x9484001fe0fa07883901bc0d7060028810007e02080e0060020), (389,0x1e20e607203841b00d706683241800b505682a014409804001f80fa06803000e0030005), (399,0x3d016e0b5056827410a034), (428,0xa0035c1920c004c021c0fe07901c00c0040018), (519,0x3c41c20d7067832415e04e), (530,0x7a02dc16a0ad0520274128034), (555,0x8003841b60d806b83541a00ba04f0248114060), (558,0x7883841b00d706a830016a0ad054028813008403e81e40d006002400e0040018), (580,0x1e20e106b83501980c905781500a204d), (612,0xce04c014409a018), (629,0x7c03b01c20d806b83241800b505802b41500a204c023010e07f03e81e40e806802b00e0040018), (632,0x2500ec05d82d41600ad05402300d003801800b0052008), (732,0x14104c023c10e04d0180080030008), (741,0x6a82ec1700b50568290068033), (776,0x70307503981c807f03c81dc0d4064), (894,0x5930bc05301f00f107303901c20da06c035c1980bc05d82b41480a204001fc0fa07903401900c0050022010807a038016008803c00c), (1127,0x12e057029c0fe03001780a805200e), (1128,0x3b01760b505782b414802c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75901f580cec08a60fe103a8821e4071204a902fb838d4086a09f9050e428460676045303b681bd40e4a072303798323c18de0fe103a8821e4139a0a1d05088263412ae030b08e18142a143b076d03a8815040a8e0763017180bac05ea008700d680d7402d60eab050dc161c0ec10a118504821e413ce055f093c814bc1bd20131050780224010e10b701ae83aac079e058b04c98062c062e01a107794283e05d601990505c0b8c1233091900c942736074a09fd0491c4d541ed5027b843c8049402d202ef00438378405c60865013d8151c1de60e34847dc282404a610cd03b18183e094a041384c2834b203f30a9703b28034c0ed6075b0184807440eda0533050481d740e9e06f5039281c8c0de60c8f063783e64109a0fe103a8821e411ee0133067f807e4268610170209826040a8a0361019c81d540aba12790297833dc145a063306f4804640eb2090b0445804c417d6027900928067c052e029300448062c04c60609803384ab20a67097b05134104e14120fe103a8821e40eb608f7061080494010e0bd3042f81d641c2a033b09aa81d8c094a098502a08364425820d2d0275814440b5e05b102ca8138426b60f6a80fcc2a5c1fc2075b018481d4424ae11e10069807440eda0a0903ae81d3c0dea0725039181bcc191e0c6f07cc8213410f208f704f3826dc08a601f903aa8260c073e040b009280224010e10b701ae840bc07ca0ef707558167408d60413049084a520817075504c181d6c17d6115103c783f9c0eb101f9822983f840ea2087903ad823dc18420125004382f4c06ba085f03ac83854067603eb03b182e74094a0541096081104247e05110271839ca02670a9707f081d6c06120751092b81d9401a601d103b6828240dea0725039181bcc191e0c6f043c823dc0e9e075d04f382654133209d104e9813d40eaa01f9050e8286c0afe035b01e482e64020e1017008f813540a7605230092805a41c260a7b0044818cc026604830245842dc1bd2090b0779805840a260df3053e407e6152e075b018481d9401a601d103b6813d40eaa09d304e8826441fc20751092b828240dea0725039181bcc191e0c6f03a781d7413ce01f9080b813540a7605230709829ec0266040b025481674070e051101ef80cec242d040b83b2829ec0eaa099904c881db40eba074f037a81c940e4606f30647831bc1f32084d03a881d6c11ee0a9704f38102c0b0e057907b083dac06b20da104908104a0817075504ca82644152e0fe103ad80c240ea2125703b681d740e9e06f5039281c8c0de60c8f063783e64109a08f704f38102c06de0ec701e680e841ed60921020980cec0a4b05ef02874104e0ea20a9707f0821e40eb608f700928021c0086008903aa81db406120759013c8019c1b5a12928205c26541fc2075b018481d4424ae0765043c823dc21f603cb002280e84010e0f6b00928173c17d61151027d81e3c0eb2040b020980e0c184904f584cc826441fc20751043c81d6c11ee0c21009280224010e0bd3085b8217c0eb20e15071d81d8a03f3099504c881bd40e4a072303798323c18de0a9707f081d4410f2075b047b8279c08a601f90254811dc0b0e0de904858222c09d612db03aa80e7c09e7059d01c380f8a09d70a0903b18166c1a59047783a8821e40eb608f705cc80f2c008a039f0043842f40ea901f984f382a5c08ee0995022980c2c13320765037a81c940e4606f30647831bc1fc20751043c81d6c11ee0f6b026b807e40b0e058b06f48242c1116013107b0829ec0a5e018b00cf8066403420c2108a88022402c2075503ac842dc1be5047784ca826441fc20751043c81d6c11ee0359009280224010e12dd01ae84a3c0ea901f9822980f2c073e09fd00fc81d5203a30a09037a81c940e4606f30647831bc1fc20751043c81d6c11ee09e705b3818b40a8605f9045a82644132a09d10709814a40a5e12570229837a41216013101858074408ba057f01ad82e6203a3059902548074208bb1175017c83daa061709e701d2815e4079502f9826b80fbc23bd01f9822981d6c173203cb002280e941f960f6b09aa81d6203a30fe1037a81c940e4606f30647831bc1bd2088b03168282413ce102d08fc83a6c113601cf887a81d5201a706f5039281c8c0de60c8f063783f840ea2087903ad823dc0e9e075d04f381d5c150a012500698160c0c620ead0571814ac1aaa08b504ca827440bf20ebd080b81db40602113507e3835bc0ea900d383a881d6c11ee0fe103ab82a1402ca00d3016180494007a0a09037a81c940e4606f30647831bc10f2074f03ae8279c0ed6030908f08099c01f61277045a822cc11be0b6d043182d9c19fe078f077981db40222011503ac81d54067600c701c18260c047a031701ef838c40542120104c98165c0ec602bd03b083e8c0b160f34807cc4b2c0dea0725039181bcc191e0c6f005184bb4141212fb001980034152e0fe103a781d6c0eba09e7049b81d7c093609610258812cc22be056b0512803e40b06063107568355403a2076507d68072c03ae097f029880d841742055b075e8405c0eda08b508718185409d601ce80e8c18c41aaa0ead02c1828240ebe0a9704b08126c096604b105128457c0dea0725039181bcc191e0c6f03a883f840e9e075b03ae82b8c0a5608b504e8817e41d7a101703b68438c0602061508f0811740ead00f9896581bd40e4a072303798323c18de00a30976828240ebe0033000682a5c12c2049b0259812c4144a056b08af84bec0ea2075b047b83f8413ce093703b580c2401f2076507d68072c03ae097f02c38073c061604eb045a8228416ce110300fc8074403f7053b02928157a03a312cb03a883f8410f2075b047b800cc0eaa0937037a81c940e4606f30647831bc014612ed03b58072c03ae097f00e7813ac11420961045a82b5c130a076301298356c022a098104aa836fc11be08db018484bec0e9e075d00fd811dc202e045b029982e540abe054700e88140c086a0409021b407ee135e0b19063c8310410960c4b07c8807ec189d) (ReplayFast.packedGroup 2 0x33b01c1811ac07d6043501f382a3c0bde059706e4409ee04f20bd3017583782033b00d303ad80c2403a2076d01508114c14120cff029981bd40e4a072303798323c18de0fe103a8821e411ee074f03ae8279c0eaa0115047d8356c0eb2033b013d82db4020203890508815fc06b60eab01e480e9c12fe00b306f480bb4033a013102618282a0713))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x38902d4840bc12b2095d069340e261bd201010088809e405420309047b8378424220a0f017980bdc04ca0e11037e409ee0eda0fe103a8821e411f6027a8176c260c0eb2) (ReplayFast.packedGroup 0 0x71309e702ae8157c24f206330297837a40262))))
def a6 : List (Nat × Nat) := [(105,0x1e20e106c035c1aa0c005a02b41500a204c021c0f20680300124070018), (124,0x1e20d706002b41500790340164090018), (153,0xf107083601ae0c005682a01440a104c02100fa07903401800ac05402480e0040018), (206,0x3c41c20d806b83541800bb05702b41500a2050026010e07d03c81a00c005b02b014009203800f006001c00c), (231,0x7f83b81760ad04c023805c018), (232,0x7f83c41c20d806b83541800b505682a014409804382000fa0680300124070018), (252,0x7e03c41c20d806b830015a0a8051026010807903401800ac05402480e0040018), (253,0x70836c1b00d70680334140060), (317,0x7f03c41c20d7054026010e08003c81a00b603e01c00dc05e018), (374,0x3f81f80f106b82f01760b505802bc15409804381e806c018), (380,0x3fc1f40f306b83541760b5), (389,0x3c41d60bc05d82b411802c), (452,0x164cad00fe07883981c80e106f03681b00d706a83401800bc05d82d815e0ad054028814008e045021c0fe07d03c81d80d006002d81580a0049021010407a03801b80b805202200f0030014005), (517,0x2800c005802a813008703f81f40f203801800b8040018), (521,0x7703841ae0d0067831810e04e), (558,0xff07503981c80d706a82ec16a0a2), (571,0xec06002f01760b005682a013008c04001fc0d00380160080030005), (629,0xf107383841ae0c604c023809c018), (633,0x78839c1600af055023810e02e), (634,0x1ae0c0054028413008704001fc0d004901c00bc040018), (658,0x7983781b00d706902dc12c056), (665,0xe106a82d415a09d), (772,0x38181f40e406d02680dc052027), (775,0x3b81c20d7068033c10e04e), (1149,0xf1070835c13008703f81bc05e018), (1164,0x14c066017c0b805b028013408800c), (1169,0xfa07503981c80d706a82dc16a0a2), (1254,0x1cc0e406b83541760b705a82b41560a2), (1293,0x1e20ed0568260098018), (1294,0x7f03c41c20df06b82f016a0ad05502a013008003d01b80d005b02800f8070030016006001c008)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53303b68177c0eaa03d305218282412c2110304c183f840ea2087903ad823dc024a03e705124290e13060a09037a81c940ec6049702d28354a144b0751043c81d6c11ee012500438010c06ba0297037a81c940e4606f30647831bc24c60de9044881d540eda075f007c80c240ed209e701088240c1456078f008880f942002075901de8433424160d1d0220847dc142705d3020d4102e152e03d3037a81c940e4606f30647831bc12c2075504c18498c1bd2076905048440c1122076d07f081d9401f2075b0184814cc0eba074f07cc821340ea20879047b8279c202e052305128156c0abe021103198284c14fa0a7b00438121c024a0295064b8102c1d8e0293019580eec0dfb0269073940f4e0eaa098303b681d6c06120fe103a8821e411ee09e704db80e7c081601250044842dc07120a208159c1da4141206f5039281c8c0de60c8f063783f840e9e075d095e818b41c32055b02ae82be40ec6052302a58405c0566075504c184c62056706f5039281c8c0de60c8f0637837a41206088b03ad80c240ea20879047b8279c11360f57061b847f4023e058b0159835940b7e056b068e40e9e0eb6030903b4814cc1412075f03ae81d3c0dea0725039181bcc191e0c6f07cc821341fc20751043c823dc13ce099104ca8274407a603a702ef81d540dfa10170512808441486088b0481829f4010e0125058a82fac023e089900858041414ff10ed06ea82c6214fb088b047b8218400860a2b008b8042c21da084b0620831e416320105010182b721487076102c3811f41b9d0a2b85f583ae405de024f012380b94053a104c8512c1d8c092e0e068510c1d540eb6075906be845440b4a02ef0508c42940ec506fd83aa83f840eb6030903a88495c10f208f7094780e7c008a0a6102054177e0eb6030903af825841fc20751043c823dc1842011508fd80494052e02ef03b180224010e103d00308010c0ad60293013181526209a0477814f811b6049202e681d3c0f4c0ed209d104ca826440a660a09037a81c940e4606f30647831bc0e9e075d031680bc40a9206f5039281c8c0de60c8f06378279c1fc2075b03a88495c08a6047702c3837a40b16057f018581d7c12c20a0903ae81d3c1f32084d043c823dc1842010d009281d640112008701f5811b41f4a10b7003080d740086043501e78256c074e04b102b1816b41906102d014f8092402da0cb681e9c1da413a209910299828240dea0725039181bcc191e0c6f03a781d740eda062d017880f4c0a93131903aa40f4e1fc2075b03a88495c132a075d039281d3c0dea072303798323c18de07690504814cc13a2076d031680bc408a6030b04e1826440ebe0879047b804340eb201f9009282fac023e0113008282c6418f20c4104258312c1f220c4f0629831a407a6054903b183e8c113604f30285c222c1d7d04f3897081d8207a70769037a81c940e4606f30647831bc1fc20bc70294837a41f36088b01e980f6611360ebe81e9c369c0ec501f980448021c216e035d00fc40bc6202e025f829f8384a03f3096104f38114c173203eb023680c2c079e057f07d2810d41ca6095b02d6812c2021b08f7008682f4c03a3012505f540676152e075f04b081da414120fe103a8821e40eb608f704f381d5c150a113f0092803e40ed605830571822d4132a0133018080c3c20c6076c8099c23dc22dd00f983a881d6c11ee0a85014a80b0c0ed20a09037a81c940e4606f30647831bc13ce03090133803ec23c20d09045a83b840c66056b0571837a40ab60af9093e4034e259606f5039281c8c0de60c8f06378028c0066000d054b824dc25da12fb007c8077c03ce07650069806740b0606310571814ac0bb60d55045a8274402660ee680cec4b2c0dea0725039181bcc191e0c6f005184bb401f201e703b2824dc0066000d054b84bec01a6053300ef828240eba074f07cb832441fc20751043c81d6c13ce076b0184807440eda01f9045a8229c114208b3046d8237c19fe0c73063b82124188a019d080b83d241302054501b080ce40aba12790297833dc0c660de9008c804c404be0755051681d64089e0279091c813cc07b203d300d18349c247e050b0288813ac145604e301788106c020e03bf0572810c205e30309047b8279c1c220dfd009280a54033212a080d1c3f840dea0725039181bcc191e0c6f06f4804c40eda04a5077981d8c05e201a1017380b94034601928279c177c09e60d2682efc25741de603e3017881396219a02e6812fc03e40066000d096582a5c1fc206f5039281c8c0de60c8f06378079c0eca00a30976824dc25f601df00fc822d40e9e075d0504833fc01a605330453822841166075b046d8237c033a101702a2849e41bd2013103b580c2403a2076d04c080ce419ee011901b0814bc18e60c770424831141e92134307cc821341f2e0c9103a8821e411ee08fb037e82a14011212dd021882f4c08be0759006384d5404bd0431818482db4058e02ef053f80aea04bf0545019c82874010e035d045a828240aba063304c0833dc06c208a105088097c0bbe0d7f094d81394173a043102874287609521160812fc279c1ed60f0d02bc828e4075205c500598097c16710a11804380d74011210b706ef8216c13ce027b01e7815e40afe099307b5812a419dd06fd81758066405ce035b80c5809cc05db02750956409ee010e0ddf01ae83aaa033b0a09067f82a5c01a6076b03ad80c2403a2076d029981bd40e4a072303798323c18de074f03ae8279c136e0453058c831e41882084b062583e44189e0c53063480a84033a098301cf80bb40222027b01ad80e0c0713046b01f240d6e13ce0a9700ce81d6c061200d300e881db40222027b0507809e4073e098301508114c136e06f5039281c8c0de60c8f063781d740e9e0f97064883f840ea20879047b84a4c16da0101037e80e240afe035b07554283e1306059d0505c0e1c205d06fd81cf8260c08a6076d07f081d4410f209e702a38287405ca05a90175840bc07cf10b7004440e2604f209830504833fc0711) (ReplayFast.packedGroup 3 0x125c405c16320c7906208212c18960f9106278314c18d2016b012580664036e018f00d68168c23f1024b822981d8c0dea0725039181bcc191e0c6f06f4822cc114208a703a8821e40112008705e98018410ca035d002181d64032603eb014d806ec173a01ad02208092c052603d38131841320567075b018481da40eca019d029982a5c0ebe096103b381d740e9e06f5039281c8c0de60c8f063783e64109a0751047b80e9c0566076d02ef81d541306126306f480f4c081609b905218084412060a2505f58047c22a2078f0085804140eb20c7301c180cdc18ee0e31080080c5c109210cd067d831141e920c6d017483e4405ea0d988512c1da40ebe))
def a7 : List (Nat × Nat) := [(105,0xf106b830015a0a803c81a00b2018), (124,0xf106c03541920c005682a013007d03c81d80d006001c00d4030005), (134,0x30015007d034010407003701780a4040008), (153,0xa003f41e20c005682a014808c04001a008203801a80a4040008), (206,0xf106c03541800b405682a014409804201e40ec0680300120070018), (209,0xfe06b833018e09804382000f407603401700a004901f0060018008), (232,0x9483000fa04101f00e0060020), (252,0x9404001fe0f106c03401920bb05b82d415a0a80510278138092046022810e07e034012007003601800b0052008), (293,0x7032c984001fe0f106d03541a00ce06602d41600ad054028813c09c04c02000fa07903b01a00bc05c028013c09a04201c00d006002f011008403c01c00c0038018005), (303,0x8003fc1c20db06c03541a00ba04f0248114060), (317,0x56809403b01780b505682a815008a03400e006002f0148084014008), (345,0x7e03c41b00d606002b41500a204c02100fa07903b01a00c005402400e0040018), (374,0x38181fc0fa07903b81c80da04d), (376,0x2c984001fe0e106c03541a00ba05102781380920450180084022), (429,0x381853019807f03e81e40ee05c028013408800c), (452,0x5d82dc1600af055029811c02e), (467,0xf106c03541800b505682a01440a104c021c0fa07903b01a00c005702400e0040018), (489,0x1c0c0fa07903a81a80cc064), (492,0x94813c09a0300178080018008), (499,0x128054029c10e06801c00c0052008), (536,0x1fc0fc06001fc0fa07a03c81b80b805902080f8078038), (566,0x17e07f02000fe07a03b01ac07c02f), (571,0x17e07f02000fe07d03b01ac07c02f), (626,0x17e07f03c41de08003f81e80ec03e), (633,0xf106a83401940ad04c0230098018), (645,0x94813c09a0300100038010005), (676,0x38185f81fc08003f81f40ec072033019007c02f), (894,0xf806002f016a0a8052026012807d03c81d4070034), (1285,0x77039c1760b0057823810e02e), (1287,0x3c41ce0bb05802bc10e02e), (1288,0x5f81fc0ef067026010007f02b810406e018), (1289,0x7c83541780b805a8290128034), (1294,0x7383781b00d705b825810e056), (1296,0x1fc0f106002d81600a604f026011c08003f81e40ae03801800b8040018), (1301,0x1c0c1fc0c004001fc0fa076032017809e04101f00e0060020), (1313,0x1e20e106482e815e09c04c021c09c018), (1343,0x59305d028813c09c01d008803c01c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x547026b826341e960f6b068c815e4007e11e1002281f8c1732053304e2400fe10220713039f8216c254a12050513800fc0fc5036f84b081504036612c0804fc258410b6049b067780a0400660c210094809d4022a08ed007c8282403ea01f102588159c19ce115f056080a1403c209e7049b84b2c11360253038280cec1b4211e90678802cc09ae098d004f83dac0af203a901e580f341d0a036f0226810da0e0b0c2100dc823b412c2049b042d81c140e6207f303f78240c25b6089104458267c169e095504c28054423da0ed68521c00cc021a08ed056080a04127609390809820b40ffa11e1044580cec1b3e11e903f5844ac0a8a04e90273814cc106a09c5044d8240c08a602dd858a848641afd006380198003401a601f100fa8078403da00f900ce809fc0502029b0560824ec1272093709658274413a60063016e82004206e079f041281f3423c2027903ef81fc40676038306bc82896138a03eb050ac11ac086902dd8965824dc0066000d0069807c403ea01e1007c80674050201ed013f80a6c00c6099904c8821e405ba09b983e4820341b42027903f6421e615820791013c8206406760da1089581f42103307c7015381fd20f2307d90153820d205bb003300068034c03e201f500f08067403da00f9013f80a04053609990965824dc00c604f105048126c09660487049d824e41f5e056706738457c13a609d104ca82b040bbe0273013c809d40e3e11e1092b806a406760da106cf847a40f8a053b026b827141ed601b7822980c2a03530939049d8214c10a20c8f042b8215411ee087d042d81fcc1116090303c880494033201b7058a82fac023e11f3044c8042c05be02dd0082833141f6a0151042684ab4032201a9081f8010c195d079183f98240c111607c7042b8215410fa085b00448021c216e11ef071e821840086074d85d88333400620229079241c7e1276093908aa83684228505df847b821f41276093903ec81c7c0e9a0791040c831642026082d06d08323c1dea088b048181ff4109a00d5009280664162a011f091e847cc01af089909714035611ee087d00448021c01ae00d5043082f3417d504f183d581e5c04f210b88031c274c13a2099904ca826441582093b049c8282413ce00630400840dc0f3e08250476821dc23c212570610809e40fbe012503f880224010e033b085b80d7410be0e3b040e84b6c1206081b02c382e641e6a09c50267c285407b30a1902874018e1332099105608216c12760939024d83ebc19ce040b040181e741dc6080d0445821f411d6027903f680cec19e2112b00318201407b20e2e8205c274c13a2099904c882b0411da02b5043e80434056603a703fe80bdc0676112b041a40e9e10fa08ed04cc82644184210e1009180494214612e9004340bde1136099904c881ff4105a0cf104458240c00c60b15071740ad611da07ab081081e84056a08770179c222c05c30903096d40ad6158207ab03d1809e40a820d9f03cd40ace1276093908a18404c21c20cf0814dc24ec12720a0905b3818b40a8605f902fa82644132a099904e88384c0a5605290291814bc03660801081b8496c0f3e0573040d823dc10ee11e1048181f7c0492089b03e6843e40497095907db40926111609e708fe82c540b1604f080d9c126c1a5e04b280cec0264161d00f980f68078403ea12ed041e4034e0066000d049b84b2c0e4a06f5037981c8c191e0c6f00518034c0ece01d700ee8077c03a6076503b48067401f2076b02c1818c40a5605db06f7403e6259609370019800340dea0725039181bcc191e0c6f00518034c0ece01dd00ef8074c03ae076500ce81da4152e00f901d382b8c056500f9896581d6c061200d303b3807740ed201d703b2824dc0066000d037a81c940e4606f30647831bc014601df00e9806740a660a9703af825841412074f03ae822d4114e08b3046d8237c18e60c7704248311401f2075504c18498c02e6076d00d98290c0422024904dc82c6418f20c410425843b4054600f70085848720493076d037a81c940e4606f30647831bc1bd2075504c181d441fc2075b03ae83d24049202eb0172806f40222038303ac409261e920983043c823dc01120087085b82194037a02ef0179847cc18d20c53062783e4418da020d807b8073602160b6c80dec0b9405d2078f02d4840020367076d037a81c940e4606f30647831bc1bd2075504c181d7c12c2075d03a783e64109a075107f081d6c13ce09b704e180e7c16320c7906208212c18960f9106278314c18d2020d00fe806f40ec6049702d2812cc099e048700b88064c033201b280dec07f40542020d00b5806cc05d60199065580ba4031e01bd012784ab203670983043c823dc01120087085b82194008603e500c980464243d01738504818b40b42055b02ae8148c0a9610f5080b403e62596075b046f8236c116a0033000682a5c1fc206f5039281c8c0de60c8f06378028c01a6076700ee8074c03ae076500ef81d7c01f2030903b4824dc033a053304b0828240ea208f70125805cc03660763024b82614207a0d510543815720367075b03b68045411be08db0459825840ece06f5039281c8c0de60c8f063783f840ea20879047b81d3c04220253017080bbc05d602f505b68022417a600f7085b81d6421da084b0620831e416320981019b829e4062e0cfb06ab405ce2596075b03b68045411be08db04598229c061201dd03b48075c0eca053300ef81d7c12c201d303ae81d3c126e06f5039281c8c0de60c8f063783e64109a00a307f081d4410f208f70019826dc13860453058c831e41882084b062583e44189e0c53063480834054202e5017780bac05e602f705b680224010e0bd300308219406ba004303ac80fac173a044101498486c04c602b508268092402e60763024b8339c03160de880b9c0bd4116608a100b9806cc039a0ca88125c22cc114208a7045a81da40a660a0903ae81d3c0dea0725039181bcc191e0c6f07cc8213413ce12bd0316838641bd2055b02ae82be40ec6052302a68152c0495) (ReplayFast.packedGroup 2 0x54502748139c008a07dd0739814cc013f045304e2400fe01a601f100fa8078403da00f90504800cc001a019d013f80a0405360ac1003180dbc12c2049b02588159c19ce04b308af833fc10b6093b049c8279c126e08ed015a821f4021a0a4306108045404e6027508708049405de0cef089c8021c013e07f5039f81c4c1022033b06cf847a419e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xac1003180dbc12c2049b0673812cc19fe0285042d824ec127212cb001f8200c0f3a0ee30406820141206087d04758222c04f2089b03f682c5406760d9f08f48021c150a) (ReplayFast.packedGroup 0 0x7f01f100fa8078403da00f90504800cc001a019d013f80a040536))))
def a8 : List (Nat × Nat) := [(31,0x3c41ae0d5064830015a0a803e81e40ee06802c80bc040019), (49,0xf106b83541800ad05402840fa07903b81a00b2020), (79,0x6d02f416a0ad04f027012408a), (105,0x78830015a0a803c81a00b2018), (106,0x2500c005402600fa07703401040700370148080032005), (107,0x37715f414407d02d013c08404101e80e804400f), (124,0x1c00c005401e40b2019), (185,0x2c983fc1e20e106c035415e0ad051028013808e030010805c022), (206,0x3c41b00d506002a010c08403c81640ac048), (212,0x1c80cc06483181800b6054028813008704001fc0fa07703a01c80d006602b013c09004402080e006c02e0148080032005), (217,0x7b03781ba0d806b83541a00c9044021c0ac048), (219,0x3c41d60bb05a82b411802c), (222,0x2fc0fe07882bc15a0a604702000fe07a03b017808202e), (230,0xa0030010007f02080f0076038), (262,0xa0030010007f03e8104076038), (292,0x3c41980bb05a82b415008c03401700a004d01c00c00580290100038010005), (293,0x3d81bc0d706a829c10e056), (333,0x3fc1e20e106c035c1aa0c005682a010e08404001f40f207703a01a00c005602400e0040019), (345,0x1fc0f1074835c1920c0051027813808e044021c10808002080e006c02f0148080010004), (346,0x7f03841b00d706603241800a8043821010007903b815808203801780a0040019), (366,0xf405e02dc16a0a804a01a00a003801a00c00520200070030010005), (368,0x6002000fe04f02681040700300178080018008), (377,0x6002000fe04f02681040700300178080010005), (379,0x1fc0f1074835c1980c9050821c0fc04f01c00d806002f0148080010005), (439,0xf607083601ae0d5068033c1920a004381800ac048), (467,0x3c41d20d706483001500a104c021c10007f034010407002f0148080032005), (492,0x7b03781b60d806b832c12c056), (517,0x1fc0f107483841b00d706603241800a8051028413008704202000fa07903b81a00ac04101c00bc040019), (615,0x3d81b60d806b832c12c056), (632,0x1fc0d706482a011008703c81dc05c028), (751,0x7f035c1980c906002a0144098044021c10808003f01f40ee068027811008203801700a4040019), (911,0x35c1920a204f027011008704200d805c004), (934,0x127066026012e08703e81c80cc064028013c09a04402100e004402000c8050018008), (968,0xfe07883841ae0c904701f809c02e), (1036,0xf1070835c1920b6047013806c02e), (1084,0x1fc0f107083601ae0c9047022010e07903b815809c02e), (1244,0x1fc0d7064830011008703c81dc08002e), (1290,0x7b02ec16e0b2057829812c036), (1298,0x7b036816e0b5057829813c09c04b0248114036)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35d026b8173c1df203ef02c58160c0b5a064f034781ab4000e0665035081aec0d4e064502a081a2c23a5030784e882654141209e70910848c40b5a03cb01cf80bde08ae09c4816fc1e84120607ab00cf80a5c05de0d0b00ab84aca056301b501734055e055e02ad055a4044e090e056702b58126c141209e700ab821f402260803040680bec0562080504c2815041a7a059507b58135c1cae051102f7835740fd902b1842d83b8c111608eb04b08126c12760939044d8240c19420b15087f834240112008703f681f74216e0045001b833c40a660cef04c88263419fe02f704e24044e11d6087d02b3815ac12c2049b042d824ec12720a0904f380c24246e010d008980ac4048e1257016f80e9c21c20c21067f833bc0246012504e28021c10c20045001880cf414f2031703fa81f8c131a02f784e682fa205bf083503fe826140a820d3d06cf80ace0b2a11c28158c25ec1b020a270140c26140fc5024784b08216c093610130870833bc141202b304c88261419fe12a48089c15ac061208eb091b821f4036e011304bd8289c0fd602f303f04044e10ae0855042982144061208eb043e815ac02260c21008a843c404a60125014b80bbc041e021501738359c01120087068580a74053e02af01588018410c2085f002182aec16f90113849c824ec10a208530647821541136010d0475825840936085b050483164105a02f7077a8222c12060cff04268328c162a0c3708f98022417d6011f085b8044c020a0cef0785406de061208eb043e824e41f9a1013048180b841842011508788094c1102088d00928067c052e02ef01078085405ce0d6706448022422720d0b014e80a7c055e02ad04228018404ca019508268240420dd015782b3815ac093607ab03ce840840f42030106108045411da1237043b8222c05de0799017081e8c130a0541069e843340b2a05b1017383dac178e02a5026b8395c09de0a4b09a74035614120961024d812cc090e0ab702b3815ac19ce115f049d824e413ce0b6703168150c0bf20e6104c88265413a209d307098148c0a5e01b3027083e9c1ed605f30288815e412b20bb102e180c1c01aa12f908aa81f240f2e11e1092b806dc0f8900d5806a8132c254a07f5040281e8c10ee010c806ac23bc060e085b04f38226c121200d5043e8055c10060ee308fc847f202af1237090a8450424ae07f3012481f6a01ab102103d0821dc111611f9074d400fe0066000d0069807c403ea01e100ce824ec127200f90504807b403d209e7049b84b2c0502003f040481c640e8e0785040a81e9c1e9e082106478258401aa084105608435c21b20273013a81bfc0c7607d504c180e0c1b0211ff0919847840eee0157041882b840b4a04cb08178354202af088b04b08282413ce098306c080e0c10fa08f7048180b7c133e0eff01238021c02ae0045053c816941c6203e302178109c077a0b9c83bbc0e0c08e2033703a6c4b54086d02df84818222c12c20a0904f38260c1b02087d047b8216c132a09d1039f8091c0112008700ab838f410ca0861002181d3414f10247809282c5417d6011f044c81e3c02160105092c80f9202af09030445823dc10b600890043838f410ca004300ab833341b1202470114805b40322019f00dd82fac05be0e40839fc260c12c20a0904f38161c08fa052906738131c14f6049700b78397c0e270a1907b6418ee12c207a7043e8202411ee0a0904f3830840246012500448021c216e063b04188261414f20d8105d88368c23fd063b837f8258410120a0904f3818ec05c2089104458267c23fe0985091741bfe105205df84bf8177a0c77080904ca8274c23fe085f0170820a40bbf058702dec14a41fdd00d58410825840f4e087d04048282413ce062d014d807e40faa098302d08360423fe027d03fc809e401aa054b84e88152c0ab9027d84c18441201ab0983047b824ec1272027d006a8049417d6078f072980f8209d309d104ca8260c12c20a0902c3811f40a520ce70263829ec12ba0a19087c40a6e14120831057083f0a03f3080903d38043411ee082104f38226c09d2099504e9807e423fe029b0179820a209d3089b031681e9c101208f7041081d1c0e32085b049d824e4141212bd070c8156c0aba08290917844c40a46052f02a68152c23fe09c508fe8222c119611f9061782c54186e05a3004482fac023e0edd00d68044c020a04a1045e805ac198901f983fc818b40f4e0809047b820841276093905048265413a209d308ff848cc24ae029b04148222c12060b1500fc8097c1389029b83168258414120587023e814a419ce0fef026382e2c178e04a104458240c02de054d0031c30bc035d003f8140809fc0066000d0069807c403ea01e100ce824ec127200f90504807b405360ac10031833fc007e0801081b81e7c104a087708f08495c04f207df03f8814cc06760285040e813a40f9a00c701c18289209d3079f0400823dc1842012500438217c008a02e100d48206a050b04a502a0838d203530a09067f8279c24f2097f02c38465a007f003300068034c03e201f500f0807b401f2019d013f80a0405360961001f80a14035209b88142c25841566087880d4c4b2c126e003300068034c03e201f500f080674050201ed007c809fc05360961024d8339c141204b3024382b0400c6036f001f813c40bbe02790335809d404e60bf90389821f40cc6068b033d81a240962056703408457c15c606bb067f81ac40d7a130f035f80a140d6606ab049d824e40d3e0695034b807a40d22068304f3819bc0cb2064d033c83c140352033b06d08367c23d2064b03e78136409ae04e9027083e740d1a0f6b032381a6c0ab6068702bc816c40b7a06a3035381aa40dfe11e1092b848a40cce07c5032f814cc138a045301f5827340ce60665032e836540c760ac9033b41bfe0eee06ff03e581cac11ee085b08aa825ec144e0dbf03e2847ac19ea073180928373203530961049d824e40f8e01a904c1836042285071382a281c1606720ed682efc25840bbe0834801fc00fc01a5) (ReplayFast.packedGroup 3 0x6bb06810357824ec1272069f034a81a5c0cde06590326819e4138a042f04ac833640c960d270329815041f3a035d02d88165c0ab60f6b027783be206bb068702a081a2c073e065d033981aa40cce066309878282413ce0f0503538436c13ee09fb033282e74268e035d01e383dac0c9e06a302e18135c0b9e0553034781ab40d3606368217c282419fe093b049c8258413ce098306c082714073e0da102b384884246210a301f28165c0aba055b04fb827ec1ed60505027784d3a084f066703368260c0cc606bd035981a04261e06af049d824e41412069f034a81a5c13ce067907828265413a2030704ac833640c960d270329814ec0aaa055704e281a6c1c0a039f094783dac0796))
def a9 : List (Nat × Nat) := [(31,0x3c41aa0c005682a00fa07903b81a00b2020), (49,0x3380bc050027812808c0300100038018008), (106,0x3fc1e20e106c035c1aa0c906002b41500a204382100fa07903b01a00c005602400e0040019), (137,0x7f03c41d20e607083601ae0d5066032418a0c005682a014409804382100fa07903b01a00c005601c00bc040019), (171,0x2980cc05401f40f6075028011005000c), (212,0x1e20e106c035c1aa0cd056829014009c04902280c002c), (219,0xfe07c03301800a8051021c10807d03c81d80d004f022010407002f0148080032004), (252,0x7f83c41c20d806b03541800ad054028810e08404001f40f2068030015809e04801c00bc040008), (291,0x7f03c41d20e106c035c1aa0c9060028813808704202000c004e02080e006c02f0148080010004), (318,0x3fc1e20b705802bc10e02e), (320,0xb4047821c09c034), (322,0x7b03841ae0d5067825810e056), (333,0x7f83c41c20d6064821c0ac04e), (344,0x17e07f02000fe07a03b017c09e03e), (345,0xf707883bc1cc0e406b833c16e0a2), (367,0xa083f81f00cc05402000fa07903b01a009e04401f00a003200c), (379,0x8003841b00d706a834017409e04e0248114060), (387,0x3f81e20e907083601ae0d506002f016c0af056829814209c049023811406002080dc05c02c), (430,0x2000ff07f03f41f80ea07303901c40df06d83580fe07c03c41d20e607203841b40d806b83541a00cc064831818a0c005e02e016c0b505782b41500a20500278138098047023410e08403b01c00c0056027813408203801b80d005c028), (531,0x2000fd07503981c80e206f83701a80cc03f81f00f107483981c80e106c035c1aa0c606002f01700b605a82bc15a0a2050827010e08403b01c00c005602080dc06802e01600a0032005), (628,0x3fc1e20e106c035419a0c905a82bc15a0a1043815009002e), (677,0x4001fe0e106c034013e060), (734,0x3b01c20d5066832411804c), (751,0x3c41c20d5066832415a04c), (797,0xf107083601ac0d5064830015a0a804c021c10808003f81a00c005601c00bc040019), (895,0x7883841ac0d506482b40ac04c), (898,0x7b03781ae0d5064827c10e056), (905,0xea069833819604a), (920,0xa082a00d003501800a404c008), (927,0xf107083601aa0cd06482d415e0ad053023010e054027813409002e), (934,0x3d817c0b705a829812c036), (955,0x3d816e0b5057827c10e036)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48707b583eac0cf605cf01f6829240d6606ad0739819940d1e00070277819140d3606428033c2b8c0d7606bd0357828240d3e0697034183c140cfa0dd9025781acc0bfa05b102d98173c07da0a4902ad81aa40d5a06650347814bc0d3206368021c222c10fa08f7018484544022201250177815540112008705708019c10c2004301248036616fe12b2803fc1f541306017d041081bfc0f4e080904b08282413ce0d810919806d4108211ff0445821f41272093b038c81d1c191e08f7018483d3c102a0785042d803640ff20c1504e28148c04be029b02aa8256c090e0125057080224010e0861003f40a6e17d6011f008b8042c020a1042812fc12bc14f6056302b3807e609b60f6a806cc222c10fa08f70184845440246012500448021c00ce08610021800c4049200d9000d82dfc252501b584b0825fc19ce095d039f82b8201b707d504c1820840dfe096103d382024141209e7031680a6c0b4211f904818036c036a03df023a80382036b088b04b0821f411ee030904ae842dc156e04b302aa838bc0ad60487008f80a5403320d490685403861306093b049c843dc04be10f8806dc13a4257900d583d3821f4101203090410818ec108201f9014d40186007e003300068034c03e201f500f08067412760939007c8282403da01e904f3824dc259600d50400840dc0f3e0309047b821dc23c2125703ef814cc01b60825003081f34130600e1040d806d40fe2033b006380e0c0226017d060a8271405ee04d5029d8148c0c620f4d010d80a9e1fba0e77058e401fe1206012300cf80bbc186e02490018847cc11320021003f82a041c7a02a300858249c05cd01b5881b8222c0f9a09830412821dc0f3e0801047b80c24101e077f039c81c3422a2011100918049405de008900438019c10c200430018803640036024905bf84a4c05ca02e702a2806d41e99024980828080c157500e1881b801840f9a098303cf8200411ee087701848495c23c207df006d820940a66093b039c838ac191a080f03bf81c3412720a0904f3825fc0b0e052901b0803840fe2033b01c18044c02fa021b007b8122c1ed605f70507835ea04370e3b04cc84b0202fb09e702cb84162022704d709aa817bc07da050f0564810d201ef04bf0263829ec02fa0e5f026a83db201c30a09029480d840b0e097f029980c2424ae0877047b8279c22a20123009280224010e0e1100338218410be0043094780f24006202f70083803640036063308c584a4c055e0abb05bf401860f3e0801047b821dc0612125708f081f7c01b60825029981ce410b60a09008683084022a07f100918049405de00890043842dc00c20861042f8010c008a003100708206c05c2081d02a0836f4219a0eb906f083b6411aa021b010c403860fe2033b04128200406120c21017780a5c022a080f03bf81ce410b6093b049c8282413ce097f02c3814a403520b9901b082644133209c5071d835e4103a0a2908788094c04c60ed9017380a7c155d00db829981e7c1276093905048279c16ce062d02fc8496c1322099504e880bdc0a52052f040d8240c0492089b03e681684073e046f06e040356007e003300068034c03e201f500f08067410b6093b049c803e4141201e9034881a0c03da09e7049b84b2c0936096108af82adc19ce04b302b58159c090e00d5008980a9c06ba00f7040181f241dc6080d04458260c1b4202fb06c08113c0fda042303ee80acc12b210b70693814ec138a0453004580114006e07c68045c108c10fa008b014a80384192e0d0b00158001c04d200db0210c0fc4084107c782298279c1dee0b9d022bc0fbc1ed50423843e800f41a120005064a40ace12c20a0904f38260c1b020da1043e8159c0936093b049c82ca41afa0bb102d88165c1ed605cf017b8114c1df203ef02118001c008a0eea8087c0bec259100f782b3815ac12c2049b047b803dc156607910087810bc22a20819019d836840fa20d3d0159844aa085f087d04b08048c024a055500448021c0fa210b704308065625ce0a788087c2acc0f2209610184823dc246e042f043e8216c13ce0fcd038f84554032a115106d0822ac024a019f014b84a4c01120d0b014e80a7c055e02ad085b8019c04ca11bf0910816941ff900f784b0815ac061208f7091b810bc10fa049b049d824e413ce045704288214c10aa0857064781e6c17d6011f03c7803dc020a0c71008781f64022e0c75063b82124188a07c704c1836840fe60c7d08758222c12060f9104e180e7c189e03e50629842dc18d20e2f00cc847ca0f8f085704b081f1c0f9e0c7b04458240c10960c4b087683e4413860c4f0629831a423e60199065180224113a10b7067841f6612c207d906d081ff2021f08f7018484544021d079b843e82584093601230092815540112008703e7842dc10c2085f0481800c4186e033d022fc2274062d010f849c824ec10a2085306478495c10ae0855047b81f6418b2082d03f58260c1dea088b0481821341f320c8d02aa82fac023e123d03c78043c08be010507da8233423e609c500cc80e7c21b60e1103ccc16b41d550555843e8048c024a12ea822bc2584061208f7091b810bc1f9a071f048180652085f0a0904e9825ec144e0427888181f1206bb054501b080ce41a490195880980c2411ee1237043e825840936085b04f384544024a029707f6802241a1610b701328098c19de019503e2814cc22a9019584b08216c0936087d047b80494011210b706778067c025a101307e68260c1b4211ef094982ec4053e02af015684704120201948153c044c0f2e098301ae80a9c0f45035d824d815ac12c2011303cb83684078e07ab03ce81e6c022206750180848e40f32044f05048279c13060d81035f840840f42088b05fc8121c0cf6068902b3819bc0cb2064d016f842ec22660b6d047c8197c08be042701ae40f1e0a8a0339069340d7615c606bb04f38282412c2079704c18267c19fe07ab03ce836840f360111033a81e640ad6044f0336836040f4206bd0243819ec0d66068902b38126c06b9) (ReplayFast.packedGroup 3 0x7f0a0900f6807a413ce09370965800fc00c2080903d38208411ee0961006a81f5413060d8108ff848cc01b608410021825740706055508a881fe200870821037f803540faa07a7040482584141209e704c183604246601b50344847fc01b6084105fc81af406121257032f847840cce1229033181afc102a078503a381c640d5e0939034f81a540d2e06910341819bc0cb2064d033c83c140caa017d003f8232413a20ae304cf81aec0086066b03fc80cdc0eee0471032580c5c14f20a31033b833dc200203e50570812840d160fdd06a684334074603bd01e180eec0cfe0687034e81a940cb6067303518019c0906))
def a10 : List (Nat × Nat) := [(31,0x1e20e106c03541800ad054021c10807d03c81a00b205602400e0040019), (69,0x3e01780bb05c02d816a0a804202000fa07903b01a00b204401c00dc0520260120064018005), (108,0xbf03f810007f03e81d80cc064027810807c02200f007002400a), (112,0x2000ff07083601aa0d005782b414c09e044021c0c002e), (123,0xec06e03601ae0d5068033819a0c405a82c015e0a604702300a802e), (135,0xf805401fc0fa07903400e006e03501800a4010005), (137,0xf306c035c1aa0b705a829813809604902280ac036), (190,0x3c41d60af056829811c02e), (202,0x8c033c1920a604c022010e0380100064028008), (252,0x3a81cc0e406d83541a60a2), (269,0x1c20dc06c035c19e0b7053023810e060), (292,0x14104e01f409a041010007402800c), (333,0x1930afa14006d83001740a204001fc0fa04101c00c0044020), (339,0x3f81f80f207503781b80db069033819808a03f81f409e04d), (430,0x3841b00d706a834018c0c504f821c0c0056), (483,0x7f03e01cc0e106c035c18c0b604f821c0ec056), (528,0x7a02f01760b805a8250068033), (529,0xf804202000fa07903b01a00880350148064018005), (531,0xf106802d014008c044021c06802e), (535,0x5041920c6054026010e06802700e006002e0148080032005), (555,0x3a81cc0e405d82d41660a2), (559,0x18c0a604b022010e00f), (682,0x2820c906302bc15009804381a00700300148080032005), (972,0x7883bc1d20bc05682a814802c), (973,0xa0835c1980c9054026010e06802780e006002e0148080032005), (995,0xf107303901aa0bb05c02d415e0ad052028806802c)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11909128454404aa02ef01dd80b9c10c60497812482dfa08e3070f039d81c340e720c8f040781dfc258a04710822411fe09aa053b0291835e4163a047581528291c1b91047183e6820940e760801038782714205e0c15012a81fc402221151075c80bbc041e12c7017340f16053a029f083c402060f9a017d040e8209419ae0223084a8208c141208210400823dc0442021f043e8238c101e077f039c81c3413ce097f02c3814a41cd20efb0931809540aae03c302478122c1ed60921026b8143c0bde0a4b051f81fc409f6011108a88001c1d72012d01778085405ce029f015182dfc15a208870649800f4010200bd006f40f0e0f9a0801047b8238c097e00f7044580ef60fbe1285068d40116104a07390386838fc1002079f047b81d7c10fa08e3040781dfc13ce10f1044d8094c18420115010a8048c024a0129017780b9c053a029f05bf82abc110e00010170800c41036002104bf8161c00ba0efd079e80114006e03cc810bc335c04461095041182824100208f7039d81c3c13ce0b670316817e415160b7704e88274c1c2e02f70297815fc0b160599022e82d340fbd002d800680a1c0d560283035780a440d660163034180a340d7e0cd704f3800cc0cde0659096581934126e067907828281c0a3a06970016807a403c201ed007c81a440d2a069f037c806741272093b04b0840f4208204af025882aa40d160d8102418121c12ba095b024d8127c09420ae10344820a423fe067b032a8192c101207a70898819fc1116087709148238c0446021f0110823dc0d521095035d820fc01a606bd042082fe425b6066303ea805f41ed60fdd03438085c13a2099f0912809540d4a03bb033581fe408e2067701f2843cc19ee03a301e180f14077a044d02a78196c0d460a63032f819cc0b9e03ed03bb81a740aa60665052481a6c0d1e04fb031b810540ccd03bb8088845441d72019f093a4085e101208e304148222c10ee0841096d81f54212a083f038c81d1c191e0f4f040a81e1413ce02b3060a827140a46029b026d8067c05de0c37044c80cdc05ea03bb058e8085c037a0b7f0231c04140406045b800082aea07770a4d01528291c05ce03a983c7810d2066f09e702d48069c0b8a058b00c840bd602221091017383534057f02a5058e40ace10120841096d81f54105207f909108044422a20255075c8067c186e02af80d2808460322019700c94034e212a083f0898820a413ce062d054582f9416ee058b03ea8168c11360edd074d81534007f0e9505e3400b60a3a0a0700068335c0506016301468279c00660937096581d740e4a075b03a781bd40de6072303a883e4c191e0223010f8088411ee10c7085082aa418de048502418121c0ec20f99054b840441116084d081e8410412ba049b024f812840ec607670481807740ed2109503b5800b40eda0211001f842c4116a08db046f81d54133e0b7f00be84894037a0c83012a802ce05ea0e40801fc1db404220761048181d6c13ce11fb051581d540f1e017d01ef80f941906025501d180a7c0452016d065c80642005b076103b18240c0442021f01118335c13ce062d054582f9416ee0e1702c581d540b460c83044d8408a001b0033049b8003401a601f100f4807d403c201ed007c82824005a00b3038b820dc1072081f057681d1409360583031883ab41aaa096102598417422be047f029880d84138a0ebd001f402ce005a00d3007c807b403c201f500f8800cc001a09e7049b84b2c033a0939049d809ec0166103704108208c0b060631075682b8c0a560d5504ca82744138a0ebd0725838040bb605d904fe81f7c1fc603d0813dc22d411c6025f85718202a01670961049d824e4141209e70059820240f4e083f047b8160c0c620ead0571814ac23fe099104e882f1c036608410180818ec0faa01b5055b815540ac6056708a88047c024207f9023181e3c0706113d01f2406d60a56063102c182574092e049f00be848b41fd60ec480d9c160c24c2053f075e402ce12c2085b049d824e41412049b08af82adc0966056701ae802cc18ae071d03a581e34102e0ef5042683e64191a0d9d04058490c0f520a09024d825840966035d049d824e413ce00db047b81f5c13060da102aa836040ff611510421818b40b4210f5017b4036e0f52087d04b08126c19ce082b050482adc11da00d5042180c04184210e101708049410660bd304c28361a01ab07a9043e8282412c2049b02598150c0bf2002f00d9813840ff605f5058182ec4228100b385048160c0c620ead0295835541d7a02f7001fc438c0c29002d8069803e4141201e100fa807a403e2003300068279c126e12cb001681e94100e0837080f8207c15da087d047180c2411ee049b04b08457c23c204b30258841740fca047f04bf8161c007e07d304c1836840aaa07f705f5845440f1e083b0769818b40a8605a1003fc3dac0bda061e801fc201c0f4a125704b0820dc0936084f047b81d140e2e09e7008681fdc06760da10017820ec1842011508708049402520cf10677829e4010e089d04178011404a60b9901e680f240166045b01d4827141ed6053b02f78367a005f054307e4400b601a600f90504807b403c201f500f8800cc001a09370965806741272093b042d800fc116a08a70456822c4116608d9047182374005a002f057183b7c1002079d039a81df40ef20ee3038482024191a049b04b08457c191e0c4b05b3833fc156e0ce702598212c101a056b02b383794090e035d017d8452c0fba0533067e8271418ee08490622831240ffe0c4f06298315418d2084d0150807f400c2007f063d8260c1b42044f006a82564216e0d27071781504033211f304024035608a60a0904f3805f4205e0f6b02d882d141df1007f8229820341012070903ce822cc116208ad0453824ec12720067019d8273400fe008905e9809ec216e0579008983daa00ff02eb00cc82464182d006783ce83b240fd90061817d809fc04e6027509568010e031602cb015f400fe0066000d0069807c403ea01e100ce800fc01f1) (ReplayFast.packedGroup 2 0x9d3042684b1418aa0c3f06298310c18be0c4707c783e34175e0db3062e402060f3e075f04008238c10420217041281ce40e1a085b071f824c419ae0223084a8208c141208f701108087c10fa070f040781dfc13ce095d04ad812a4094a0957040e83604008a07cd00be8020410360fdd04458240c08fe04710464827440a8a0a2d067b8267c0fe2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8d70058842dc00ba0e3b03f840466104a0801061080bbc022a0a09038781cec0e1a073906478203c0efe0529079b80d841d720de106b380b9c0a8e029d014f849e4209a) (ReplayFast.packedGroup 0 0x2ec334c0432))))
def a11 : List (Nat × Nat) := [(6,0x3c41800ad05401e40d0059), (22,0x7883541920c005682a00f2059), (23,0x7f83841b00d706482dc10e056), (31,0x4001c20de06c01f40c005d), (33,0x7e033010007d03d01d00d805c028013408800c), (34,0x3f81e20c806002b415009804b02000fa07603301900ac04f02400e005e006), (46,0x25c0de06b833c1900ae047022010e07203701a80cc064030017c0b4056027012008403e01800bc052022), (48,0xe060fc06601fc0fa07a03c81dc0b8059028013408800c), (51,0x30016c0a803f81e40d004001c00bc02c008), (63,0x4001fe0ee07503981c80de06b82f814407e), (64,0x1e20e106c03541900c706002b41500a204c022010e08003c81d80d206002b0150090038), (89,0xbf83380dc06b02f013c09a046), (105,0x7f83c41d00e106c03581a00ce06602b40e006002b013c08c0440180080018008), (106,0x3fc1f80f107083601ae0d506482a010e07c03401800ac04802080e005e019), (109,0x1f80f107083601ae0d5064830015008703e01e40d006002b0120082038017808003200c), (140,0x3f81e20e807083601ae0d506683201800ad05102000fa07603301900c004801c00c005e020), (217,0x7f83f41e20e106f835415a09e04e024811407c), (218,0x1fc0fd07883841be0d606a832418e0af056828813c08e04381fc0f802e), (264,0xa603300fa050026812808800c), (267,0x7f83c41c20d806b83541900c005682880f20690300120052020), (303,0xf107083601aa0c005001f00c0040), (317,0xf107083601aa0c003e0180042019), (343,0x2980cc03e817c0a004f026811001e00c), (345,0x1fc0d6066030016c0b0053027811c08003e81e40ec056028013c0880380180080018008), (351,0x6f03701b60d206501fc0fa07b), (378,0x5f81fc0e106e036c1a40ca04001fc0fa07903b01b8082037), (411,0x5301e20e8068033015e0ad03801bc0a004f026811001e00c), (468,0x7b02dc1640a604b010407e036), (477,0xfe07083601aa0d0066030014008003f81e40ec06e030014009e04d02201040700370180080018008), (478,0x3201800b404201f40f204802080e00600290100064018005), (481,0xec06e03601ae0d5068033819a0c806203001600a6047023010807d03c815009003801700a4032005), (482,0xdde07f03e81ec0cc064), (557,0x14104e017007802000e8064018005), (561,0x28209c03e813408202000e8064018005), (568,0x3f81b40c806002c015a0a6051027813808e04001f40f2076033019009e04801c00c005c020), (570,0x3f81f80fb07b83a80fe07d), (575,0xfe07e03a81c20db06c035c1aa0ca04b01fc0fa056), (587,0x14104e01fc0fa07b033019009a042020808804001e00a004801800a)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x74f03ae83e5c19220dbb000681d4c0eb6003300168079c02be015d00cc81dac0c620ead0571814ac1aaa08b504ce827440bf2101703b680c041f8e075702ed811541aea0e4d030b82a5c0aea057b0862813d41ed60217850781d52033306f5039283e4c0ea206f3039181d3c0eba0f970648836ec0eb610df03a980c240202019907f0800dc24ae0087045a8049416ce0b6d03b680454022212de80ccc1d4c0eb60101018481bd40e4a0f93050381d440de6072303a781d741f2e0c9106dd8323c18de10df054b8406c00be0761044780f04047608b5046d8237c1eaa01ef057182d9c19fe003904ba81db40986018b01658066405720089003582dfa00bf075303ad8040421be097902948017c114e01ef02c4808ec1fdd01ef83a981d441fca0f5506c781d5a00bf075b018481d44226612d30530400b6259606f5039281bcc0e460c8f06378028c25f612ed049b83e4c0ea2074f03ae83e5c19220dbb000681d6c21be0753001984c5c1fc2049b001b8339c010e07610092802b4253a076b0571814ac116a05f901ac81db2001b12cb00068058c005a005f093681d7a00bf002d010284b2c00be01ef00fa8147c0ed1020589658075c03c20764802fc00b4008a0a0700068058c0d060287066b80a0c0522028d0019824dc2596021700f4807b4241a071503a181e0c1026071703d28201c0ef60745034f83e4c0446087d010f8088411ee08e30257812c422be109305b2842540936082f041c82bb4190e0e4304bb8420423ae094d04a584614104e111b09908017c0d7a083b012b8198c0fa6038702bc8162c1ed6092101de82234072e099104c380814077e055b068983b1c16e611a903f240efe13620987084a820e417f2118504bb820bc100e08e303d2823dc10fa081303c181d0c0e2a0a07035f8279c0cde06590326819e40a6e09c9034c84c74226e03cf03f28343422a203db0227819ac080a05c08102c20e42236082704038238c2642082f040983194189e0f91038b81d140e2a0743064781e0c13ce020502af8156c0a7609c501cf84a3c079e07e508d483b1a072f057907b58162c0e2a074303c18204c100e07a5043e823dc11c6082f084a820e40e2e077b024d8321c104e111b041d8095c0fa60aed08c284c8412ee0c65062783e440e8a0f9306478281c13ce0d6306c082744040a03bf003680e34072e05ef01f1827140a7604dd014d8143c003e0c9881f1c17bc13ce10db01cf80fcc251e05af01e781784178e09f502808378a077f09d103e9820ec100e07a5047b81d140e2e09e701df843340b5e0bc702a3814ec1d7209c501e4c1e3c18250205847180814023a0539089b80a6a077f09d10413820bc0e2e057907ee81f4c212a0839040983194189e0f91040381e9411ee0745038a81d0c191e078304f3840bc07c605c104e280efc0aae0559026e80a6c163a11a90520839cc0fc903bd8651830dc1d36019108f982fac0406016d008b8042c16f90387847b8088c19ae09e7053180f24261a134107634095e223e025306108045421e2088d0177833a200bf080703d2823dc212a0839088d8209c11c6087d05768461426420859038b81c540ef60c8704178204c0f060a0704f382d9c0c5a1065054582f941f6609d301028162c238e07d30490814e42392005f05068332c1dda004b000f84182042f0a07066b8279c0eba072503ad81d3c0dea06f3039181d440eca076707cb83e4c191e0223010f8088411ee1093070182d94192204b108af831bc212a076306dd8126c1f32076b054b8406c109a0977083d8420423ae094d09848225c0ec211a7004081db400ba05c501e684c34219a0a39045a816ac07b60d62802ec240c0af2005c8040c240c19ae0223084a80884043e09e7031682a2c1c2e005d82c58472419050045896584bb401f2076700eb81d92005b000d01438335c0506029100b180a3413ce0033049b84b2c005a070d039c81c3c1002075f03cf81cec11c601e900fa8078403da00f901118087c044208f7041082824212a009904118216c12620e3f010b801741332098f04c98253c12a20953067f801140f9a0081040d8222c02320533012b82714257204c6812bc1d7c0f3e0cd701118425410460931039c81c3410b60e3f0445804640a6607cd05048208419fe080104718279c0a8a0361051681444247e052f02b98113c078e04e302ce8171407c60dfd01df80fd4083501198400823dc11c603bc8040c1f3402fa0a09067f82094212a0823040081e7c11ee075f04718279c0b0e0529077d849e424ca036102d4816740a8e081d01e183ae408e2048b03c780444144e0f6b03f88113424b90045839c81c3410b60e3f0498828241042080103cf823dc0ebe08e3008c801141036081d06968222c0a82059506c884b04050a059b0693814440b5e05ef027083dac26b603bc802ec24dc001a0163001681e7c2596075f04008238c03ea01ed007c8078410420217004c8216c19ae0223084a8208c141208f701108087c10fa01e9014180a44051a09e700198020400ba07cd04c18360404ae081b01c3833bc098e0e3b02d2848840fe1038780b181ce40e1a085b071f8222c104a12cb03af8078410420801047b80884043e01f504718203c0efe0283014880a3412b20387085b80e0c0fe20d2708b38044422a2054700158006c05de049701724131e103a081b03e6820941046082103878279c02fa047107ee813540a760523058e811d40a25025785048279c0ebe08010471821f4212a0823002e81f3413060d8104108161c0a520e69077d8498c24ca036102cb816740aae025704ac80e0c1a4d0257840e825fc0f9a0983041281ce40e1a085b071f824c410420801047b81d7c10fa080f062d83e4411c6070f039d8323c0efe031701e1811c41762048b04e18135405360f6b02898048c147e0031012ac001c09f5005d841281ce40e1a085b071f8282410420801047b8203c0efe0c21008a804a405de0119040d8222c05c2081d04c28150409960f4d012b83ae41bc202e7014e80a7c00b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x55f053d837ec0a7a0f1f00df8321204af023b029783b341a05019983a981d6c0202030903a884c440eaa0757086f844cc22d60125014b81d641a3a0de70134840bc08ca0d7e8016c24dc259606f5039283e4c140e06f303918323c18de00a303a8800b402c610e5024d84c5a005b12cb037a81c940de607230647831bc014612fb097681d44126e) (ReplayFast.packedGroup 1 0x6fe072e01bf0035838bc024a0295065a82db41a3a02d7013480ef6178202b880dfc31fc16fe0cf300df40e5e058e02c305b6802240f1e03598036838c2037f))))
def a12 : List (Nat × Nat) := [(6,0x1e20c005682a00f2059), (22,0xf106b83541920c005401e40b2018), (34,0x3801b00d406002a00f2059), (46,0x38183f01e20ed073039019c0cc05682000fa07403301900b804f026811808800e), (47,0xf1070835419a0c906002b015009804402140fa07903400e0030008), (64,0xe060ff07883981c80e106803381980ad04001f40f2074034817009e04d023011005200e), (140,0x64030016808403e81e40900380148064018005), (204,0x3f01f00ee06002c01580a8052027013009404701fc0fa079034015c0700340100060010007), (223,0x38183f01f00f107483981c80e106c03581aa0d006783241880c005a82bc1500a004a02000fe07d03c81d80d806803201800ae054026811808404101e00e006002e014808803c01c0090028010007), (247,0x6a83241580a804c023011008503601a008203c01c0060018008), (258,0x6a01e40b2057), (267,0x78839c1760b004c021c05c018), (298,0xf406e03601aa0d202a006402a005), (299,0xfc07083741aa0cc04001f40f4050026811007802d), (428,0x78833c17c0af01700a404e007), (451,0xfc07883b01a00ce056829011808003f81f40f2074034814009e04d023010407002c014808001c008), (459,0xbe83c419e0c005782a010006802080f007003001700a4010007), (478,0x17c07e03d01b00d5062025010007d03d01b009a03c), (484,0xbb05802bc15a0a6047010407e02e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16100d0805940322008900b6808ae00d6104c810bc1d4c0ea2075b086f81d94008a08a700808089c0396023b07aa800ec1fca0757019283d0c061208b505b381db42622075500d882b8c11be08db04598228403ff01ff096080e5c151901ff83b280c940ea6023b03ad8040406120751011382d9c0eda131103aa82b8c141210df039181bcc0dea074f039281d740ec6014700f2818cc0ba6055d02ad8151c0a8a052f029680bdc234e0b3708bd8124c058602cd0088813e4035607590281814140b52119480f2c077404ea006b0127832cc052501cb83a9804040ea2076104bc84a9c047e0fe507aa81d5c0076005f819283d0a008b075b018481d44044e113307e3804940eae00870192800ec1e8607610016c242c0781000b896581d740e9e0937037a81c940de607230647831bc1f32084d005181d441f2e0c9106dd800340eb610df03a9800cc140e0f930016808140eca004503b38072c03ca01e708af8002c051a029101418335c0446021f0110843942142109305b28126c0ec60a97080d8225c210211d7083d825341296076104478240c00be076b0318807fc116a0b67074581db40a8e10b103aa8278c1c2e0edb08938320c0b0a102280ffc223c0ea20223066b81bd40de60725039181d3c0eba0f970648836ec0eb6100b061b81d5c023e04610739817341f621129081881d54223e076c802fc1d84111e0723037981d3c0eb6075d0080807fc0476132100c5822d411b608df016582d9c05820b7f03b64002e0dea072507c98457c0eca0a0703ae81d3c0de607230647831bc1f32084d03a883e5c19220dbb03ad8437c0ea6005f049883f8409360889001b812cc0962105d0043804e40ad60567064b8002c0eae021303b5818c41d5a10e706aa814c406c20b9308718405a0427075b086f81d440ea600370043802b4052a088901848040424ae029300d883fa4116a0b6703b6806ee04e60135813a8413200bf06f5039283e4c22be0a0703ae81d3c0de607230647831bc1f32084d03a883e5c19220dbb03ad8437c0ea60a97080d8475c00be076b031883ab41aaa01f30447806ec026a08b50450822cc11b608df05b3845340aba055b03b681d8c0a8e05450298814d416320c7906208212c18960f9106278314c18d2016b0891844940eaa021308878063a042709e30120808e40466022d0807825a40b2e06110149406ee0c620751018080c3c0eda0b6702a183e84133a10830312839740c4605a303aa8422423610135844781dac0c620d55075681d740e9e06f5039281bcc0e460c8f063783e64109a075107cb832441b76075b07e381d5c0376116b094181d640eaa00c7080b8438c08aa046b01f582a3c07560fb1053b8185c0b020585029a804d40403040f03b1404d6111e0903044b82c5419460e9b0044844bc026a09c680ddc1d440dea06f3039281c8c0e9e075d07cb832441b76076d05b383e84132212d903b681d440eb60903044b830dc162a012107ad81e3c249a0754802fc1bd40e4a0f93054b8475c2036115f050381d740e9e06f303918323c18de0f99042681d441f2e0c9106dd81d4c0eb6030900808017c116a08a70450822cc11b608df05b381db42622075504f1845940ec601bb031883ab41aaa01f302ae8156c03fe023b02a2814c416320c7906208212c18960f9106278314c18d202a100b580b0403df02cb00c7406ee0ea6075b008080c240ea20b6703b684c440eaa09e3054b845940ec60a07086f806ec03fe023b08d582cdc22f60757016181e3c0222008903ac801b4233e044102f3818cc0ad60a75021b406ee0ea2075303ad8040403620763018482a5c22be0a07086f81c8c0de6074f03ae81d840902107b06ec812cc093a01bb00ee809d400d6024f065a838ba03bb0b7f015e80b14059a02d100538350c052601d784978074e04e6104c80ddc04040612023f0115840240402118f0044821ac00d611910826809cc052501b1811b800e41ea9005f83a981d6c0202030903ae81d3c0dea0725037981c8c191e0c6f07cc821340ea20f970648836ec21be113307e380494024e0297016381d5c01121007004383d6c00d60759001c81d54018e09e3025681db400be063107568355403e610170447808ec21c6045501f5811ac014e014d81d682a3a00bf09e3050383d7c1906104d02cb80a7404e602bd0149815ac1e81002d849b84b2c0dea072507c98281c0eba074f037981c8c191e0c6f07cc821340146000d03ad8437c0ea607510019800b40ece01d700ee8077c03a60769002f80a3419ae028701118087c044210e5085082aa4211a0483024381d84152e10110445840f4093e04a1001b81d8c1206014d03b5818c415c6052b05e38267404260e1702e083b6c1906058500b680934032201bb00d8405360ec2090303b481d4c0eb60101094e808ec024e02c500cd844cc1a060191045a8157c0ab6016d057181544209a02bd014e81db200bf0769037a81c941f260a0703a881bcc0e46074f03ae83e5c19220dbb0647831bc0eb610df03a98017c1fc20889001b8021c024a00ad00a681dac0c620ead0571814ac178e08b504ce82744037e0301018781db4219e10630178816141fbe045907aa406fe0ed60751037a81bcc0e4a072303a781d741f2e0c9106dd83f84006e008700928323c18de075b07e38047c0eae046102ed8185c0c260e0f050b843140eda101707dc844d4042d014d83b481d4c0eb60309008084a7422660b6d03b0822d40f1e0aa90673836dc257a095704ae816ec0b62076d008a84b3a00bf076903b381bd40e4a0f93050381d740e9e06f303918323c18de0f99042681d441f2e0c9106dd81d4c0eb60a97080d84234090a11d702b1812cc1f2a014d002f81dac15c6052b0744822d40eda030107e381d5c033305db06ba4017e0ac6056b024281da40ece0a0703ad8437c0ea60751039181bcc0e9e075d01848040400be07610447808ec1fca01ef07aa81d5c132a099704c682514128e0975001c82b8c1c32076d098881d540b4a0199046d8237c037d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6a103aa8278c0cc606bb00d8819c40d22130f037a81c940de607230647831bc1c560685034b8437c0cc2066f032c819340cf20f05034581d8c028e0f9d033f81a1c02da0493033e8389417820d29027c826340d32046507938136413e209ef032e80f840d1a0665020f819dc07ca05a90227810ac085a006d03528192c0cd606530321405b6028e) (ReplayFast.packedGroup 0 0x5b60eae0325008083d5400760e73035681acc1e8606890323819440cce))))
def a13 : List (Nat × Nat) := [(5,0x3c41920c005401e40b2018), (22,0xc005401f40f2068026812408203801680a4040007), (34,0x6a830015009804402140fa07902480e006002d0100060010007), (47,0x1aa0cd05a8290110085), (154,0x1c0c0fe07903b81c80d4064), (166,0x3e817c0bc05d82c815e02b), (182,0x70310007f83f41f60f007581f80f807a03c41c20da06c035c1aa0ce06403001580a804c022010a07d03901b00d0054028013408203801a00b805a02900c0030010007), (204,0x7e83701b00d506482d410a054), (216,0x2b015007d034019407803801680a4018008), (221,0xe0607f03c81dc0d4064), (223,0x2000f106f83701aa0c005802a014409e04e026010e08003e01e40d003801800b4040018), (229,0x3841aa0ac054026011008503e81a009804101c0060018008), (233,0x1c0c0fe07903b81a80cc064), (235,0x38181fc0f2077033019009602b), (238,0x70307e03e019c0ac04001fc0fa07903a01b00d0066032014009e04602100f0070030016808803c01c009003801800a), (242,0x1c0c1f80f8073033815808003f81f40f207403601a00c8050027811808403c01c00c005a02901100780380120070030014007), (247,0xbe83300d805c028013409400c), (255,0xe060fc07883981c20d806b83541980c005a82bc1580a8050026010a08003e81e40e806c03401900c0054028013409204101e00e006002e01480780380180070030010007), (256,0x7883841ae0c9057826009c018), (265,0x1c0c1f00f107083601ae0c005602a013007d03c81d00d006001c0060010005), (267,0xe060f107303841b00d706002b015009804402140fa07903a01800a804901c0060010007), (277,0x1c0c0e406a03200a404e007)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b1019d8368403fe07ad044e82614184207bb088e8049403720297096d8094c0112029305148222c12520ed705a78348202af049b050480d740ace056b01848437c11c6087d04988216c1322099d00ab81f0c03fe07b10086809e422a201eb03d6804940aaa129301328098c0112029f084b407fe1b420cf1087081eb203d708e3013c84544052e0d0a80abc274c1322049b050480d741276093903168150c0bf2002f017b8398409c207b107d382c0c021a0959090981eb200d7002d0498824ec1272000b007c8282403da01e100fa807c4001a0033049b81e740f2a079f08108238c21be030907c98126c10ee0889089982adc19ce04b3014b815ac0f420487003582d9c03620d0b00ab8240c0f46098506c8816c41a79015783d581e84047602ef00cf830dc1a06019100ab84b040abe07a302a380796034e02e880d8c1e7411c60931015a813c200d712cb0005800b412621021043b81e7411c60033000681e5422660123086f8049c03e2079f00fa824dc1272093b07c98126c19ce07a1094e82184006201e100f6803e4141204b301ae8121c156e056702b58457c111206f703938323c0612099104e98092418e201e5013f806c40a56006a80f2c0cf40f42093108108222410ee049b049d824e403ca090303d1834f40a82028502cf8165423860d2680f2c1e840476019f01848238c0ede0a09061b84a241a0601910469817e41e8a07ab04658042c138a02df00dfc3ce40f4501b182b581e740f2a08e3089980b1c052e0939049d83e4c0612093108e880a4c1d2a006b82fc8102c09e1002d8005807d403d201f10006800cc126e002d043e801ac19ae016d03de8207c241a0717040381d1415da08f107c982d9420f608e308c28446c2642082680b6c002c01f20a0900f0807d403e2009900ce81be41041006b8005800b410fa00f900f4807c4001a00330965801ac0f7a081f090681c540e2e080703bd82bb411e20101047180c24190e011f07e38048c024a07e500448021c1eb6086b001d81f4c0062032705788209c091203c08035c002c005a087d007c8282403da01e100fa807a403e2000d0019824dc2596009900ce81d1c0f0a0815041081c6c0e92080903df821640df2048504b38238c21be03090080815ac22660fc7009280b1c0fce0089004380c940076003907d482bc4132a0975041482b8c237211490991833e41eb6006d0035838640ff207d507188210408d60605023281bf2005b000b00f0807d403d201f103d3802640f49000b8006800cc126e12cb03ae81c940eb6074f037a81bcc0e46075103a983e5c21be0c8f0648831bc1b7600a30005838ac044e01df031a807ac03ce0767050481d94005a076b031883ab415c6052b045a8267413a205f905e380bdc0eda030107e3806fc0eae0a97080d80c940bb6045508b5813dc0eb2094d06bf400b6259606f5039281bcc0e460c8f06378002c1c5601e703b28077c0ece01eb031a81d44044e075d03a7824dc1f32084d005183e5c19220dbb000681d6c21be0753001980c240202002d07f082224006e1257004383d54116a01250175808ec16ce0b6d03b081db40f1e0111008a83b8424f2075903aa8084c0a8e038304f18260c04fe02ad0022c0ba40b5203de8016c00342596075303ad80404061206f5039281bcc0e460c8f06378002c1c5601e703b28077c0ece01eb031a81d44044e075d03a7824dc1f32084d005183e5c19220dbb086f800cc152e101b002282664131e099304cd8250c127e0ae305b381db42622075500168229c114208b3046d8237c0362016d011d807fc03ca091d02ce82dfc057a02c7016182db40112078f010bc01b407bd01ff896581d440dea0725037981c8c191e0c6f0005838ac044e093703a781d741f2e0c9106dd800340ea6003303ad8437c0146063500f58079c03be0767054b8406c008a099904c98250c127e002d045380c24020208a104598236c11be01b100b6808ec1fca0757033381a8416ce076d098881d540cc60bf9035e81d9415c606bb04a0819440c8e067d0504833fc1336098f033881afc0d22069f098781a540d0a06970330819bc0cb2064d033c83c140516027f0134846d40d6606af0356839cc09ee0bc10694813640a520699023283c9c0d1a068904f8827bc0cba0665020f819dc07c203e50227810ac085a05a502cb816a400da064b033581a2c0ec60ced03528194c028e0687033f8190a03cb0751011381d4c0eb6023b07f281d5c020201b1018482d9c0eda131103aa81d9415c610df00ff82d9c0eda0ae3011381d4c0e4606f303a781d740a520ee1096081d8c028e01e480b6c2d9c0eda0765057181d740e9e06f5039281bcc0e460c8f063783e64109a075303b084a9c0a520ee1011f815dc0afa12c1076a837ec0ec6026907b58051c123a01dc8016c1d6c0202030903a88089c16ce076d098881d540dea06f3039281c8c0e9e075d07cb832441b76113307e3845ac024a075703ac8379c005a0765050481d84254e052906db849e40b6a057702be829ec23760dfb02d78140c22c50045896581bd40e4a0937080d82a5c001a075303ad80404061206f303918323c18de000b07158079c0eca063505048077c0ece01eb03a88089c0eba074f07cc8213401460f970648836ec21be00330022822d4114e08a104598236c11be0ae305b3806c40eda131103aa8278c0396023b07f283d540eae003b019283d0c02da0217048e82dec0b3a0b7f015e80b1c058602c501cb82db4011200a703b181e3c10de006d0886807740dbe0ee880b6c4b2c0dea0725037981c8c191e0c6f0005838ac03ce0765054b81d44044e093703a781d741f2e0c9106dd800340ea6003303ad8437c203600450453818d40396023b07f281d5c064a010107aa800ec061201df03b3807ac014608b505b381db42622075504f182fe40d7a0a09067f82b8c116606bf034f81a541f32084d0145809fc04d202630357839cc02da098b02d284b040a5a046507938399a02db075303ad81d440eca01cb011d83f9402d9) (ReplayFast.packedGroup 2 0xabc07b403c201e90019824dc2596015705b381f0c0426027f01348099c0f5e01b703d683684220607b1044882d7421d2115101918341c024a124080dbc1f0c0f72056b01848437c11c6087d04988043421c207b10678826140f76111d096d8222c036d021383e181dcc0df6072903da81ee41412049b055b815ac21be08e3043e8216c03d6))
def a14 : List (Nat × Nat) := [(5,0x1e20c005401e40b2018), (22,0x3c41800a804301f40f2059), (34,0x2fc0fe07882f81600af053023810007f03d01d80bc02e), (53,0x1e20d706a830015007d03c81a00b2028), (171,0x3c41d20e106c035c1aa0d0066032418c0c506002b0150088043821010007d03c81a00b2048022010406002c0148080032008), (182,0x7883a01aa0c005402180f2059), (216,0xfe07083601ae0cc064830015008804382000f207702b00e0050019), (223,0xdb06b834018c0a80470138096028), (242,0x2fc0fe04001fc0f407602f013c09600f), (245,0x7c030010007f03c81d00d004101c00dc060019), (255,0x1e20e906b83241800b7056023811008704001fc08203801600a4040008), (267,0xee05f02c015e08e01700a404e007)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b83d381efc0e920747089d832340e360719042d83674006e0889041f814ac0c620809086f8208400d60301018782104219e106307ef802360b0a010307aa401ae0f4e074903a3844ec191a071b038c8216c1b3a0037004380494107e052b0318820841f26080907e38047c0fce010302ed8184c0c2e0e0f050b8431410820fb909168158c207900398005807840002074903a3807d403da00f90016820fc1d5a113b0646814ac126e071b00f8820841f2607a7043e800340f7e0809038c809ec141201e900198067402da0c87024280dfc22920e89042080c041f8e019903f340006001601f500f6803e4005a027b05048078403d201f10006800cc126e12cb004c824e41276006b043e800040f6e08010411823c40c620ead0571814ac1aaa099d04e8817e4178e09c50412815040a8e0301040e800e405060a630893843c42492057b075c81f34141e07df0088844a421c6135503f8400e610020301039c8216c0e1a0e3f001b823c41046093b049c8021c1f8e012503ef844d40bb60455077381f34141e061702bd8438a0003006b043e824c410b6093b049c828241f26049b0057843940966056b02b38121c06ba000103d98202c1dc608f106a3818c41d5a0889001b80bdc010e0c9700028001c0fba05db022a839ca0003049b0504824e412760f93025980d74090e00af02b3815ac00d610e5043e824c421be0001018080c4c255209d3017b800e41a8e008d08098210c1112003700438325c000a000703f5811540361008d8504802bc0ace0939049d83e4c22be049b02a1817e422ea0e61029583e9c01aa0fd9023781f5a007307c103e1814ac0bf10001886f8126c14120939049d83e4c0966035d00578159c19ce006b08728457c10b6027b00468351c00020ae305b381c740e96078d040b8315c10560843077a8223c109a00db07cc81f5c191a0da106ce81fec0aaa11508000c21f404f60a09049c824ec1f26049b087283f1c090e056702b5824c413a6003904288214c10aa0889001b8323c010e0125064b8047c024200010003803d402060c7100ab817e4036203a700888045c18ea0c77042483114032a0da1087581fec0fb610e30883406560f8a019503eb406de0fe60da103e7406c6108607eb00cac176c1ce5003984e9821f404f60a09049c824ec1f26049b087283f1c0ad60931001c8047c0242010300ab817e420260111089a81c7a02af052b0277813b41ce607e8801cc274c133a0991043e809ec14120939049d83e4c093610e507e38159c0ad609310092804b422720e2f0043842dc00720cf108518450c17620bd308aa848c405ee08cb0817816840b2e101307b5809e4022201eb04908174401ba026f01fc809c40179008d886f82824093610e5043e824ec1272027b03e0818c41d5a0ae3029583554178e1027017b826440a8207c3085f807fc0f7603a703d881e6c22a1006b8498824ec1272027b050481e740f2a079f081081ea421be0f93024d8457c015e08770444818c41d5a0ae302958339c0ad6037f02b382f1c204e099104ce827440f42054103d580bdc0f460301085d80b8421c601b1014b81e5c1a16110902ee827cc13de061b02d680f82005b000b007c8282403ea01e900f880034006609370016824e41276006b03de8207c241a07a5040383f141f26049b047180c2421ca12568035c00b41262093b049c8002c01f20a0900f68078403ea01e900f880034006609370965801ac0f4e0821040481efc1f2608e3086f80c242266012300928049c011a0cd7081e82aa41052129d001b8042623fe09d3091740236101208e303d3821f4102a078503a381c641262085b05048495c1f8e008908ff82f440fce10b704638274c0646000f00ca848ba00d7002d04988216c001600f90504807b403ea01e900f88003400660937003580a3405060cd7005781c340e72077f040781edc1002079f071f823c4020208e3043e8088c043e02210444800dc02321133009380bbc253a00a507978206c047e052902fc82094011a099904c98266c0abe04bf02e28151c091e10cd064983b0405d20001091540236141200af040d814a40bf2082501b081e7c10fa01250046842dc100208e3049d824e402120cff09608157c103a0547087881f3413c6098308818171412fa122304e281e3c253d010980578206c0f3e087d039c8216c0e1a0e3f0400824c41322099504ce812fc098205c502478122c146e0c93000384b5c1ed604a902ce80c5c0f9a033b007281fc2015f093b049c83e4c1a65006b8016824c410b6093b049c8002c01f20a0900f68078403ea01f10006800cc126e12cb0035821f4015e080103d983b8c1f26049b047882224006e0ab70673812cc010e056b02b38200c090e029500568325c1a8e0c1b082a8001c021207dd0739809a409da04e702fc8203405f602930560809e40a1a033b03f6402be00d6002d042d824ec1272000b00f88003400660937047180c2402ae0f9300574055e0e1a073903db8495c1c7d00af81848003421be000b0471801ac10fa002d0498803e4141201ed00f0807d403d201f10019824dc2596049b055b8339c0966056b02b38121c06ba01570080844cc24ae0fc706a38048c024a012700cf80a5c058e0fcd0044844e4010e088f011d842dc007200a70441806dc15c60b670809808b404fe02690131802bc046e110308f782d7421d20d22811bc126c19ce0fcd025980d741262085b039581f2c0f8a115505a780c8c0a5a0d8909608157c1a0e07d102a380c5c12060f17044e83b72015f093105b38404c1412010d008a80b84015e0ec108f88091a045b0039011d8223c10b6029307af82b0404e60275082680dbc109a10d1068c8240410220213848180642036f093904988220c1912056b024d8238c10fa093b050482644133a09d3067880c5c089e114305d88043400621155045d848c4191a02f704e180eb4220203e504fb827bc173901578005803e4141201f500f8800b4093604b302438339c156e030900068437c11c6006b043e824c402ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b840380b3c007307a5083483d6c25ca07d28000c00b4001600f90504807b403c201f500f88003400660937013d800040e32074703d3820840e360749040481efc107e087d07c98437c0c620ead0571814ac2276099d04e882f1c191a0039042d8367411120037003580a3421ca0a63070b8127c0b0a0feb07dc843140c2e0103004cc2a94023d) (ReplayFast.packedGroup 1 0x3d61bce086707188446c186d006b83188201c0f4a054307d0801ac22d6128303fb81f4c01b705f3006ac11cc23a9))))
def a15 : List (Nat × Nat) := [(0,0x1e20d506002a00f2059), (22,0x1e20c005401f40f2059), (28,0x4a01fe0fd07d03c41ae0d405402140fc06802a0104070007), (53,0x7f83f41e20e607203841ae0d406002a014408504001e40d005401c00c0040007), (70,0x1fa0f107682f41580a8034010407002d0148090018008), (76,0x6002b010006c02080f0070030016809004000c), (87,0x7403601ae0d0064828810e048), (106,0x8003fc1f40f6078837816e0af), (109,0x8003fc1f40f106f035c16e0af), (122,0x5042500f106a033017c0b705781a00a803801800b80520270100030010007), (132,0x7883841b00d606a834019c08704201800ac004), (219,0x6b8330192088043813006c02e), (265,0xa603300d804f026812808800c)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51507138121408fa0aeb09658002c03d20f01024a839141206049d024384bcc1412105702b78457c11c60309097d827ac126e006d047982f64111e023b08f18067c03220e950101805bc0bf20361066d8040c1ed209a104d3800ec09f602e105868055c0c16134707f54055e1ed2003b04de826ec19b60aeb047180c2413d600b709a181cbc269612348081c336c061208e305ec80bbc111e08f304818411c209209bf04d6827041e620063063884c8405c2089900d28069c161a0c75007f831dc05c600f98424802a61e920c448036c000412d6051507138121408fa0aeb09658002c03d20f01024a839141206049d024384bcc1412105702b78457c061209eb049b801b4115208f9047684254161a0be5066d802a4134209bb04d382694135609bd0378826cc26860f9d09a383dac023600f90397839bc069e044506fb8173c25ae0a95020e814bc04f2010705b68462c033e02ef07358062c23ca05c4807cc00040ade09eb028a84bcc11f20485047682c3417ca047d05758121c12d608e300f480c2401f60b6d007c82b2c020612d6808dc26941346078f008881ccc0bde0371021a403e60002056f04f58145425e60be50242811f415d6048704b5807a4259600f901a98376c209e0103007a403e6058e029700dc804ac04ce048502b7827ac17ca0cdb084a8228c115e047d0575807a41c8a090307878411c20920ff3024382824126e00cd0015800140006115b064c80ddc183a0103007c813ec0b16019702e48171405760d0f02d480b4c03550103814b8067c13d6052f0276839ac1bc60bc505608343a0153000104b5814541c4e048502b7827ac25e612cb00058457c141210570243811f41e020495024e807a41c8a006d047c823b4161a0be5066d82fe40d7a1095035d8198c0d5208a3032f819fc0d160aeb0344819ec1e1e1047082483fcc03c20695034881a0c061206bf097d81a7c0d2e130f032b819bc0c9a0937033c83c141ed209bf04b98270412da096f04b8826d426860687032e84d1c1ed604d70347803fc0cea00a9033381c0c1cde034f09a9811141bee05cf032880e64079e058b0359819b41ce20a95023c81ab419b201070203810340d42064b013c80f840ca6067103328191c0d5e05a90352818fa0153097104b680c24000209eb007d82db4015200fb01338135c12e2096d04d6826fc11c60309028a84bcc000209eb02338353c079e058b08e380d4c1d2a0203007c403fe12e2096f03c78044407ca03710383403e604ce01e90095832b4019a002b00048178c01eb05c9027d401b615d608e301848145425e60a09097d8000413d6006d02c1818c415c6052b06fc8171c132a05f9012c8338c19b60b3905748098417d9006d85758240c1e1e104708248238c03c201e901848145425f612f30000827ac126e12cb001c8336c00da09a104dd826ac137a06f104d98405c26860f9d001d802dc0e5e034f05658111407320e49066c80e2c152a116709a3845440222027900f5800741ed6019f01778322c25ae088b0297830dc0316019301568069405c900b7801d84124208e09ab04de826cc13761017037883c3c11c603090133803ec023e012d016384804010e089f044b822641916000506498092406a60f2d01cc8392419b20a950056c046c04f2102a8043c0c2401f6011f00dc8240c267e131c801dc26cc1356003a8036c336c15d609030471807a40612051509798000413d60937086183da4137e09c104b6825c426860063004381c0c069e1353003680e64079e0e4902c5814bc19b20107054a8459c023e001d00cf83ad41875008784b8825b4000209eb0043802a6069e0acb0044c1044079d0087847180c2401f6011f0133826d412e2096d04d6826fc1e1e1047082483fcc03d2051509798000413d60937023380f2c079e057902c58471c06a60f6b065683a54040611bd026b800ac000a0009027d8456c0b92089702f1401b612e2096d04f580d3c15960e9f01e78103400d712d707b54018e136a09ad001dc21dc10e2115a801cc2bac06120a0904f582d9c0c5a054302fc827440a5e04e10016817b41dda0ff1073883924069e0ae901338471c22f205be8016c3dac1f4e000d82bc8171a00170dc7054b81d7c090a0e268000c24dc0066000d0005807c403d201f500f6803e41412002d000081ef4103e120d038b81e940e8a0839047883e4c22be087d031883ab41aaa0039049883f14093600af0444800dc21ca04b3082e8159c010e01390873814c4192e03610002827140fca10e305c9400e6001600f900f4800b40002083903188201c11c607a5043e807d403e2120d049b81c5c0e8a081f07c98457c001a07bd047881dec0e2a0a0900f081a5403da00330965819341ed20c8708eb800e4051a0291066b8088c21420b65083d8253412961185088d8209c2016088f03f2830dc023e01030739817341f621129081881f4c223e083a801cc207c0e2e074507c983da423ae071503bd8321c1072063108af81e940f7a08f1040382824007603010187820ec16ce054307d08267400721083005b818941cba062302d181f4c21120da8801dc207c0e2e074507c983da423ae071503bd8321c107206310360835541d5a0743064784c3c22be07a503de823c4100e081303c181ae41412069f0348819640cf20fc703f2801ac0d7a083b08b584a0c0cd607f703e98031c138a10e3022a80fac08d606b7054780eb407560f6b07d8817bc0c3206170358846bc0b020535026f8209c0d32068d044780224023e0121007f8045c18e20c75063b82124188a0c4907c78313418ce0c6907cd81a1c00c6056b001d8264407aa0e8b0282810d200c70827040f82d940962082f08c28446c093a016b01078018a007705810344816140d5a065b0235819dc07d60665022a819cc13c60663033383c0c11e206970341819840cde0f0502b5816b40b6e06b3035380f7c0d52006d06f38194c015a00a9001d819441afe0d7704a580c9c0856067d0675819140c96068b031e402260fa607a50092803d40111) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x45302cc817c4079e09f907294012625960001028a8002c11c601e9018484bcc141212fb04f5824dc12d60e270780815bc090a0487023e8125415d60e450481801b415a608f3008082f64111e023b08f18049c033e02ef0052806441d2a020302fc80d8419b6010307b4826ac00761321044b80694034e115b0848801241c9207328036c000412d6) (ReplayFast.packedGroup 1 0x1958036805be0fbe1267013382d3422f608ed00b6c1e3c0f9a015782d08436a00db0b9902bf815e408ba))))
def a16 : List (Nat × Nat) := [(0,0xf106002a00f2059), (5,0x7883601aa0a904c0218090018), (6,0x8003c41dc0eb07403401600ad), (22,0x4001fe0f207883a01cc0e406802c015a0a2), (28,0x1fe0fc07883a01cc0e407083601ae0d506603141800ad054828813008804302100fa07903001580a004402080c0050020), (29,0x1440930430210032009), (36,0x1e20d706a832418008603e81e40d00590240104070028), (49,0x14408b0430210032009), (53,0x3a81cc0e406e03601ae0d505a8288128054), (54,0x2000ff078835c1aa0bb05a82c015a0a4051027813809204602280fc02c), (67,0x7e033818007f03e81e409e04d0230104070035018008001c008), (68,0xb905a82c015a0aa052023006a02c), (84,0x17ec1b40ba03f81f40f6042), (86,0x13605b01fc0f203b01c00dc06a026), (91,0xfc07403381800b005682a4144093044021810807f03e81e409e04d023011008203801a80c0050019), (122,0x7c83cc1b80d806a8348128054), (124,0x179c1b40ba03f81f40f6042), (127,0x5802bc15208b03f810407e02e), (129,0x3f81800b0054828813c08b04302100fa079027813409604101c00b4038019), (141,0x79835c15e0a904981fc08203f), (171,0x7f83c417c0bb05782b411c02e), (182,0x1fe0f106402ec15a08e024010407e02e), (183,0x7f83f01e20c806002ec1680ad054823810a08003e81e40d805c0240104070020), (202,0x8003fc1f80f106b83541900c005d82c015a0a9052028813c09c049023811808a04282000fc07d03c81b00b804802080e0058020)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23f02bb815f41b9602bd015080a8c04e602a901ab8011c1e8603210194800c4019e001d03f8839240ada056502da848dc1ed602f7013a80fcc05570ad1005d40aa6061208e303db82f64024e08f3049b846f41ae2002b014680a5204c3024d018481edc17b202c701308067c024e01010479821640e76070f07c18203c0efe0a0904f582d9c0c5a05f904ca8274413a602f70294814bc0ae6081b095f8099404c6088f011d84a740fbe00a7015c80d5c1e3a0325049680a84054a02d900a2805fc19960e25017c82ce41a2e091d024883e9c1ed60a9d00c68170c12060a3500ba40936061207b705ec80b1c033e01270080823cc10b2073b03878203c0efe0a09041282d9c0c5a05f904e88274c05ee052b0294814bc0ae608cb040d84afc04ca02630447808ec253a07df005380ae41e3a092d030380aac028a02a9068b8246c031901eb802481c3c0e1a073b039c838ac191a0c87049b800041f060a93096581454001608e300f0807a4061212f3050484bec13d6035104bb8180c02de06bd0412807ac11e60bd90126804b4058202ad03ef814cc064a0df10248808b4058612d707b5815e4059e0269027d81354138a0453028b40b3e061208e305ec80b1c052e023b0080823cc0e1e070d039d81ce41c560c8d06dc827ac166e02bd09008080c05460295000c8224c051a132101698243c178a0d0a8161c1f7c0a66073b03878238c0a4604ed02b98271404fe045306bf810740fe203f1006ec044401b902c18504827ac0b060631075682b8c0a560d550372816fc13a209c502b483af421c603d1030e80ad6074a0fea8156c099c061208e305ec80b1c047601010479828240ae60d3f015e8480406c202030151809cc052a0019014640a560efe01f506228212418ee070f038681ce40e760c8f061e8203c18ea0f090638831a420da0e548146c224c1c35027381848151c05a60bc70319848da03eb080f062d83e4424fd01eb854980d440e76070f07c1827ac03d608ed03e6807d40482056501ba80e6203eb01eb047681f341526097701a881c3c0e1a073b039c838ac191a0c8707c18002c06120a0904f5807d404e60533019284a3c1bee0df103f8808b424720633017b409ce00160a93039d81c3c1f06070d039c838ac191a0c8700fa807ac11da07cd0331823e404e2060304bb80d440d2a08e30184828240cae09eb0326809cc0922094b02468124c045a067b095880a340af20f6b026b813ec0b921239082781fc40b6a05ad01b882f1c0ab6053b04e981ad2051b069b03448191c0cd202670355841dc0d520271035d8197c17f203510328825dc0e76070f07c181a440d060309035f81a7c141206970987819bc13d60679078281a8c24a203cd05e2826c413a60d8101d080e8c07ae06b3091c8157c258203d501ed83dac0cb60677033581fc40d160ced032a81a9c09ae05ef034381a3c09f606b1052281994086a0639028481a0204e7126703e6809c40c06097701a8821640e76070f07c180c24141209eb06f884c7c0642032902bc815fc1ed604d7013983a5409fe05c9091c8413c0fe205b502d68466406e2036108e580bda04e7058b013380c24238e0bf704928013c028a013c80f5c2a4c04e2070f038681cec0e720e2b06468321c1f06000b0126807ac0481027182c1818c415c60d5504e88492a04830a9301a881cec0e1e0f8304f581f7c0482026f8192837c2049b03510471827ac0aca107301cc81fc407020247800e8459a04830a93024881f7c064a053304bb81cec0e1e0a090116808e408a609c5026a814ec0a4612d707b5815e4079a0a3b051e82c72047303250299838e40af20f6b096b8173c0a46041d01f78271203ff08e30184827ac0b16023501188356417320bc500838047c052e02c700ff408b60e1e070d039d81ce41c560c8d0643827440a8a036106d88267c09c2081d04e5849cc0a2101ff838781c340e72073b064781dfc258a09c5061f813540a460c43027d809a41a160275068a407ae0c06097701a881cec0e1e0f83047180c24141209eb09338099c023e02c70900807d403d605330192837c409220493011683a540406019701b084b5c057a0f6b00ff815e4138a0e39011bc1354083204fa8116c0c24023e02c700948099c13d60b4d08e380aec04620d5905e28104424721237055381fc406f60df7078981f3203d7073b038783e0c03ea09eb00f5815fc0922131f06f8407d606a2030904f58159420e6039903f880e04003a117080f5c282411c6030909338047c058e097701a88099c087203610301848040e1e070d039d81ce41c560c8d06dc8323c1f06080f03bf827ac03d60df10249807d404060197015e80a8c03fe022304d88274c1b020c6902ad8157c2582089d0629818cc0a8e081d062f848dc010e0f8f016a821b4194e0f068111c282413d6117f017b818cc0b6a104e80ffc1c3c0e1a0739039d8323c101e077f047180c24135e09c305cc831c418d20579062983dac18be04d707c7813ec189205c90622848dc109202d50169831dc18ea001904498329a03eb030909338047c058e026704bb80d4413d60b4d08e380aec046a023105e284944173212370463809d4030501eb81848099c11c6011f01638480402560123038781c340e7607390715832341b72077f098f80ca40af2058b00188033c1ed60b4d06e580af4003a0019010180a8c0fe201b186618065607ee00ba80b7c145425e60603000080d440e76070f047180c24141212fb049b82d9c0c5a054302fc8264413a209d30295814bc1c26019500b7823cc02020bd9011d815cc169a012d0163809fc04d207df015c80c9408a602db06bf810740fe206e1006ec007401b9016f84bb80d44061209eb05cc8162c02de019d85cc815fc0af20453022e80f3c0b3205f104fc827f40c4d01958297814ac0c5a060301a881cec0e1e0f8301848065411e6010105ec808ec0ae60b4d0163809a40fbe02b901928114c0c0e0df1020e80be4092209f708a94065612ee0351039d81c3c061209eb05cc8162c0329) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xccb068b82474153a018d04818207402ea04bd006e83dac0ad203990724801d4048e07f0806ec1f7c0efe03ef09aa802f401ba07f08067c00040a2a12f3097d807a411c6024d018481edc17b202c700958048c020208f3038781c340e7607390715832341b72093707c18203c0efe0a0904f584b2c04ce02ad02b983d7c1036036104bc83d1c254e) (ReplayFast.packedGroup 1 0x7581638067c025a01010479821640e760f83040781dfc03d205150979827ac0a46052f0296815cc138a0d85015c809fc04ca0263015080a7c054a0f1d00628051402fe))))
def a17 : List (Nat × Nat) := [(58,0x2820fc07883741ae0d506603201800b5054829014409e045021410007f03e81e40d8059026812008203801a00b40500250100064018007), (103,0x3f01e20d706a83201800ac04281f40f206802c812008203801a80a0032007), (183,0x7f83c41ae0d5064030015a08503e81e40b204802080e0032007), (202,0x9903cc16e07201d00d8066022), (206,0x2000ff07883781ae0d505d82d41600ad052028811802c), (216,0x7982dc0e405a01d00d806602200f007002400a), (245,0x1e20d706a830015a08603e81e40d00590240104070028), (250,0x623064016809003a), (255,0x1f80f107083601ae0d5064030015a0a9052028813c09c04a02300fe07d03c81b40d005c02a013409004101c00c0058019), (273,0xfc07883841b00d706a83001740b405682a414809e04e026012408c04502200c004101c00d4058028), (278,0x7303841b00d706a83401900c5058027c11808804301800ac048), (283,0x1b80db06c035c1aa0bd05a82500a8035), (284,0x7883981c80e106c035c1aa0bc05a82c015a0a4051027812408a042815006802c), (288,0xf107303841b00d706a832015a0a905102180c005602a012006802c), (291,0x6002d80fe07902080e006e0300130080032007), (294,0x7883841b00d706a83201800ac05482140fc07d03c81800a804802080e0050020), (304,0x3fc1f80f107083601ae0d506403001580a905102140fa07903401800a804802080e0050020), (311,0x3541880b505682a4110085), (312,0xfd07883841b00d706a832015a0a9042818009002c), (313,0x1e20e106e03601ae0c003f81f40f607903401800be04101c00d4060020), (326,0x14104f01fc0bc041010007c02c007), (330,0x64028813c05a02400e803c01c), (340,0x6403001680ac04f01fc0fa07903601780b4059024010407403801a8090032007), (341,0x16407203501980c804201d00d8066022), (342,0x1f80f107083601ae0d5064030014407f03e81e40d0060026812008203801a80b4032007), (346,0x7e83d41cc0d505d82b41560a2), (353,0x26c0fc07083741aa0c8062830015a0a404f02500fe07902c812008203801a00b4032007)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23d00b581d8a011f06f5037981c8c0e4a0c8f063784bfc047608f304858371c0612029d0294814bc011d015f8965824dc00020515097984bec009201f1054b81bd40de6072303928323c18de12ff0485801b412ee0351080d801bc10ea0dc700f38282413d6015f01b08088c116a08a1067f84b04133e055b02af81d8c0636063302a38051c045207570152c14cc2521022983b180d441b8e030904f5848e40eb20e4906fb844640b6a12ab098f8124c1be10223850480d840dea06f3039181c94191e0c6f097f8242c00da097701a88371c0e9e075d0184827ac053a08ed03aa8088c0eae0533019284b5c251e0df706f88405c05ee075902488124c09aa0633013c8052409f60299013480a4a0447029d047681d5414120361037a81bcc0e4607250647831bc25fe090b0036825dc06a20dc70184827ac054a02230947837dc05ee07590319848e2044706f5037981c8c0e4a0c8f063784bfc1216006d014e80a9401f60267047681d541412036104bb80d440eba074f07cc821341b8e030904f58466c0446057902bf8162c0452011705b680a5c058e02bd06e580a7c0582049300978413419020275064280a4c05a704d70167c172409fd02c180b4821d402c212bb043681d8c1c66028c8152c23b40eaa08a3037a81bcc0e4607250647831bc25fe090b01a8821d41b8e030905048274c064212c102ad8157c1be2076303198151c09260147091c84aac223207588111c03ec0eaa0a0901b0825dc06a20dc7037a81c9413d6119b01118162c1386117b008881d641c92037102d681ad2053b06f5037981c8c0e4a0c8f063784bfc1216006d06e3808740eae0325096b837c40922049300a4805a422a2113503ac837dc0ea90149843a8282402c212bb00a481d8c0a8212c104c8813ac051704cb0137c16541ed5021d850480d840eba074f037a81bcc0e4607250647831bc1f32084d042380c2404ce00fb008f80b1c0432020300cb80af405460273010e831d418ee084906228094409860b69058c409860d260c788128c26bc13620f488114c2824044609c302614087602d2090b043a8224c022e0ca7061b821b4030f018700b040866061200fb008f80b1c04ce09eb097a82d3405760231014e82f14255a0275091b4057e009212cb00f882a5c0dea06f3039181c94191e0c6f028a84bcc25fe090b04bb8000406a20937080d801bc1b8e074f03ae8077c141212fb04f58148c0a5a015f045a8229c116208df04cf831cc18ee08490622808640eae032506f8813b409c2017f080b815141b6209cb03b1814440a1e0147051883d8a043305150979814bc0a4605290965824dc000212fb003681bd40de6072303928323c18de12ff04bb80d440eba074f07cc821341b8e030904f58099c01f602190192837c40926117907328162c17320bc507a480aec00c202d101494086601f6052f04f5845cc0432058b008a845ea02bf052d02978148c0dea06f3039181c94191e0c6f097f8242c00da097701a881d740e9e0f9904268371c06120a0904f5807ac04ce015f047681d540432128f080b8398c1b5d021983aa803ec0a5a052f06e381bd40e4a09eb08b98162c22f6078f008881d641c9200c701b8816b40446039f0886407ae0a5a052304bb80d440dea06f3039181c94191e0c6f06e381d3c0eba07570192837c4092604ed00bf8405c13a20db104cf81d8c130e12bb03aa805a41841017f822984a3202bf097706e380c2413d60267007d84bd4169a011f0927838e4046a0229011880b1c08220bc5015d82c14246e029d013a8412a028b052d029781bd40e4a0a0905b3818b40a8609d1017b80674173212f503ab401b60dea06f3039181c94191e0c6f097f8371c06120a0903b682d9c0c5a05f9045a8264413a209d3017b814a40a5e006d0479808ec011f11e305a6801d60926026f03ab401b60eda097701a881bd40e4a030904f5801b42336075702c5840a404ce00fb097a845ec11da078f0968401be10ea08590000807c41b8e12cb037a81c9403ce051509798282425f6093702b78057c02ba0f5d03b18225c00de07530479801d40eda008f0990822d411b608df00a282b8c019d01458242828240ade04b504f58156c2376063304a48251425dd00cf83a9808ec020208f3039181bcc0e9e03090294814bc1a06025708d38066c054202a3013380994253a0cbd078e81d5a011f048505048371c0ade04b5024c827ac0ec209790294840240aee057d07b58135c1bf604ff04a48172425dd0075847982d9c0bf208b5029484c840ec1006f82428145425e60a090000807c41b8e056f025a8126403ce030904f5824dc2596035104bb834e41ada107306ed84bbc206a0757019081d640c0206eb037180a2c0dd20633070582f941c0a00fb08bf81db41ed6058b00888135c22f60e95027f401260a2a12f3050484bec000212cb00058238c0092070d039c81c3c1c56073b0549832341b720c8700f581edc11e6006f0318814ac178e0541040e8225c26760071840d816042489006f80008145425e612fb00f48238c049a030903db82f64058e01270080823cc10b2070f040781dfc1412093701308033c0fbe0355019283d1c1036088f011d84a74014e006f04db826a406c204650297815cc0572026901328098c053e0d7f078e8332c0fe2001d00388459a00df070f049b800040fbe0f47040d8223c064a035501848238c17b208f3038681cec0e720e2b0646836e410b20f83040781dfc03c201e9028a84bec25e609eb003a84b5c018a027f01348099404c604f7078e8124400de091d02b28332c0732008f004ec0dd40f99006f810e8027405de080f03bf80c241ed6091f0665801bc0f9a03af004882314118602a3008580b9c05ca024f02a38086200df02ef009480c24112a01150170801bc04a20f3b040e832c401bb0e33005840316047602c7014b8040411c60309059b84804057a0203015180a540032028d02a380b4c178e06330685401d60e1e0937000081f7c1e8e081b011d8223c06aa03090471801d417b1) (ReplayFast.packedGroup 2 0x6d01a88406c10ea074f03ae80c2404ce022301b084b040ab6055f018d81d8c0c66054700a3848e40eb20e4901b8844640b6212ab0249837c4064204c304e2845ec073e046b0114c0454221902238133808ec111e0101047981bd40de6072303928323c18de074f03ae80c240a52052f095f845ec058e02cb008880454031e075903aa8031c1316))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x325059a8130c1be2049308c48337c04ca02cb00d080ae405830e8f00b040a76152e097705048371c13d6099f067f81bd40de6072303928323c18de12ff011d804041216) (ReplayFast.packedGroup 0 0x53b0cff014e81d5c0a66))))
def a18 : List (Nat × Nat) := [(36,0xf106b835418008603e81e40d00590240104070028), (54,0xfc07883841b00d706a830015a0a9051026010a07e03e81e40c005002080e0050018), (55,0x1e20d706a832418008503e81e40b204902080e0050007), (56,0x7e83c41aa0d00640214098048), (58,0xd505682a41300880428114068018), (71,0x1f80f107083601ae0d5064030015a0a9051026010a07d03c81a00c0054024810407002d0140080030007), (78,0x1ce0c8054829c09002e), (98,0x2820fc07883841b80d806b832014409e03f81f40f2074034018009a04802080b4032007), (103,0xfc07083741aa0c005602a413007f03e81e40a004d022010407002800f0070030004), (110,0x9703c41ae0cf037017c08e03e01800bc04c00e), (162,0xff07883841ba0d806b83541800b0056829014409804602000f206001800b0040018), (164,0x2900f207883901c20dc06c035c1900a204c01a00c00500248110030007), (175,0x3f01e20d706a830015a08603e81e40d005902080e0058028), (191,0x1e80bb05a82c015a0a404a023006802c), (195,0x2900c803401740a004d024811801a008), (245,0x7083741aa0d006403001600ad054828813008504001fc0d005002481040700340160080030007), (268,0x38183f01e20e106002b415209803f81f40f206802e013408203801a80c0040018), (270,0x1f80f107083701b00d7064030015a0a905102600fe07d03c81a00c004d02481040700350180080030007), (273,0x3f01c20dd06c035c1aa0d0060028813008f03f81f40f2060028013408203801a80b4038018), (276,0x7702f815e0aa05301fc08203f), (296,0xc4609d03f81f40f6042), (304,0x5bf05d0288074022), (311,0x3c81e20ef073039019e0a2), (325,0x3c81e20e607203781a00cf063028811c04e), (334,0x164c1f80f107083601ae0d506803201800ad0548288140098044021810a08003f81f40f206c03401800a004d024810808203c01c00b405002200f00700300120070028010007), (338,0xe106d035416a0b005782b414809e049023011402c), (352,0x2900c803f81f40f60680320140092044021008803c01c0090028010007), (359,0x7c83cc1b80d806a8348188054), (361,0x7c83cc1b80d806b8354188054)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x126f0878842cc152a0b0d03c780dc401fe10ab021a4000e00da0ad3028a8016400920cd700b182a4c0002096b055482bac2596000b00f48389c16ca0e4504818121c25e60a0908498415c22be08e300f080a1c05060291018484bec13d60937001c8000c003a0ae901a7814cc15960a590724833640716001b04b6825c4136a135301e78456c0af2058b00838103411160f6b073283a5425ad001b866d80164152a0111028a84bcc15d20533000080d3c15d609030471807a40612093707b482684137609a504de826cc26860f9d08ad84d1c11160f6b02e784b5c083a052f008382db4025a019f0163837ac23e602bb00158006c05460abb07964007615a60aeb04b58335c01f6001d04d6825b412e209b500318456c11160005003780d4c069e0dec8037c25ac13d60ddb00448413a003b00fb066d82bac19ae030904f583da4137609ab04de826cc007600b709a183e7422b608a9047680014161a134707b58046c16da012d0649848ec06a60cd901b88413c152a000980648037a0007006d0965824dc00020515097984bec00b20049066b8058c001601e1047182a4c12d60e2708af8282420ae0aa9024382bac03d20b6507228240c15a60039066d8424c050609eb04388225c00060ae901a7829641c920cd9054a8007422d10003802c8012402c6006d054984b2c000205150005807a412d60e27066b82d941c8a08970438824dc25e612fb00f08238c22be0a09082b82aa4090e0aeb048182b4c00720cdb05fc81af40cf6068903458424c050606af034180a1c05220309035f81a7c261e09eb083b803ec010e08f9047681aa4161a000304df825cc13820ac3007f84d0c0cea0b6d09a383dac09ae0031000482b2c082a12d68004c1a6c0d1e012b04b88197412e6068704b7826b4137e0663043881aec0cbe067f0000825ac03c2069500f481a440d5606b3034b8195c0cde09eb0965819340cf20f0503348413c08ce035306a78193c019a058b0015800240d420649064c8191c09f60377052281954183a03e503328190408a204290335400c606120a09029781564238e05be8001c01b400b20049066b8145402c600010549825ac16ca12f305048424c25960937097d8002c03c208e307138457c20ae0aa9024382bac03d20e450481800e419b6089704388021c11da0b0d047c822a401f60287014180a44061209eb07b482684137609a704de826cc26860f9d09a383dac02360b6d0091804ac033e02c70177847cc006204fb096b828fc209e0ff101a98151c019a02e500158000c0546028d080c400c619b60f6904de826ec268609a504d3803ec10e208e30184828240a5e04ed08e380aec1bc605c50151817bc219a0a95084880074042a0031000183cb2007309eb001c823e411da0be50586401b600b212cb0000814540092016300058238c03d20287066b80a0c0522030909798282425f609eb042c82594211a070d039c838fc00da07b70126823cc17b201270096801bc1292035701aa849a4253a00708037c3924073207f10039800741bfd006d802c8012402c60cd7028a84bcc00020965084681ce410b2070d071f84b2c001608e300f0807a405060309097d827ac126e035100b7841cc0732082503f8801cc003a011109388459c11e608ed004e8090200b3051509798282400020937096581c2c0e6e0ad503ad807c41002056f07a9401260a2a12f3050484bec0002093709658012403e201e7039281bd40de60723054b8406c191e08750637801bc00da07530479801640c620ae30295822d4178e054103b182414112e13210052c4c040ec1005983a98040411e60859039181bcc0dea074f03ae80c2414120059045a8229c114208b3046d8237c16ce076d00af81d5c06aa0f4703b0808ec04ea0b6d0093805a4037202c700528033c2582055f03b18151c028e01ab095d806bc049e012f00c08300a019f0753011d81d5c02020723037981d3c0612052f0067804bc1b0a02b9078e80a841979027586e380444022a075903aa80776087a111880afc2d9c0eda0a09067f81d4c020208f303ae81d3c0dea06f3039181c94191e0c6f07cc82134108e030904f58099c02be036109608156c18ea07630319831dc028e1239042481d64188a02c5011d8011c03fa04c3011e80944255d0047811d8099c020208f30184846341a7e004701688077404ea02928162c18cc1b8e06f504f581d8412f2048d07a384a9c0afa05b5099580a7612920e4880afc099c0ea60101047981bd40e4a03090294814bc0a5a0761011d84afc0446117b016281e3c02220115005381d640eaa00c701b884a7c1389005983a9823cc0dea06f3039181c94191e0c6f043a821641b8e074f03ae80c2414120bd90093805a4033e02c700af81d5c06aa032507a381d841216088f011d84a742642089d044b821a41126089503b1805840eaa054102d28124c025e04cd071283c74132a0975002c82d9c19fe001103b68130c0492018f06c2805c41979015f818481d4c17b202c7014b8049c020208f3043a8371c0e4606f303a781d7413d6026700af817e40eda020704858223c0476129d095f84c8424a6111f01ab8011c04060867044981d5425320e590105c459c0eb1020783a98040404ce030905ec80b1c02be05f903b683d7c11e6075d03a781bd40de6072303928323c18de0f9904268371c1412076104bc812341e8e132d0953808fc0aee057d015e8372c0542020707a180ca4237a0047064084134190a0275026b80b3c246d0207818482f64024e08f3042c8252416b211bd06b8800540416020680afc0c240a52052f08d181d8200db004900f884b2c0dea06f3039181c94191e0c6f049b8406c10ea0a97028a84bec25e60001097f8242c00da0583031882b8c0a560d5505e3822d413a20541083881d8c11e6008f844b84c8200db00490965807c4152e06f5037981c8c0e4a0c8f06378145425e612ff0485824dc2036006f043a800041b8e074f03ae8079c06120a09097d801b402be0101011d8023c116a08a1046d8237c0539) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbd908f18223c0476019f017783a54040601fd00c8817e406c20103066d83da400760c37044c80694034e1019015180ba20007006d028a8016400920cd700b182a4c0002096b055482bac2596000b00f48389c16ca0e45048184bcc1412109307808238c05060309097d827ac126e0ad30001818c40a560df905e3817e404ba06ef02848141c19b6) (ReplayFast.packedGroup 0 0x385548121c1c8a0aeb04818000c11e6))))
def a19 : List (Nat × Nat) := [(1,0x1e20e807083601ae0d506803381920c506002c01520a2044021810808003e81e40ec06002c815009004101c00a0040019), (4,0x26c0b605a81d807c03801b80d404c025), (24,0x3f01e20e807083741aa0c005802b414207d03c81d00e004d022010406a020), (35,0xe060fc07c033815807f03e81e40d005c028013c09a0460210104070035016808803c01c009003801800a), (36,0x78835c1aa0c004301f40f206802c8104070028), (44,0x78835c1aa0c004301e40b2040), (54,0x3c41ae0d5060021810a07d03c8164070028), (71,0xc003e81e40a004f02681040700300168080010007), (82,0x59307e83c41aa0d004c0214098018), (238,0x2dc16a0af0548290110028), (259,0x3f01e20e106c035c1aa0c005602a414409804281f40f2068030015009804101c00d4040018), (261,0x6002d813007f03c81040700300130080030016), (314,0xb5054829013007f02080fc050018), (334,0x7402dc1600a904a822010a028)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc4f0629831a4054202b9016380b2c16da018f03c780444022a016b03ac81d541e42076280adc31cc18ee084906228312c10960c41063c82c64136e0f490085c31b40572010b08d0405160542016b015c80496059a0d42806fc2d9c0eda0a09067f804040dea06f3039181c94191e0c6f03a781d7411ee076104bc812340a520f47025f80d84258204c503ab808fc0aee0763054183e8c024e023c8053c4b2c0002001b028a84bcc25f60937002c8000c152e06f503928406c001601e700248026c116a0b6703b68282419fe08df046d822cc114e0075008080c240de607230647831bc1b8e074f03ae815bc02ba0485025a83d7401be023b036c8029c0abe11bb028080c8409fe04c3036d83992014f06d9011d8040411ee0d03012b8067c033602a1014f80a8c16da00a70660804540d860090806fc12141412076104bc814a4201204c502bb803360dae0f6c804dc01d402020309037a81bcc0e4607250647831bc044e0873042c8371c0e9e075d047b8282417b2012700b48067c058e00cd0485808ec111e0c1b099083f54014e0057044e8225c10d20893044a81d5c0ec60755019283d1c0a8205a5069e8133402c2049307128265412ea0b67067f8130c0eda018f06c2824bc02e206c500488026c198200110124403360dea0761010383d1c0ead0075837a81bcc0e4607250647831bc044e087306e381d3c0eba0a0904f5825dc25fe06cb0485808ec0d9e088f003a822d411b608df05b3833fc133e076d006680d842582055f03b181b4401be053301928130c1be204930091c062c034212ba806fc1d8c00ea08b5067f8237c11b6023b036580404061206f5037981c8c0e4a0c8f06378089c1b8e074f03ae823dc0eae0267001a8048c06420329026182fda019b088f011d8242c0202030906e381c8c0de6074f03ae814bc044607570192837c409260e6506818095c04ca01a10160401d6121606cb01848089c10e60dc7047b84c8417b2086904338049402d20ea3003a80582009312cb00008006c0a2a000b00f38000c044e06f50392824dc20360a9706e38016411ee12f3050484bec13d6075301a8825dc009208b504538236c11be0b67067f8267c0eda00cd006f80d842582055f02ad80c6c0a8e02a5031981d8c0dea06f3039181c94191e0c6f03a984bfc06120dc703a781d74141209eb03ab848e40eb20371009180c84263e04c304e28162c0b5e039f0235808a402350123807d8051c1216035106f883d0c092612bb00b48388c047900df85b381db40ea6097705048371c13d6099f067f81bd40de6072303928323c18de12ff01a881d3c0eba05290297814b401be076302a08262413160d9104e282c640eaa0b99063c804540af2057f02c5816bc1882084b062583e44189e0c53063483e6c17ba04a3008d81d5c08a60238808dc0c2404ce00fb08bd4037e0a5e0529037a81bcc0e4607250647831bc0ea612ff0485825dc06a2030906e381d3c0eba0a0904f58037c09260df1019284c7c0eae058b0133803ec0872117b016380b2c022a018f03aa805ac130e023c806fc14b40a5e0529048581d4c0dea0725050484aec02d201a100c58162c1ab20b9900838398c16da00cf808a81d52019b12cb00008006c0a2a000b054b81bd40de6072303928323c18de12f303a984bfc1216005901848371c0e9e075d050484bec13d6093700ae834e41ada06d903ab80c84263e0267007d8130c0193058b07324012625960001000d8145400160a97037a81bcc0e4607250647831bc25e60753097f8242c12ee0351002c80c2403ce00030113824dc2036087306e3823dc141212fb04f5801240eda00c901b080334043a0757019284b5c1be2049102498052402d20165008f84544226a010703ac81d5404720de7021e815941f0900cd896582a5c0dea06f3039181c94191e0c6f00008006c0a2a12f3097f8000c126e101b04398002c1b8e0059047b828240ade015b07ae834e40ec60757044b8021a019306f5037981c8c0e4a0c8f063781d4c25fe090b018481d740e9e0f9904268089c10e60dc7047b8282413d6052f010c829c41a7201ea8024c1d4c028a05f88001c00040036051509798282400b212fb04f5824dc259600030024807c403d208e3001582a4c19ba096b071383c0422be056f082b82d9415520631075682b8c0a560487024e8391415d60bc704ca827440bf2090302a38336c060210ad0039823cc111e00c9005b83da400c602e10586803fc1d720279054a842a41c92036d05ad402de134200b707e0841aa01930001000d8145425e612fb002c8000c259609370024807c400560a9302b7825ac15520aeb00f48337422be0a09082b82d941d5a0e27024383c04093a0e4505718265413a209030295818c4178e054702fc8336c060210ad00398223c11e608e304f58160c1bf205c70119802dc1ed20063017082c3401fe10b3009080a0c1e4500b784718268400760fc1017083dac014b05970586401ce0a56063104718282413d60ad302c1837e419c605c7047c82ba400e60f6904b88018c1fb60e7501a98047c037201ab044f8225c22b6008980028324a00e70ad302c1826841f820f6b051c8165c1cea072d08578047a005708e305048216412660935003681c340e720823071f818c41d5a0ae302958355400e2087105e38265413a205f902a082714104a081d001580c041206089703db823cc111e100b061b81f7c22a2035501928176c08aa006f86bf81fc200db096502b783d4200930a09039281bd4152e101b000581dac10ea06310571814ac1aaa0bc7045a827440bf2054103b681d8c06020905044b8007411e6003904478402c186e0757009080d5404e90039837a81bcc0e4a072306478029418dd002b84f580d440b060ebd0700827f407a1001d884781d4a0037001b00f88078403da083d0410828240ade06f905874006e2596076700f18077c001500038000827ac126e12cb028a84bcc25f60a09002c80c240092016301418335c001601e90471801b41526096b071382d940005) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x55b063a81d8c0c660c7700a382124188a004703ab80d54064a010b00fe8130c18d209af04ba8314c1c4a0c4f024983e4425760c6d00b4807320217014506348314c189e0f9100ad826bc04a2010a8023c08ec0202030907cc8213411ee0a8300238057e024e01fd011e405760dea06f3039181c94191e0c6f03a781d740a52052f02968056c1f22) (ReplayFast.packedGroup 1 0x126044e0937080d82a5c1b8e074f03ae84bcc141212fb00248040400ea009b045a8229c114208b3046d8237c16ce0cff03b68029c01be023b00ae80d842582))))
def a20 : List (Nat × Nat) := [(1,0x78835418008603c8164070028), (13,0x3c41ac0d505482180f2059), (14,0xfd078836815209e04c0214058018), (21,0x3c41c20d806b83541800a904281f00f20600240104070019), (28,0x7e83c41aa0d004c0214098018), (35,0x164c1f80f807083601ae0d506803381800ac05102780fe07d03c81a00c0050027813408c04202080e006a02d014808803c01c009003801800a), (36,0x5a72c983f01e20d806b83541800a904c024811408604001f40f205902a0124082038014806002400a), (54,0x78835c1aa0d006482a410a048), (55,0xf406402f016a0a404a012006c034), (57,0x3f41e20e807303901c20d806b835419c0c0054828813c09c046021810808003f81b80bc054028013c08c04402080e0058019), (68,0x141042011006a02400c8030010005), (82,0x1e20ef075821810802e), (91,0x4001fa0f107403981c80dc06c035c1aa0d006002c0144093043021010007f02a013c09a04101c00c003200c), (100,0x1f80f1076833015a08003e81d00b8050026811007800c), (102,0x75036819c0cb06482a4092029), (103,0x15c09803f810407e018), (141,0x1f80c003e81e40d805c02080f8070035), (145,0x6603200d806802e014009e04d0248110018007), (146,0xbe83380fe050027812808c00e), (174,0x3f01e20e106e83681aa0c0054828813008003f81f40d8050026810407803800f007003000c), (175,0x2c984b41c20d806b83541a00c0051027810007f03e81800ba04d021010407803801a80c004401c)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ed09a183da41d3e0f6a8032c238c11ee0a9500328091a00af0a0902c5834ec0b7d0035857480d3c141209eb05b3818b40a86002d04e8817b41dda0ff10738810f4005703ed020f4007e06120aeb04818099c010e11c708bc82a2c19b500198001800e410fa0001000d8016411c601f1047b8145425e60a09097d8216400da002b038681ce41c7e00190318814ac00e20bc702a082074011e027103db400660002001b002c8145425e612fb001c807c4005603090504801b40e7208590386838fc0006087d0471823dc126e00190080844cc024e012d000f817e406c20825004d800d40476008f094e83f54103a0057004281f7c258200c501928274c04fe02690085400d60136003900f8800040036051509798282400da12fb000f817e4104a0361002c8238c00560019089980b1c024e0101018481ce410b2070d071f824cc03d20003047b824dc10360979024683d1c097e07df011f8099c006a0b4d015e813f4122e02a30148809cc0551009b80008006c0a2a12f3050484bec003e0361000c800e403e2006d039c821640e1a0e3f002c800ac12ca0003043e8238c03d208f7049b8180c0da6009b019284b5c1be204910047820740a820bc70068c4b040a82097701a8824d412660a0904f58264413a6017100c083dac0b2a0f33025c828f4138a045301e84023e1206008e804dc000400360515097984bec00b2003900f8800ac00320a0900368180c0476001f02fc8209411c611330163804b402560101018481ce410b2070d071f8203c0efe0003049b81f7c04ce003501568372c1ebe02bd006880a0c043e0221015181b1c1a960ad10364802ea003f0001000d80164007208e3028a84bcc25f601f1001580064226602c700cf804b4020203090504801b40e7208590386838fc12ca000304f5824dc0a52052f0296815cc103612bf013f809a4047607df015c80d54064a001f004d8209402170d4b021e835fc083e00df84f8811920137032502948206c0476052d049a824cc14120b67031682644132a09d1017b838940c0e0491024980be41a060fa704818243c0b86081d07998020e146a0590800fc00e403e20001000d8145425e60a0900368016411c612fb001580064226602c702948206c0612052f095f81f7c064a03550080808ec0572088f02b98098c04ca019f009681ce410b2070d071f8203c0efe096500f08000c13d6097700b7837c4104a04930161808b41a06018d048e8240c0d9a0e6c800cc000400360059028a84bcc25f6003900f8800ac06120a09003681ce410b2070d071f8203c0efe09650001821f411c601e100f4823dc13d60937096581edc12ee060300b78209401360361000c8267c2582055f02ad82274103a00df02a38231c06420a27068981f7c020e0ec701338021c058e086d00a58042c051a0197011a8358200330a090471800ac00da0825004d80d840f6e060304bb80d4412ca09350499827ac132209d3006f81504178e016500ad8227c111a0019019284b5c1be20491000f8135409ce09c500bf82e640daa0170800fc25941412006d03db80c941be20491096b8150406c20739042c81c341c7e04fb000f83dac04820579020c84032003f04a302888144c003e05f701a4400660a820bc7050480d840f6e0977018481ce410b2070d071f821f411c608f703ef8494424ce026702c5816bc023e0b4d0163807f4057a02a3014a80064022e0ca7010a809cc0996008302538326202cb08e300158026c0a820bc7050480d8400da07b70301825dc06a20965049a824cc13d60903048780594064a12d706f88124402e203cd00c082e641ed609c5051e828ec031f04d5058e4060613d6056502cd8171202e3057902d7805ae1ffe0f6a8082c0414040602b680b2c240c114a054105e38282406c207b704bb80c240e7208590386838fc10fa08e3047b81f7c24a2126701338162c0b5e011f05a68132c058e020300fe8129c057a02a3014a80064022e0ca7064c8020c04e5015b84998282400da070d049a81ce4191e077f0962830fc188607b70301825dc06a2080f062d83e4406120859071f8259410fa08e3047b827ac223e07cd02d28056c064a0b350947837c4138a0493026a80a6c09f6019f0163830dc04d2089700b283ccc0976019080adc1edc12ee0309039c821640e1a0e3f03ef8494424ce026702c58047c169a02c7061b8080c03fa02bd044980a8c052900df84998282400da070d049a81ce4191e077f0471800ac104a009b01b084b14187e0c4303db8180c12ee035104078316c1f220309042c838fc10fa08f7040e8240c112e00df04e2813540a76029b0163830dc111a015b019282cd425ae04fb01348059402160241050f80a9a0217030909338042a02cb07b70184823dc13d60197011a807fc043e0dc280adc1edc12ee030903ef8494424ce026702c58042e057a02a300854037e0e7208590386838fc103a0897048181edc12ee03510184823dc13d608cb05cc8162c01be088d008581f7c16ae128f009480516226a07cc8085c1ce410b2070d071f82074112e030909338021c169a011f0436807f4052a011707414037e0f6e08f70652830dc16ae00a7808f803ec0fbd009b8504801b40f6e0977018481ce410b2070d071f82594126a0933047b827ac0a46052f02968026c138a09d106d88267c103a0e6303e683084022a025307614026e0f6e097701a88259413d60b9902c582d340fbe032506f88012609da017e801cc000c0002001b002c823dc0a2a12f3050484bec126e12cb039281bd4152e101b0005821cc0092076b031883ab415c6052b06aa800e4116a09d102fc82f1c1216001d017b81db40a82088f018081d8c112e0c3707e9845440eae075901aa8176c1c510049800184b2c0dea0725049b8406c10e60001000d8145400160a97002c823dc25e60a09097d801240c620ae3029583554007208b504e882f1c1216001d02a084c8400eb089703b1401260002001b002c80c24259606f5037981c8c0e4a0c8f06378211c0a2a000b00f3801240005) (ReplayFast.packedGroup 2 0xeb4804dc2ba40612011f08a88041c1afe0a94800fc14bc06120aeb04818282404ce00fb05a68007c238e1179008f8015c113e089b02e282a2c0062019f01778154c03260b0d02d48336c158601a502cb842441ed20f6b054a802160bde0ff08038c2bac10fa08e3047b8282413d60897000f82ba4069e0035066d80194087a0d7f020f8114c134a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xae9001a80d3c19b6009b00cf80bbc00ae0ac307b4826941366041f08ad810f411160a95061b8064c04f2011100d28069c1b4900578296814bc15d609d102ac8456c00ae) (ReplayFast.packedGroup 0 0x6b))))
def a21 : List (Nat × Nat) := [(12,0x78835418008604281e40b2038), (15,0x7e03c41d00e607203841ba0d806b835419c0cc06483001600ad051022010c08403e81e40ac04f023011008203801a80c0040008), (21,0x7a03cc1700b705a8290128034), (26,0xf407883a01cc0e407083741b00d706a83481a00cc06483001600ad054828813809804a022010c08403e81e40c005c02b014009e04d02201040700340180080010006), (28,0x78835418008603c8164070018), (36,0x6e835418a0bb05a82c015a0a404a023006802c), (50,0x30016c08604201fc0f204101c00a4032007), (56,0x1f80f407883a01cc0e407083681b00d706903381980c005682a414409804a021810807d03c81800b8056027811808804101c00a4032007), (58,0xce04c006001e007), (65,0x3f01da0e4066032c15806c), (66,0x3cc1bc0d806b82dc126056), (71,0x6001f40f204f02681040700300168080010007), (83,0x5001900c005a02000fa04802080e0060020), (104,0x2020f207883901c20dc06c035c19e0b505682a414409e04281c00c004e), (111,0x3f01800bd05982b013803c), (130,0x17c07e02000fa074036013408201d), (162,0x2800c806002b80fe0790240104070020), (181,0x3c81dc0ea07203781ae0d0067828811c04e), (192,0x3c41d80e7068033c152070), (199,0x3e81bc0dc06d835c1aa0ca)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10b03ac8391c0ec6090509658000c0002095f028a84bcc25f6075b000d8058c126e01df00f38007c0bf2076d03ab81d840b0e010b03ac8391c0ec60a0904bf813cc097e048b007980de401f6036107f0821ec0612072303798216c13d600c50083822d4114208b1046d8237c0abe110302a381d5411f6011505b6804a4037202ef0058806b41e760d8b003b82454197d010b81848282413d61239013c804440ada0633077082f14178e05c7045a81bb411f20259075c403162596076104bf8145425e60a09049b80004000612fb000d8077c03ce0163000f8161c097e048b027981d6c0eae00fb02fc81db406c20fe1043d80c240e4606f303a78257c1262085b04f5803140eb20379072381d8c01e60107045a82284116208db046f8157c2206054703aa823ec022a043105b680a84054601290177832fc01620f3b078c4041e0eb60757007d824e40de6093b03918323c18de030907f081d3c0eba0a090080803bc202e09d306c08040e2206089d001b81d52020308a9042f82174237900f3819d814ec096e0d79050e8470a01df075b0077823b40eaa00f184c18305201df075b008f84b6c186e07550076c2274182900c5807d80c2413d61239013c804440c660bc5008d82db4178e06ed012d82f22003f06bb000d81d6c06120fe104af824ec127209eb02948148c0a5e052d03b08242c0262001f002d8199c0eae034f003e81db404ea00c5045a8236c11be00e70075c0de41be900e783a7824e40de6093b03918323c18de0c73063b82124188a076d07f081d84111601310485821ec0eb6030903ae828240eb20279007382c6418f20c4104258312c1f220c4f0629831a4054200d100d181d8c130a05410265813440b2a0f9a8073c1db41fc2076104458242c10f6075d04af826dc13020545019c833dc1e92047b00d183eea01a302a108f98083c241100c583ad80d3c13d60939049d80c240ec2001b048583f840262007d03b6809d40cea0bf9035e819440d0a067b034c8195c0cde0691034a81bcc0e460c8f063781afc0e9e075d034f828240d2e130f04af824c40cf20f0508f18197c013608f9047681aa40cc6075504c180dcc1bee017d032a82a9c1cb60399033681d640d66056502b4809e41ec20f6b03578135c0b9e068f0356813e40656040d0204819140ce603070332803140a8a033901e3815740c9604ab02da816c40cfe06a30353812940ec20689032681a2c0ec60f9d06a040316202e0d7d005bc0e7c0f31009b83b683f840ec2088b00988242c10f6075b01848282412be09eb0090805a4033e02970177816e41de6016100c583c6c0b16023103b1834b4178a0e4702d381d6404f20d5e803ec282416ce062d02a1822d4132a09d107098478c0339005b87f081d841116001b00988242c10f6075d03a7824e40de6093b03918323c18de0f99042681d6c0612095f04f58099c01f60e6502c5808c4178a005b03b68462c0eb20379072381d8c00e60c6906298313c1f220c4b04258310418f2007d010c823b40eaa0983051683054202d007d842d8236c11be0c73063b82124188a0b1904db833bc1e920ef3016480aea00e712010165847ca00b7075b050482d9c0c5a109d0618822d40eaa07630476801661c2a011e800fc14b40a5e05230294824e40de6093b03918323c18de074f03ae8282412be056f024d812d406ba04ed0270813bc202e001f03ab82b2c069e0453021e8111414b2041d04ac80df407de10c9058182b040bf5001f824d815bc1fc2076104458006c0262090b03ad80c24141209eb0133803ec1cca058b011882f14151605bf03b68154c2316051104aa84bc20037095f03af8002e09360f008001c0004126e12cb000d8145425e612fb002c8000c01de00e70078803ac0eba072503a781bd40de60723054b81d640eae0c8f01aa80c9418de000b03b5818c41d5a0ae306aa82d0413a203eb080b4002e2596000300008006c00b200ef037a81c94126e101b007381d6401e20dc7007682a5c01d6075701aa844640eaa089504768145400160f4703b08242c13d6039b01bd8079c03be0e3702b4815940ade085903a780a24051e00f3097d84bcc000e075300808223c00b6052b02978007a00b70755044a823b410ea0a0902fc81db404ea0037045a84b040abe076302a38015e028e0039812983882006f08ed061b83062003f088f0485821d42312118d059b804bc02b20f1d064e8326c00b608db000cc0cfc00490007837a81d5c1e8e076104858371c13d6035501cd80dec223206f3039181c94191e0c6f019281d3c0eba097706f88124c0032052b0003400661b8e032506f88124c0eaa0895047681bd41e8e0761048580d54141209eb02fc80d8425ae076d00a483dac04ea016702bc802c404a60245086681d8c01a205c28003c14cc073605230297813b409c21189020f82d4402fe0433080b815140a1d000380008006c0a2a12f305048016425f609eb049b84b2c000608f7001c807c403d201e10471821f400320a9304b58389c1e02115f02b78415c16ca0aa90243812741c8a0aeb04818007c19ba0631075682b8c0a560bc704ca827440bf2054702808336c060210ad00398223c05c200b7076e82c3421860f69044b830ec01fe003700908430419260ae90003800d60bb604fa800fc2bac12060487043e8238c141209eb01848007c15a61133011d8223c23c6019f068180644040605f901b08040c0e2209ab07b44007e0ade09eb000f81b741bf1001f818482bac1206048702b7825ac10fa08e3047b8282413d6001f02fc80d8419b60035002b814cc069e115b044580b84161a0065054a84544033e02ef061b8084400e301a5087e4019606e2003d821e80e72000b087d0471823dc01f6003d00028416a00af087d0471823dc15d20087044f822741b020d72801ac0c2410fa08e3047b8225c00ca0087057480d3c087a039d003e80dc4161a0c21008a8094c157d001f85758240c090e056f04b5821f411c608f70504827ac0a46052f0296813b409c204ef00388007c0069) (ReplayFast.packedGroup 2 0xb6d009480b1c05de00b109008362c1e760cbf003b4047e067604d5029d835e40a2205e7056083bcc053202928088c1d6c01f6076d01848282413d61239013c804440ada063305b682f1c05de054102a3836940ec610cd008bc090c0b8100c5896581d5c0a2a12fb0979824dc00020003000d8077c03ce0163000f817e40eda075b04af81d840b0e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x97f04bd8016c202e04c3046d803ba0163075903ad81d5c01f6026703b68282406c20309039181bcc10b60107045a82284116208db046f8157c2206054703aa823ec022a) (ReplayFast.packedGroup 0 0xb1808881d6406f20e4703b18047c0162))))
def a22 : List (Nat × Nat) := [(1,0x1e20d506002180f2059), (2,0x60021010007d02201040700350148064018005), (3,0x7883981c80e106c035c1aa0c805c02dc15a0a9051026010a08003e81d00d006002b015009204101a00a0030007), (5,0x7883601ae0c9054822010e048), (12,0x8b035c16e05601b0078030017), (13,0x7883601ae0a904c021c090018), (15,0x1f80f107083741b00d706a830015a0a9051026010e07d03c81a00c005602a00e0050018), (26,0x7e83701b00d506902d4128054), (27,0x30010007f028010407802f0100038018008), (28,0x33815c07f02f014009e04601f00c005e026), (30,0x7402dc16a0b00548298148088), (43,0x6702b80fe05e028013c09203e01800bc04c007), (44,0x60020009e04902080f00700300178080018008), (45,0x1f80f107083681b00d7066030015a0a9051027013008703e81e40d006002e00e006a018), (50,0x7402dc16a0b005782a4148088), (56,0x2fc0fe04001fc0f204f025810406e00f), (57,0xfc06602000fe07d03a016c0a004f026811007800c), (62,0x7f83c41c20d806b83541980c005a82c015a0a4051024811408003e81800b80500268110082038), (77,0xfe07883841ae0cc064030015a0a904c021c0fa079034017009203e01c00c0040018), (88,0xb260fe07e03c41c20dc06c035c1aa0d006002d01600ad054828813c098044021c10007f03e81e40e806803001580a004d024811008404101e00e006a0280110060018008), (91,0xf107783a41780bb05782b414802c), (98,0x1f80f106b83541800b405681f40f205902600e0050018), (104,0xfe06602000fe07d03b016c0a004f026811007c00c), (115,0x3f81e20e106d035c1980c005b02a41440a004e026010e07d03c81a00b804901f0078038018), (117,0x2dc16a0ad054822010e028), (118,0x5d82dc1600af056829805c00f), (119,0x1800bb05b82c015a0a604c021c10007f028013c0780380100060018008), (120,0x5d82dc1600af056829810e02e), (121,0x7203841b60d806b835419a0cb05b828810e056), (128,0x1800b403e81e408203801a808001a005), (129,0x1e20d0060028013008f046022010e08003f814008203c0100060018008), (131,0x7883841b40c005b82d01600ad053028813c098046022010e07f03e81e40a004f01c0080030008), (133,0x3f81e20ec07083701b00d5066830015207f03e81e40d006002080e006e035), (136,0xfe07883841b80d806b830015209803e81e40d006001c00dc06a018), (139,0x10007883b81d00d005801fc0de04f), (143,0x1fc0e106d83601ae0d505b821c10007903a01a00ac0500248110070008)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x1630c8f063781d6c0612074f03ae8257c13d607570133803ec018a090b00988222c0161
def a23 : List (Nat × Nat) := [(88,0x1fc0fc07883841b80d806b83541a00c005a02b41520a204f026012408a04381fc0fa07903401800b205602480e00500180090028010005)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2480 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2480 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2480 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2480 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2480 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val) < 2480 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val) < 2480 ∧ newAt (outRef (384+i.val)) = (384+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val) < 2480 ∧ newAt (outRef (448+i.val)) = (448+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val) < 2480 ∧ newAt (outRef (512+i.val)) = (512+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 24, outRef (576+i.val) < 2480 ∧ newAt (outRef (576+i.val)) = (576+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 600) : outRef (i) < 2480 ∧ newAt (outRef (i)) = (i) := by
  by_cases hp0_5 : i < 320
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
      · by_cases hp3_4 : i < 256
        · have h := routePg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · have h := routePg4 ⟨i-256,by omega⟩
          rw [show 256+(i-256)=i by omega] at h
          exact h
  · by_cases hp5_7 : i < 448
    · by_cases hp5_6 : i < 384
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := routePg6 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
    · by_cases hp7_8 : i < 512
      · have h := routePg7 ⟨i-448,by omega⟩
        rw [show 448+(i-448)=i by omega] at h
        exact h
      · by_cases hp8_9 : i < 576
        · have h := routePg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · have h := routePg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 600 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 600 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 600 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 600 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 600 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 600 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 600 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 600 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 600 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 600 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 600 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 600 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 600 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 600 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 600 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 600 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 600 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 600 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 600 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 600 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 600 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 600 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 600 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 600 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 600 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 600 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 600 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 600 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 600 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 600 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 600 → wantedMask (newAt (1920+i.val)) = get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 600 → wantedMask (newAt (1984+i.val)) = get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 600 → wantedMask (newAt (2048+i.val)) = get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 600 → wantedMask (newAt (2112+i.val)) = get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 600 → wantedMask (newAt (2176+i.val)) = get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 600 → wantedMask (newAt (2240+i.val)) = get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 600 → wantedMask (newAt (2304+i.val)) = get4 s24 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val) < 600 → wantedMask (newAt (2368+i.val)) = get4 s24 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 48, newAt (2432+i.val) < 600 → wantedMask (newAt (2432+i.val)) = get4 s24 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2480) : newAt (i) < 600 → wantedMask (newAt (i)) = get4 s24 (i) := by
  by_cases hp0_19 : i < 1216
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
    · by_cases hp9_14 : i < 896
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
          · by_cases hp12_13 : i < 832
            · have h := newPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := newPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
      · by_cases hp14_16 : i < 1024
        · by_cases hp14_15 : i < 960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
        · by_cases hp16_17 : i < 1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases hp17_18 : i < 1152
            · have h := newPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := newPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
  · by_cases hp19_29 : i < 1856
    · by_cases hp19_24 : i < 1536
      · by_cases hp19_21 : i < 1344
        · by_cases hp19_20 : i < 1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
        · by_cases hp21_22 : i < 1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · by_cases hp22_23 : i < 1472
            · have h := newPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := newPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
      · by_cases hp24_26 : i < 1664
        · by_cases hp24_25 : i < 1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases hp26_27 : i < 1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · by_cases hp27_28 : i < 1792
            · have h := newPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := newPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
    · by_cases hp29_34 : i < 2176
      · by_cases hp29_31 : i < 1984
        · by_cases hp29_30 : i < 1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases hp31_32 : i < 2048
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases hp32_33 : i < 2112
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
      · by_cases hp34_36 : i < 2304
        · by_cases hp34_35 : i < 2240
          · have h := newPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · have h := newPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
        · by_cases hp36_37 : i < 2368
          · have h := newPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases hp37_38 : i < 2432
            · have h := newPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := newPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi
  by_cases he : i < 8407
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-8407 < 600 := by omega
    have rr := routeEq (i-8407) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 8407+(i-8407) by omega]
    change Replay.Sat f (wantedMask (i-8407))
    rw [ne]
    exact good _
