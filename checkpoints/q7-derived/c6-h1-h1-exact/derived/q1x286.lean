import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2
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



namespace C6NextNew
open Replay ReplayFast
def refAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x17ec2cd0b4820515d021f093c5ac09401a21ed01dd1ec07ad04fc5660514184060c5f61698182036411617dc11417cc13007e813a04d817c05d023d08ec0cb0b6010707402c80b08104040c10207381cd073003c027823f026c1c507081c1000c17e05e8179024c090023c0fb03e00f7 else 0x6c19af06b51ac66abda9238707bf31fc7b9173060c2dd460511acc2d1170d411180c2637c846530a0d360a742a80884b06088c2260964b2a0970b29095c1ea31e01e831c81e631b81592be815c06381912c8c1212db811f2d9811d2d8c74e10dc8c6111873726f444b1cf48b209ec2d4) else (if page < 3 then 0x3814e12384ce0f3845b786db0d5635611e835711ec4d64d5b47ad38f6af5a8669d91482f30c3c30ecc42460cc3e4d58c3a3100c3f4da5b3328a0a22499096b27949e6279085723648db47888df479528f23791e46d8c6c91d9076c45ec7681d9d12d4771b320ad91e643bdb266c79b11 else 0x10544161061550555154f58b162a586d61657b95e2576d57a55c016a55b9562557555c6e2db37404900c40290096e25b363facfe73f98fe44b892e34e90fc23f18fc96cd4f293c95b814a70f060004f093c20f0a6cd0e3338c126b49b126e4df1b806dcdb6d69e1a6547ecda4381ce10)) else (if page < 6 then (if page < 5 then 0x3f48fd53f44fd45cacf123c5cf113c40e3559e567e61556735a0585859d188d59f0dda379963260f0d273464d16345d5f257d582361e587461c0c0c3054c0f3048c112d5d84260e983528aca2e5989756595d6675d7179a597d7525ee89ae5e78896225c8a422615ed5d807121c51687 else 0x68bd8e763998e84f953e24f753e04f7d3de62d58b162e18b468e9898627da1e6275376619d86b61a986c4d3d33b4cd933567257ef680d9f05f3d7d467057a867cd2b55dc577066199cf5a4968c5a3d9a765e99795a456905a2997d58e51d7474d1d5664516665318dc5f098a75de0fd3) else (if page < 7 then 0xf703d20e643890d8034d0ce032352594755105438505140b4fc53b54e9d3954e113704d812fc4ba12c447b51853978e163574c84310cb7a2ccca5b27a08e01dbc56011f02f909a419e526d49a5261a136909a15685da436911490523d48d5231a0c68fda0a50c543050b542f67d19f5 else (if page < 8 then 0x3724dc336e4dac3680d973420d053400cfb33d4ce93378cd53320c912bd0af22bbcaea2b88adc2b54ace2a90a96264498725fc968257c92824588f22234886220487b21cc8692180854208080f1fb07d91c2c7031bfc6f91bc46e41b6c6931a0c65c192462f103040510003f80fb83e5 else 0x2e0b242a24a7b29e80ab16a40aa169c1cf071c1c4070010503fc0fd03e80f6028009d025409202301e3046c0b76f89bde6f3944250754174ffd3fd4fe53ca4f193c24ef13184c4530d4c1d20e482920648011f7473d1cc47211c446f91a9456d1594559152453514644d4dd53748dcd)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x5e898926365769618170c60a5828609982260816f15ab56a55a916bf569952353a92954d794094fed3f64fd4c824e48c814e4138e4db4b774da93684d54aec2b993932b9536e4dacae44d613541f0c7c246712cc16d85b54a2d2d34aa92a44a4d28e4a28fb53bbc5b72cc85af02e4b27 else 0x4d0c145ae96485938a011c856c85b258ef044457917088ce27616501e452bd05197073c0c5c75b1889b50896065aa167f3ee05c5302c20651942cc0888b3f2698f2826a100d2f3572859510106889a216939a3668d184b68a184a60a982c687d8006899a1d68657065c097015c01902) else (if page < 12 then 0x52514746f8dbdd6f6dbd06f3dbcc6f29bc96f1dbc66f15bc36f09bc16efdbbe6ef5bbb6ee9bb96ee02913be500655245761cbc4482278ee75508fba0344f2159ecb0a052478c4d3164a59c554622556f55bd960e5bc97055bf55431818a4929457045acd3e152019b810e554534758b3 else 0x5ca7329c8a70298c05700544ab12a84a912a04a7129449a126400b017802b00a458c0220de834acd2a2384a7629d52c54cf133e4a6d27649d529e4a8122348948aa1c9534b4d993674d492cb4b2928547651d800284254ee13e84e3138b00c116945a14354fcd3f463f8fa76358ee5)) else (if page < 15 then (if page < 14 then 0x3ec4b3838e983947c4f2b6758fa9383422a1a98e253f94eff4d29460175873153155c334695411210d122a98fe947c042b05750115ac937b16fc4803470fb234840d209d400d034cccd00102cf34e00b602940a7057d8bc3778a111cc0f202be08b61de55906791a0d4a000690158494 else 0x4d255d82c0456d08acc1e308c8ac1c9ca78238c76061682942324b075aad6bc5abd5ca2a605d942a56115830ee915b0c4c3f881e216508c53eb08d01dc88be04d40bc66d8d2f60c0fab026446f3bd4faf3bdd65617205be0a4928847b95d2052c49230a8b3d0584e743f14e182ce5493) else (if page < 16 then 0x3ecc2ab1190de5404d3895bb4efe5b416d25b696c10e8d6ea2c00b0460708bb3bb570904282a75fe92d66914f2d5fec1100a810af1e48ee6293ca39529d64d5bd16e55b996b60a907c938f16ce590862b5aa42515bb96b81ce58690b250ae5be181a5b016f751359d767602fb3069024 else (if page < 17 then 0x350c6863514d3c2c24c1d32f96e35b9164b28e8cbf16e96441f2889c3788b422c940a65ba4bc85ad07551d605bb32c474d1d582005b3d0b9594d8595b116fa054964943282e357205960a607dd22e88b958256d80b90de35b4d0c90e743513110a383808c4d0e70df443209a337a96c5 else 0x1be636349ee27e0dbf11fcb6a1b1064d0108d8c)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0x7206a4021800b004e00540ff8021008a020c027804d05b209ac030805901aa00dc083810b01c206ec02d80a9015e012404980bb018e003c072805f058a04dc03b80b1002205c4086855b003a0274040812f033a02f415a81cd046e005c0378071022e01d403f802302ca09ec13c80550b860a3c0398005 else 0x20818b056e07dc014816f0112125c02b803f048602540a180c1053e081c006803d00960264034825f02b609f4107804702d6000c0008051034e08cc00d802f001200cc016809b00ca03740038031006a00ac01d8157002601740318019004a053c00f8067)
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2407601d8076007400a000400c003407601d8061010004f0114031008004600a403001b400401d805800d4034018c026017003700f407501b0064012403f00b804b014804c0150051012807100ec043002003801040170154044003803a011c01b008806500f005301340000168059 else 0x1d807601d807601d807601d807601d807601d807601d802101d802b01d804e01d807601d802f01d807601d807601d8076008c07601d806801d8012009007601d807601d801c009c07601d802801d807601d807601d8016014006201d806a009407601d807601d806f01d807600d8015) else (if page < 3 then 0x1d807601d807601d807601d801a01c0076016c07601d800701d807601d8076017c076012007601d8076010807601d807601d807601a407601d807601d8076007807601d8076005007601d807601d807601d807601d807601d8076002c07601d807601d801900b007600b407601d8076 else 0xe407601d807601c807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d801001d807601d807601d807601d807600a807601d807601d807601d807601d803e015c07601d807601d801301d807601d807601d807601d807601d007601d807601d8076)) else (if page < 6 then (if page < 5 then 0x1d805e001800501d807601d807601d807600c807601d807601d8076018007601d807601d807601d807601d807601d807601d807601ac07601d807601d8076003c076015807601d807601d807601d807601d807601d807601d807601d807601d8076017407601d8076019807601d8076 else 0x1d807601d807601d807601d807601d807601d807601d807601d807601d807601d803301d807601d807601d807601d807601d801f01d807601d807601d807601cc01101d807601d807601d807601d807601d8076019c07601d807601d807601d8076000807601d807601d807601d8076) else (if page < 7 then 0x1d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d8076 else (if page < 8 then 0x1d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d8076 else 0x1d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d8076)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x1d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601b807601d807601d807601d807601d807601d8076 else 0x1d807601d807601d807601d807601d807601d807601d807601d807601d8076006007601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d8076) else (if page < 12 then 0x1d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d8076000c07601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d8076 else 0x1d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d8076)) else (if page < 15 then (if page < 14 then 0x1d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d8076 else 0x1d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d8076) else (if page < 16 then 0x1d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d8076 else (if page < 17 then 0x1d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d807601d8076 else 0x7601d807601d807601d807601d807601d8076)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0xbe01f00d805fe01b00b803e100f806c01f1c04e00f004001d00d00500191c04e017007802000e80680291c04e017007802000e80680197403a015006dd00e806c02b0807403600d8d02680b401e00e006c02400ab603b00f806fb00f806c0176c07601d00df601f00e806e3009801c008003201600a00223009802c00e004001900b00523009802c00e004001900b0022c806402a00984032015004d9010806402f6403201700ae402e015004c5812c05600f006002e0120036e01f00b801eb80dc032017dc032017003ee01f00c805e20090018008002200e00600222009002800c004001100700322009002800c004001100700222009002800c0040011006002288084022009a201100680268804401e00d8402200f006c3811c04e00f004001e00a0034f017807c01f7807c01e007bc03e00f005cf017804401f7807c02200f9e011007801ef008803c00ff008803c00f3c02200f005de011007802fe011007802e1808c026007002000d0050012d00e803400b6807402200db402200d002da01d006802ed0088034017d0088034017080440120030010004801800924052011004c900c804401348064022009a4032009002d2011004801720110048016900c802400f48044012007c8044012007,0xe840e560e2a0dfd0d990d350cd10ca30c750c480be40bb60b890b5b0b2e0aca0a660a0209d409a70979094b091f08bb088e08600833080607a2073e06da06760648061a05ec05bf055b052d050004d304a50478044a041d03f103c30396036a030602d902ac027f0252022501f9019501670139010c00df00b200860059002c0000) else (0x50425b41094d0423f4108ed0423341088d0018008002080f80780380185d81ec07601bbb03d80ec0577603b015806e6c07601f00e006e032013005adc0ee03700bdb81dc06e027b701b809c02fc4082031008f102080c405304062029008f102080c405b0406202d008c101880b4053c4082031017c101880bc0230406202f014c101880bc05b2e05700f806002f015009801d2e05701b807c03001780a801d2c05600f006002d01500900192c05601b007803001680a80492c05601b007802d01500900192c05601b00780300168090019b405a025006ed01880b404bb405a02b006ed01680ac04b680ac04a00dd603b015802f580ec05e02bec05e02b005eb01d80b4057d80b405600bec05e02d015ca015003801800a404c0240044a015006801c00c00520260124a015006801c00c0052024004690148094013a4052027004e9014809c04b9c06e027003e701b80bc04fb80bc04e007ce037014809f7014809c00fb80bc052027c2041010806608084032011c204101080760808403a0118202100e80670810404201f8202100f80460808403e0198202100f80763c09e01f008003e01a00b003af807c03600f,0xd770d610d4b0d350d1f0d090cf30c8f0c600c310c020b9e0b6f0b400b110ae30ab50a870a590a2b09fd09cf09a10973094508e1087d081907b5075106ed06bf069106630635060805da05ac057f0551052404f70493042f03cb039d036f0341031302e502b8028a025d0230020201d401a60178014a011c00ee00c00092002e0000)) else (if page < 3 then (0x3781ac09e02ffe06f03580bff81c40de02fe206f03380bf881bc0d602fb6857eda159fa06d02680b7e81b40ca02dfa06d0328137e81c40da02dfa0710368137e81c40da065fa06d03580b7e81b40d604dfa07103681aed211bb4843ed210db403a00f007003481980c8048b403a00e00690330190090028f206902480a7881a4092029f207103480a7c81c40d2049f206903280a7c81c40d2065d206702480a7c81a40ce029e206903380a7c81c40d2067b08506c00e004001840bc05c02c0082c00e004001840b80580280083081740b2051af03780c005f02d015809c01efe05f02d807ff81840be01fc205f02d807eb80dc03001740b40540260073e817409a01dfa05d02a8077e81740aa04dfa06102e8077e81840ba04dfa06102e8157e81740b601dfa05d02d8136b2151ac03600c005902b0150090018f20590248067c81840b2019f206102c8127c81640aa019c205902a8066a00d003801800a204e02601238814409e04da785069c0ce02f014009e04a023003be81b40ba04dd205102481168213ba084de8212f,0xc5e0c300c020bd40ba60b780b620b4c0b1e0af00ac20a940a660a380a0a09dc09ae09980982096c090808a408760848081a07ec07be079007620734070606d806c2065e05fa05cc0568053a050c04de047a044c041e03f003c2039403660338030a02f4029002620234020601d801aa014601180102009e00700042002c00160000) else (0x3401400910470230110010d0058024411c08c0440043401600a00488238110010a104882341134209104782264411e08d044ef833c13e08fcf057827c11f9e0af048823ebc13e091047e682b413a08dcd056824411b5a09d0488237a41920a9044ec8324132089c80540240112086042002324152099044e482a4122089c904c8244113520990488226fe17dbf8506fc0fe04001fc0f407603700fafc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafa179be8506f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f3e81d40da05dfa07b0368177e81ec0ea06dfa07b02d80efe81ec0d603bfe07d03d80eef2141bc03e010007903b01d00b0038bc03e010007903a01a00b0038bb85a6ec0f603f01e00ee072033015bb819c0ae037fe07702b80dff81dc0ce037f207703380dff81e40ee037b88506e00f004001c40dc06c03400c2e00f004001c40dc06c02800c3881b40d2051e206f0348147881bc0da051e206f03681a6de169b78576de159b78436de109b703b80fc07003781a80cc04eb703b80e006f035019809c02efe06f02780bff81bc0ce02f,0xe3a0de40d8e0d380d090cda0cab0c7c0c4d0c1e0bef0bc00b910b620b330b040aae0a7f0a500a2109f209dc09c6096208fe089a08360820080a07a6074206de067a064c061e05f005c205940566055004ec04880472040e03e003b2038403560328031202ae024a021c01ee01c00192017c01660150013a012400c0005c002e0000))) else (if page < 6 then (if page < 5 then (0x17e0bb05580efec17a0bb01dde82ec15603bbf05e82ec077ec0be05c02dc1640a604b7b82dc14e037f705f82dc06f7e0b705380dee416e0a701be002c415c0ac0540240061e20b10548247c41620ad048f882c415a0a9b105682a4123e20b10578247c41620af054d882bc152091f105882bc15b620af0568246f81600af055029811c02eee05f02c015e0aa05300bac415e0ab047d882bc1560a7ec05e02c015a0aa05200b3b01780b005682a811802cec05e02b41540a404600b3b01780b0056829011802cad055829411b620ad0558236c415a0ab052f582ec15e0abeb05d82b4157760af05682aee01600a90530290110028e805c02c01520a605200a3a01700a90530290110028e805c02c01520a604400a3a01700b00548290110028e605702a014e0a2043009b9c16e0af053f382dc1520a7b705782a414f800a104f027013009001070030014209e04c0240041c20a104e82478414209d04cd08274132091e1050827c123c20a104f82678414209f04ed0827c13a091a104f8274133c20df050827f7817c0a004f826812c01ee106e828413b780a004e826812808c00e6e028013a09a04a0230039b80bc050027413409400e6e02f013a09a04a0230039ba0a104e8237841b20a104cdc028013209604a0220031b00b804c825812808800c788344162091,0xf410f120ee30eb40e850e2f0e000dd10da20d730d1d0cee0cbf0c900c610c320c030bd40ba50b760b200aca0a9b0a6c0a1609c0096a091408e508b608870858082907fa07a4074e06f806a2064c05f605c705980569051304bd048e045f0430040103d203a303740345031602c00291023b01e5018f0139010a00db0085002f0000) else (0xf907b83d41d3fe0f707382dfe41ee0e705bff83e41ee0b78003c41dc0ec07403400e10007883b81d80e805801c3c41dc0ec07403401600708003c41dc0ec06802c00e10007883b81d00d005801c2000f107603a01a00b00387f83bc1ce0aff1077833c15ffe0f107782bfc41de0e7057c041fa0f1076f883b419a0adfd07883b415bfa0f10768397c41da0eb056fc03c01d20e607203200d1e20e906482a7e41d20e5054f883a41ca0a9f1074839c153e80ec07403941880a40324001c20de06e03601a00608003841bc0d806802800c10007083701b00d00500183841ba0d9068c041c20df050c041c20df06ef0837c1ba0d9ff06f833c13ffe0e106f827ffc1c20df067fe837419a09d8083e41c20d9f807003641ac0d40640163e41b20c904cf08364192099f907083641930107883841a3e20e10688247c41a20c9048f8834419a091f1070834419be20d10668327841a20cd064f8834419e091e1068833c123a20cf0648247c41a20cf064e7832c18e08fec06e034019a0ca0620133b01a00cd065031011804cec06e034019a0c40460133ac19e0cd065f403601a00c90630310091ca0cd0648317fc17e0bb05bdf82ec16e09fbf05d82dc15ff40be05e02ec1640aa04d7d82ec15603b,0xe640e350e060dd70da80d510cfa0ca40c4d0bf60b9f0b700b410b120ae30ab30a840a550a2609f709a109720943091408e5088f083807e1078a075b072b06fb06cc069d066e063f061005e0058a055b052c04fd04cd049e046f0440041103e203b303840355032602f702c80272021c01c601970141011200e300b40085002f0000)) else (if page < 7 then (0xcc0498240098010c80498240090010ae049824005c010ac049824005801093048008c0213c0930480078021380930480070021300930480060021fe07ffd03efd81efe40f3ee077f503af881c7bc0dfda06deb035f481a79c0cfca065df02fee8177640b39a04dc9024d880c6bc05f5a02dab015d480a69c04f4a025a1010cf807e7403b3201993009c880463c01f1a00d89004c041fc0fc07c03801800808083f81f80f007003001010107e03e01e00e00600202020f90788386020fd07c83c6020ff0788386020ff07c8386020ff07c83c6020ff07e83c6000ff07d03d81dc0be03f4001fe0fa07b037817c07e8003fc1ec0ee06f02f80fdfe0fa07b03b81bc0be03f7f83dc1de0dfff07d83dc1df0107e83ec1bb0007c83d81e80e805c01e2000f907b03d01b00b803c7c83d81e80e806c02e00f10007c83d81d00d805c01e3e41ea0e906cfc83dc1d20d9,0xa640a2809ec09b009740945090908cd0891087c08670852083d0828081307fe07e907d407bf07aa07950780076b07560741072c0717070206ed06d806c306ae06990684066f065a06450630061b060605f105dc05c70570051904c2049204620432040203d203a2034b02f4029d0247021801e901b90162010b00b5005e002f0000) else (if page < 8 then (0x2b81260730177802b81260700177002b81260600176702b812604e0176602b812604c0176402b81260480177f02b012607e0167e02b012607c0167c02b012607801656024c0e602cf0056024c0e002ce0056024c0c002cce056024c09c02ccc056024c09802cc8056024c09002cae056024c05c02cfe04981f8047f809303e008fe0126078011f8024c0e0023e004981800479c093027008f3012604c011e4024c090023ae04980b804758093016008fe013c09303c007bc013c093038007b8013c093030007b3013c093026007b2013c093024007ab813c093017007ab013c093016007a7812602300f7f027012607e00e7c027012607800e4e024c0e601cf004e024c0e001ce004e024c0c001cce04e024c09c01ccc04e024c09801cc804e024c09001cae04e024c05c01cac04e024c05801c9c049808c0393c09c0498078039fc09804981f8031f009804981e0031300930398063c01300930380063801300930300063381300930270063301300930260062b81300930170062b013009301600626012602300c4f026012601e00c4e026012601c00c7f024c12007e0087c024c1200780084982400e6010f004982400e0010e004982400c0010ce049824009c010,0xe160de70dab0d6f0d330cf70cbb0c7f0c430c070bd80b9c0b600b240ae80aac0a700a410a1209e309b409850956092708f808c9089a085e082207e607aa076e073206f606c7068b064f062005e405a8056c053004f404b8047c044d041103d50399036a032e02f202b6027a023e020201d30197015b011f00e300b40078003c0000) else (0x14809400b680a404b5808e7011ca023e805400b54032015c805400bd00c8057600f005d600d005ec01a00bf006802ee00f003c7004801e7004801ee009003f802400f2803400b5006801650048016a009002e802400b1802e3003c6005e8072de2c703d30685fe07e024c0fc07cfe07c024c0fc078fc07c024c0f8078fe04981f80e7f809303e01cfe0126078039ff03c012607e0387e03c012607c0387c03c012607803878024c0e6070fc070024c0f8060f8070024c0f0060e004981cc0c1e00e004981c00c1f80ce04981f009df00ce04981e009d9c093039813bc019c093038013b8019c093030013bf819809303f0133f019809303e0133e019809303c01333012607302678033012607002667033012604e0267f032012607e0247e032012607c0247c032012607802464024c0e6048f0064024c0e0048e0064024c0c0048cc064024c098048fe057024c0fc02efc057024c0f802ef8057024c0f002e,0xaf90ad90ab90aa60a930a800a610a400a210a0209e309c309a40986096709460926090708e908c908aa088a086b084d083a0827081407fc07e407cc07900754071806e906ba068b064f061305d705a8056c0530050104c50489044d041e03e203a6036a032e02f202c30287024b020f01d301970168012c00f000b40078003c0000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x17a0bb04ede82ec15bf20b905bdc82dc133720b7054fa02f01700b20520252f414b720a5e50568297941520a5ad0548296cc1273609397049ca824e8c1272608b93043c98217e81d40abf40ea065fa07903afb039f7039f5039ef03580afd81bc0d7b40d602bf606d035ef03681afb81bc0cfa40ce027ee069033ef034819f681a40cbcc047ac047cc0d79c047cc0cfac0cf94047ac0cb9c0cb7c0b601bba05b00ddd02d812ef81740b7740aa015b205500add02c81579816f9815ed815f98156d8156b8156080f407704072037ea015ea0259402b6809400b94052025,0x6e506c306a1067f065d063b05f205dd05c805a605840562054d05380523050e04f904e404cf04ba0499047804570443042f041b03fa03d903b80397037603550334031302f202d102bd02a902950281026d025902450231021d01fc01db01ba01990178015701360122010e00fa00e600d200be009d007c00680054004100210000) else (0x180090028010407c03c01c00c00400110060022a0126028ff06782bc13e093be057827c132093048ee02f013a093048e002000c205e02e014008203e01c00c0041f20e105c026412609100c4001fe0f6073039017c0bb054029c1270007f83d81c20cf05f02a014e0938003e41ec0f107282e25c04101f00dc05e02a008801e3809c03e816c07803b01000740291e02780f804001f00d005af808003e81d00b603c01d8076c008003e818409e04d020807f3c1760b7050027c1260919d03fc1f60eb01f00f007603200d6da357824c0f206102cc60130058010006402c008aa8093c105b810406f1e02f016c07c03b010007c02dcc0ae054029c127f80e0056828013a0930468072000ff07c83d01c00b704c024c0f17c0a004f824c11db00b805002641270007883b81d00d00568246fc0fe03f81f40ec05e02080f80771e02f00f804001f00d005bc81d40be05b82c81600a9053028812c08801447007802000e806802800c8003f41f40f407602ec0f96e03f01c00de06a033004401f2c01e00c005a02a01200325c06e01f00c005e02a0137f833c17c09f04d025811c01ebc01e40ec0740388160071c20be04f826812c08e00f5f810007f03d01d80bc03eb401c00d20660320120051bc0be050027c134096a9050026412c094048df81fc08003f81e80d206701f7e83d41cbf20f5072fe83e41ebf60ef075fd83b41d7de0e7053fb83bc1cfd20e7053f2831414bda0e5052fa83b41cbe40ea0730390145d60e7eb072f38397cc127b6093d7049ea824ff417a0bb,0x11b5111e10fc10c01077103b0fb10f5b0edd0e6c0e220dbe0d4d0cf60c920c2e0bd80b670b1b0ac40aac0a7d0a1909dd097a090908cd0891083a07c9077206db0684062d05c90572051b04b80461040b03b4035d031402cb026702450223020101df01bd019b017901570135011300f100b500a0008b00760061004c003700220000)) else (if page < 12 then (0x76b07f01fbb583f00f9d58e5fc50ddbc10dbbac0d13ab8d0fa20cbfa18cbba10cb7978c6f970c6b968c678d8bf78d0bf38c8bef7e8ba77e0ba37d8b9f740b53738b4f6a0b03698aff6e0ae04f017808203701800bc04001f0075f810007f03e81b80bc03b01bdf810007f03d01d809e03eb804f827413209604447013805c01e00ec04001f00e80523c09e02f00f806e02000f80680332c02080f005a02a0120074023c20cd05e028013a09a04880728207f03e81e80f206101f00f0070037b805b82bc1520a40488222fc08003f81f40dc05e01f00ef901680ac02200e805402400a0035e01f008003c81d80ba05501c78833c17c0af0550246820bb04001f40e806c01e00ec06002d01246013005802080e003a0190044e80f403e01e00ec05401ae8070303501936016e0990498247b819e0be05782a414c091e505e02e01520a60498223f01980bc04e824c11801ce506282f0170093e907282f0170093ee05f02c015e0a604774839c17c0b805b824ff81f80fb075024ff01c00dd066024f8416e0990498222b013c09804980dc058017ce04f027012604e0208086781380980498104043f80f807a8390127b80bc05002741270007b83c41d80e705801c2000ff07d039c17c0b805b824c0fdfc0f007783a81cc0cec0054010407c03c01c00c00520260120064023c20b804c824c111e20e505e02b41540a404880b2000f107603a01a00af,0x103f101a0ff50fdd0fc50fad0f950f7d0f650f4d0f350f1d0f050eed0ed50ebd0ea50e8d0e750e5d0e450e2d0e150dfd0d730d0f0cb80c6f0bfe0b8d0b290ac60a4809f2098e091f08bb087207e70783072c06fa06be0668061205bc0580054404fb04b20476043a03fe03a80352030902cd0291023a01c9018000e900ad004a0000) else (0x1c80d4066032008802400a0030012ee07203501980c8022b781c80d4066032008ad207203501980c80228781c80d4066032008a500e405a02b015003801800a8048009c80b405602a008802400a0030012ee07202d01580a8012b781c80b405602a004ada07202d01580a8012b481c80b405602a004abe07202d01580a8012ac81c80b405602a004a2e07202d01580a80128781c80b405602a004a500a802200e006002a01200500180095d04a015003801800a80480096f01100480140060025a404401200500180094103a00f0070032012005282084022009002800c00400171b17e415c02ebf45d105600b2fc173c15802cba45a7051027804401eba45a9051008ae8169c144022e086d907003680c005ae086db0700183811bb41c0060dd86c106d03580b4056db86b106b03500ac054db46af06b03500ac054db46b106b015b6c1b0c1ac056d60687067013b571a6419c04eb5057f04e0072d415fc130018e5c70307303900cc064e7c715073019b961c5c1cc066e587030720193821b6c1b405ae046d906d016b611a641a8054d606870660133571a1419804cb00090045021810801000500180095f8aaa09000876a39f83c81e00720387563a083c00e1d58e5a0ea03574038b83a80d55f8114086042002800c004d1065d064012343196c190048ed60f803c76a3a083c80e5d5c1e4072e202eb8803ae202db88036,0xffd0f8e0f440efa0eb00e660de90d7a0d300ce60c9c0c520c080bbe0b740b2a0aad0a4909ff09b5095e08fa08c808960864081807e607b407680736070406b8066c062005ee05bc058a0558052604f404a804760444041203e003ae037c034a031802a50273022701f501c301910138010600d400af007d00580042002c00160000))) else (if page < 15 then (if page < 14 then (0x2f808003e81e40d806b01e00ee500a80340194070030014809bc01d00c005c02b81580a90530290061e40ea07202dc1520a7e006701a80cc064030013af00f804001e40e606801c6ec34c83681ac0d4be02000fa06c02d813407803beac70303881bc0c802f9601b007803001680a8019780ac03e010007903b01d00c005602a00e00317004001c40dc06802680c2f808003e81d00d805c01e5f810007f03d01c40ce03e01bf5638181a80cc064ff07e83e419a0bb03e4d80de06701f00e006e03200b71023c05e020807c034019e203341700a204e82641280910425e027413409904882339419a0bc05682a811802cb805682a414c0a40488223901800ba05a02b015009801c0097602f015a0a904882300592e03700f806002f011df010007d03d01c40ca03caf01f80c005f02e815809d2808c02a013003801800a404c02000c80580232805400dc06002d01480980117e04001fc0e606e01f6682f014009d049f5638183900f207103501a6300f907b03a017009803c01d407002000c805af008003c81d00e406803001680a804801c0060025d60cd05e02ec1600ad04600b2f808003e81d00e206b01e00efc419a0bc05682a812202cf206682f015a0aa05102300e406a01600a404a022009002800d10048013c092030014808002200e8e02700fa07202d0158076022010007c03a0120050018009c80d40660148094044012005001ad807003681a80c804c016420090018008002400c004bf02dc10007f03d00f806e01f00b803ef812c04001f40f407101e00ec05e02d9602b007803001680a803a0058e027007802000e80680220059602b007803001680a80220059402a00d00300148098011f20f107703b01a00b0ee05f02bc1540a904700ba800c005d820008203b01047809e04101b808003e01a00cde01f008003c81d80e804901c4a015004901c00c00520260124e80fe07d01f00f007602f016807c03b4105b82000fe07a02780f806e02000f806ba81b40ce065822bf81f00f7073035bf01f60ef06fda41e807c03c01d40e406402a5201c80d406603200b00500250110012500e406a03301900a802200e006002a0120027203501980c805a02b0150044012,0x191618b2184e17d11788173216db169c163815ec159514fd14a6144f13eb13ac136312ff12a8123711ee1198114210d3107d10330fdc0f850eed0e890e3f0e030daa0d120c6d0c0a0ba60b500a850a14095508e6088f083807ba073c06d80674061005b90570051a04c3045f03fb03970319028e0252021601e701830106006f0000) else (0x1d00dda06a0330193301580930480236500a8038819c06e03001480923009802c00dc04001f00c8052580ac03600c005a02a0064b80dc03e01b80c005e02a014ca015006801c00dc05e02d014da604e0072d30260031738144022ba00a204f008803df00c004001e40e8068030810407c03c00cf883b416e0af054df826c11e07f03f019c0bb05b827813809804982000ec03e01d80e006e02000f803b0013c093048008403b2c07e02b013809304801f008203c0150092020e106e82e0132093e106e834417c09f049f0833417809f04e824f7017809d0498232580ac03600f006002d011f102fc13607f02000fe07a033810402dc40bf03f80fe07d02c815c083dc0be05802bc15408eee05f02bc1540a60475e01f007f03e81e409203801bc6013005801c00dc04001f00c8052f812c04001f40f407102080f005a02abe03f010007d03601840aa03ca080f0076030016808003a00ba081f40ca03c01c00c805a014a083f017608003e81d007803b01c00c805a02b0108076f80fc04001f40e806102d80f00777c07e02000fa07a02a80f003b1c04e01f40aa03c01000740357c08e027010007d02d80f007602000ef1009e041018008002200c0044a015006802480e0060029002ff03801be0da06b033b8812e038819c07c03001780b73c17c0b005782a814d7c07e02000fa06c030816c07803bc0028010407c03c01c00c00320110060016800c005d820008203e01d80e0023fc0f803f81f40f205e0248104076037be01fc0fa07902e00f0077fc0fa0790278134076037cd05e0274134099048c780fe05b01f00ec04001f00b5f023009804001f40f405501e00e004001900b71015c08003f81f409e030017808003e00ed800d402a6c206a03380a804ebc05802b41540a404646013005801b808003e0190045f81fc08003f81f40e406e03201780a803e01b8088025760a804001fc0f207101d80dc05e0299702b809e03e01800bc0540269402a006e03001780b4052008e200cef808003f81f40e206501dd0018008002080f80760380184a015007103280e00600290137101fe0fa07c83b81bc07e,0x183917fa17be175a16f6169f163b15d715b2158d15681529149f14631356130d1282123811ef11a6116a1113109510310fe80f9f0f3b0eca0e4c0de80d840d200c6e0bfd0b990b350ab70a5309ef09a6094208f9088807fe078d071006b90664061b05b7051f0494046f043003e7038302d1025401f0018c0176011f00bb00570000)) else (if page < 16 then (0xbe03f010007f03e81d00d803c01dd041fc0bb05b82b810007f03700f807603701800bc01dc40a083f81780ae055024c0fc07b02080c005e011c680ae04980bafc0f0057024c10007f03980fba01c0c1cc06ae203fc1d60ad049f030bf03c81e008003f81e80d406701f00df880ff07202f015e0a9049f101ec0af054824f880ff07e83e4152093e607202ec1560a8052824f880f707882b412609001b8043f81ee0ea07302f01700ad049f5638185040da06401f00dc06002f01500a40492c02680f006002d0150093c41d60bb05802b41497c08e03f01760ad054827012208003e81d00b803c01d80b004001dbc02000fe07903a01a0070037d805c028013209604a4a015006801800a401e007c005702000dc04101f00f007003001780a801de40f1077839015e0a2be03f010007d03d01b00b9c141e57804001f40f207603400e3fc1e40ef07202bc1452805401a00ce030014804400f800ae04001b808203e01e00e006002f013003bab1c0c38814107c01f40f40790388107ab1c0c28208003e81e80e806903300f807803b00d75638185041f008003e81e40e206401e00ec0700379c04c024c120041010d6027013009302080b0043c40498207f01980bc0568274126091e204001fe0f9078839817c0bc05c024e000f9078834017c0bb05c02dc1600ad049c001e20e506802f01700b0056824f8419a0bc05682741272e01f00dc06002f01500a401dc4070827012608e01700780390007883b81d00d006002b815a0a80187102000ff07c83901b00b8054024f8416e0a80500264126090e105e02dc15a09904982440f001c00c7c83841700a004c824f000e804101f00f0070032018009003a01b006fc839c17c0b7057824fc41dc0ce05f02bc1540a604f024f000e804101f00f0070032018009003a0198003c41dc0ec06802a7fc1e00be04981c005e011007f101e00ce066027813809804981c0083de0eb05f02f0176093f107402dc15e0a90527e83e41760b8052024fb41d60be05e02ec127c408003f41f20f707a039017809303e70235783681ac0d4db06af06b0352bf0240024010f107382dc15a0a901471008203f,0x18881817176516c0168e162a15f815bb152e14d7149a145013fa139613331299124211f9112010bc1073101c0f850f3c0ee50ecd0e760e2d0dc90d320cb20c0b0b640b1b0ac50aa20a4c09ce094308d20889082507c1074306d2067c05ff05b6051f04d6046603dc0392032f02b10268021f01d6018d010f00d0009e006c00230000) else (if page < 17 then (0xe203f0170093048010406202de2050013209302080b40317c04001f40f206b01e00ec05bc40a082000fa06501e00c005b2c03e81ac07803b01800b4049d58e0614103e80f807803701800bc05a02a014f1012607d02b8104059f20ea05f02f016e0af056824f880fa05782b4127780ad0500274126091e20280138098049824408202e010f102800fc07c02b41520a004c024c12204101646013005802080e003a01900b71015c0a004f824c121c4056828013209304880b803c01cbc056828013a0930488073f019e0be05e02ec15e0aa053027c12602ee204d80b2057020809bab1c0c28208003e819807c03c01d80dc06002f0148096500a801c00c00520260088017e41ca0bc05c02b4127c40a082e015e0ad0498104051f80e005e028013a093e202b013c09303e81e808202c00cde010007d03c815c07003700cf101fc0ac04981f408202c010007c032016e205f81c20ac04f827412607d01f00b3880e1056027412607d02080b005202100cf101e20e105602a41260410160067880f807002b815809303c810406002d01500800320110067101e20e607202c015e0a9049f101e20a904982440f8041e203c415e0a90498247c41ca0b705782a7c41d80e406802f81760b005782a414c093e203901900c5049de02300f805b82000f205801c00dc0400190047101f00f105e02a4132093048f101f20f1054824c0835c0ac04f024c12002c007fe03e41e20ec07403341920b004e024c119d58e0614103781b40cc03c01c00c8029c407e02b013809303e810405e02d010003b880fc056027012607d033010405e02d01100800397c08e03f017609c04001f409a03c01d80ac04001dbe04701f80bb04e02000fa05c01e00ec04a02000ef101c209f049823b880fd07c83c41520939603f81cc0ac04982400fc06a01e00ec06002f007f883981c80be05d82c015e0a604980bbe41d00e505e02e0152093e205041f20ad054824c083c40a083e41e00e4054824c08202f00871025c0f907802a412607e038010406002f0150084021c40a083e41e00e4054824c0fc04101780b0055580a904e024c12204101600878814107802b012607f03a81c008202fe806ed0a082dc10007f03200f807603701800bc055c40a083f01e00ac04e024c0fe074038010405e010f0056024c082031017f102820e405682a4126041e2037813e093047007a820fe05b82000fe06e03580f807603701800bf880ff07382e014c093,0x1bec1b881b311acd1a691a05196b192118be1881183817c7172f16cb1681161015ba153014e6143213ce1385132112d812671203117810fa106f0ffe0f3f0edb0e840e3a0dfe0d740d370c9f0c3b0bf10b9b0b110a910a06096108bc081707da079006eb066e061805c10543049103f903960318027101cc0183012c00e2004a0000) else (0x38814109604a01ec0bb056024c10007d03c01dc0e4066032015c08203c01d80e006e02d013008003801900a8027880ae054824c0fc078038010405dc404981f40ae04101380838809303e81e00ca0410168083880f0054824c0fc07803800baf813a096046018008003e81ac08203e01d80e005a027010006402c012b802000fa071033810405a027e2024c0fa0570208063ab07101f20a804c824c0d406402080c005a02100c72035019006e0290138048014004e205e01e20b0054824c12207d02c015c08202e,0x63a04d20461040a03a60342025c01f801ae010700980000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1099 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<7142 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank) i else 0x100000000000000000000000000000000200001100000000000040000000000000080010000008000121840050008000021980204112200200
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7143 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7143 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7143 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7143 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7143 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7143 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7143 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7143 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7143 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7143 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7143 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7143 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7143 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7143 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7143 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7143 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7143 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 11, refAt (1088+i.val)<7143 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1099) : refAt i<7143 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_9 : i<576
  · by_cases he0_4 : i<256
    · by_cases he0_2 : i<128
      · by_cases he0_1 : i<64
        · have h := seedPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · have h := seedPg1 ⟨i-64,by omega⟩
          rw [show 64+(i-64)=i by omega] at h
          exact h
      · by_cases he2_3 : i<192
        · have h := seedPg2 ⟨i-128,by omega⟩
          rw [show 128+(i-128)=i by omega] at h
          exact h
        · have h := seedPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
    · by_cases he4_6 : i<384
      · by_cases he4_5 : i<320
        · have h := seedPg4 ⟨i-256,by omega⟩
          rw [show 256+(i-256)=i by omega] at h
          exact h
        · have h := seedPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
      · by_cases he6_7 : i<448
        · have h := seedPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
        · by_cases he7_8 : i<512
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
  · by_cases he9_13 : i<832
    · by_cases he9_11 : i<704
      · by_cases he9_10 : i<640
        · have h := seedPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
        · have h := seedPg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
      · by_cases he11_12 : i<768
        · have h := seedPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
        · have h := seedPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
    · by_cases he13_15 : i<960
      · by_cases he13_14 : i<896
        · have h := seedPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
        · have h := seedPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
      · by_cases he15_16 : i<1024
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<7143, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1099) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7143, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1099
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33d0063c125c10d5005b82708016e01ba005b81ec8016e0eda005b82ed8016e0bc2005b82f38016e01b2005b82be8016e0fda005b81b38016e0c06005b81168016e0c0e005b81428016e09ee005b81a58016e0c02005b82458016e0f02005b83dd8016e0c0a005b80d98016e03aa005b80638016e00b601a781b78069e036a01a782e68069e03a601a782118069e06c205aa8063c0da4018f04d50063c1a54018f07cd0063c183c018f035b0063c0774046d0061830280186091a00618301801860c02006182ab801860916006183c0801860f7600618384801860c0e00618284801860a0e00618282801860a060061841980186107e006183fc801860802006181fb8018607fe006182f48018609aa00618304801860bde006182f9801860f1200618371801860346006180308031e067a00c7834c8031e020600c780d98031e0cb200c783e68031e036200c7802b8031e098200ea8030c0cdc00c306050030c123400c306030030c180400c305570030c122c00c307bb0030c1c2400c306070030c125c00c303ab0030c21ac00c3046f0030c19640d31004f81b68013e0c06004f83008013e0aae004f82458013e0f02004f83dd8013e0c0e004f83028013e10e6004f84438013e066e004f80308013e067a004f80278031e0afa00c7827b8031e018e01a783828069e01ba01a780688069e10fe01a784358069e092e01a780d380746041e01d180b880746082e01d1841f80fda034f036d00d3c21cc034f060300d3c013c034f057d00d3c13dc034f060100d3c122c034f07bb00d3c1814034f055700d3c1e04034f00c700d3c1c14034f087f00d3c0344034f00dd00d3c0d2c034f088700d3c0184034f008700d3c0cf4034f060700d3c1394034f04e700d3c075c034f01cb00d3c213c034f005b00d3c0dbc034f01a700e8c1d4c03a3088100e8c06d403a301d10361c0ff40d8703c90361c0d540d87028502964016e01a2005b806e8016e00b606c3841f82232041f00610107c0cf4041f04e30107c139c041f08870107c0234041f03370107c21cc041f06010107c122c041f07bb0107c1814041f06030107c155c041f07810107c031c041f07050107c0344041f036d0107c013c041f057d0107c13dc041f087f0107c21ac041f06070107c13fc041f020d0107c0d4c041f00dd0107c1234041f01c10107c1f44041f04d50107c06d4041f005b0107c20fc111900c784438031e00c200c7804a8031e011a00c7819e8031e066e00c781b68031e0c0a00c782468031e0c0200c782458031e0f7600c783038031e09c600c782738031e036600c780e48031e109e00c783618031e018e020f82438083e0dce020f83ff8083e06a6020f81078219e09fe020c8107c0cf4041f06070107c180c041f04e50107c139c041f05930107c0ecc041f03bb0107c0a1c041f02bd02964031e0c0200c783dd8031e091600c784438031e036600c784278031e0d8600c780e48031e01fe00c780308031e011a00c7819e8031e066e00c784398031e068e00c781b68031e0c0a00c782468031e0c0e00c782718031e09ce00c780638083e0192020f80628083e01de020f80578083e065e020f80e18083e06a6020f81078219e10d607be8361c013c0d87057d0361c221c0d8700610361c02340d87033d0361c21cc0d8706070361c05ac0d8701710361c06a40d8704970361c0ee40d87083301da4125e09fe06c280d4c106c03530833020b4031e0c0200c783dd8031e091600c784438031e036600c784278031e0c0600c780278031e0afa00c7827b8031e00c200c780468031e067a00c7819b8031e10e600c781b68031e0c0a00c782468031e0c0e00c782718031e09ce00c7806e8031e01a200c7843f8031e10d600c7827f8031e042200c781068031e0d8600c781978031e06a600c78063806a602e201a9820d806a6106604168063c0724018f00ff0063c0d1c018f036d0063c031c035300ef03e84016e01ba005b80688224a009f08870027c0184009f00950027c024c009f008d0027c021c009f06010027c013c00b70873002dc142400b70497002dc182400b70605002dc123400b70603002dc155c00b7048b002dc1e0400b707bb002dc1c2400b70335002dc0d0c00b7047d002dc036400b700f3002dc21e400b700fd002dc03fc00b70103002dc06cc00b70877002dc213c00b7005b00d4c19640353036500d4c156c035306c700d4c03ac0353069300d4c02ac0353000500d4c002c0353036700d4c06a410cf01a70433c0d6c10cf05c30433c0f6c10cf03df0433c0f5c10cf04fb0433c0c7c061505c381ad8170e10ee05c381a38170e0cf205c3833f8170e02b205c380588170e02d600c882adc181c0ab7060302adc18040ab7050702adc14140ab704e502adc0cd40ab7050302adc139c0ab704e102adc11e40ab7009b02adc025c0ab7076d02adc1b8c0ab705db02adc1e240ab705e102adc17cc0ab705e702adc17bc0ab705ed02adc17a40ab7044702adc178c0ab707f902adc1bcc0ab705dd02adc0a140ab7064502adc192c0ab7076b02adc174c0ab7053302adc07b40f09005b83028016e08fa005b807f8016e10ee005b807e8016e0f76005b843c8016e0686005b819e8016e0c0e005b83008016e0a0e005b82828016e066a005b82818016e09ce005b82708016e0912005b802d8156e0b6a055b83638156e02e2055b823c8156e0136055b83b68156e0dc6055b82ed8156e0f12055b82f08156e0be6055b82f38156e0bde055b82f68156e0bd2055b82238156e0c42055b82f18156e0de6055b82ee8156e0c8a055b83258156e0ba6055b83b88156e0f0a055b827f8170a00c306010030c221c00c3004f0030c0cdc00c308730030c0d1c00c304970030c181400c3048d0030c180c00c305570030c122c00c307810030c1eec00c307090030c181c00c306990030c03dc00c300fd0030c03fc00c301030030c06cc00c3084f0030c223c00c308910030c217400c300eb0030c156c00c300610433c219c112b0367044ac06a41129) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x16f8081805be020a016f80e4805be03aa016f802d805be0be6016f83c4805be0892016f80b78069e079201a780258069e01d601a784458069e0fea01a782878185202df036700b7c181c02df060300b7c0a1402df07bb00b7c0cec02df01ed00b7c168402df080500b7c0d8402df035500b7c0c4402df01cd021c4031e010e00c7804a8031e079200c782158031e03da08228060c0cdc018300d90060c15f4018300dd0060c180c018306010060c155c018307bb0060c181c018306050060c1424018305070060c1414018305030060c05c4018300c10063c0594018f016f0063c0184018f03fd0063c105c018f04330063c1824018f06190063c16bc018f07890063c17cc018f005b0063c1a64018f) (ReplayFast.packedGroup 2 0x5be01b2016f82be805be01ba016f81a5805be0c06016f8300805be0aae016f8245805be0f02016f83dd805be0e12016f8303805be0c0a016f8284805be0a0e016f8282805be066a016f8281805be0fda016f8116805be107e016f81b3805be0866016f8304805be0c32016f8063805be0d32016f807b805be01fe))))
def a0 : List (Nat × Nat) := [(39,0x1c404981f40ae041), (45,0x1a1838814107802bc12609103e810406202d), (48,0x1c407882a412609103e81a80c804c02080b8048019), (96,0x38809304881f40da04101880b805a019), (99,0x1c407802bc1260910380104042019), (183,0x1c4057824c12207d02080c405a019), (212,0xe2033015209303c01c0098041), (587,0xcd05d828013a093), (685,0xeac1c404981a80c8060014809c03c010), (737,0x12c03e81e00e4069033019009003c01d80c005a024011004800c004)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20f83498083e0d8e020f82848083e0962020f83048083e0ef6020f82598083e06b2020f83038083e050a020f82838083e0a0a020f82748083e09ca020f82818083e09c2020f827d8083e05f2020f813b8083e03ee020f830c8083e0816020f82d78083e0f12020f82f98083e0bde020f82f48083e0bc6020f82ee8083e0c96020f8107808ce0ede02338159816b2041f05d30107c117c041f06070107c180c041f02850107c1814041f048d0107c1e04041f06010107c122c041f07bb0107c155c041f00f30107c137c041f04dd0107c136c041f00c70107c012c041f000b0107c0f24041f06130107c07b4041f07450107c1534041f021b03b84081e061602078292815c203ef031d00fbc15b40ae101d782be8075e0c0a01d782468075e0f0201d783008075e091601d783dd8075e0c0601d782ab8075e01e601d780ea8075e01fa01d783038075e0a1201d782838075e0a0a01d782748075e09ca01d7826e8075e0a0601d782708075e0ff201d781ff8075e0bd201d783048075e0bde01d782f98075e0f1201d783718075e06b201d7804d8075e046601d780558075e028e01d7825f8075e097a01d782008075e09f601d780e68075e051201d7817c809da039b07bb00e6c1814039b040500e6c06d403a50061830280186091a006183c0801860c0200618245801860f7600618301801860aae0061802d8018601e6006180e480186009e006180e68018603a2006180b58018607fa006181358018203a307f900e8c17a403a305ef00e8c17cc03a3036d00e8c1eec03a3060700e8c181403a3050900e8c1f3c03a3050700e8c141403a3050300e8c069c03a303fb00e8c074403af063f00ebc18a403af01b900ebc1bc403af01c300ebc0fdc03af012300ebc0eac03af0227024b407460f7601d183038074609b201d1837380746025a01d1809580746075601d181fb80746044e049680d3c0db4034f07bb00d3c1814034f050900d3c1f3c034f050700d3c1414034f050300d3c1cb4034f074700d3c18a40c7d00c1818f80306057603148030c140c00c305070030c141400c301cd0030c1fe400c305e90030c17bc00c305f30030c1e2400c305090030c0ffc00c306090030c180c00c304f70030c0d0c00c306050030c123400c307810030c180400c3048b0030c1eec00c305570030c016c00c300f30030c072400c301b30030c21e400c303630030c20cc00c300c10030c100400c304d50030c21ec00c301a70030c1b8c00c301710030c068c00c3006100e8c1f3403a3069500e8c0cfc03a3035b00e8c0fd403a301dd011a407360c0601cd827b80736068601cd830280736091a01cd83c0807360c0201cd8245807360f7601cd82ab8073600b601cd807980736036601cd80cf807360c0e01cd8142807360fda01cd811680736107e01cd812f8073606ce01cd806e8073603ba01cd80e68074604ae01d183978074606c201d1828d8074603a201d782868075e09da01d782c48075e047601d7817c8075e06b601d783e68075e086a01d780b58067203a300dd00e8c180c03a3022d00e8c181c03a3028500e8c097c03a3005b00e8c20fc03a301dd00e8c073403a3025900e8c07dc03a301ed00e8c0cc403a307ed00e8c095c03a3051b00e8c0d8403a3072f00e8c025403a3036700e8c13dc03a3034300e8c181403a3048d00e8c1e0403a3060100e8c122c03a307bb00e8c155c03a300f300e8c075403a3019f00e8c040c03a300fb00e8c0db403a3050900e8c138403a3051100e8c1f2c03a3079300e8c13cc03a304ff00e8c08ec03a3086b00e8c1d9403a3035b00e8c0f2403a3016b00ce407360c0601cd8116807360fda01cd830380736050a01cd830280736091a01cd83c0807360c0201cd8245807360f7601cd82ab8073601e601cd80d98073601fe01cd81a3807360a1201cd827080736068a01cd813d80736048601cd80b780736067e01cd827680736019201cd8288807360fde01cd80b58073605f601cd821c80736081601cd83a6810d202df04f700b7c0d0c02df04e900b7c138c02df023b00b7c13d402df035b00b7c167c02df05a300b7c0bfc05b100dd812f803760c0600dd8116803760c0e00dd81428037609ee00dd81a1803760a1200dd82748037609ca00dd8270803760b7e00dd82a18037609e600dd8121803760f260256804ac097c012b0603004ac08b4012b07ed004ac181c012b0285004ac13dc012b0343004ac1424012b0505004ac13a4012b04e5004ac1384012b05ad004ac0764012b05bf004ac150c012b0237004ac13cc012b04ed004ac143c012b0301004ac1fbc0d15005b83038016e0c06005b82848016e0a0e005b82828016e09d2005b82728016e0a06005b82708016e0696005b806c8016e01ba005b82be8016e012a005b80608016e050a005b81168016e107e005b81ce8016e0866005b843e8016e03b2005b83048016e00b6016f82a1805be0c32016f82f9805be0a1e016f81ae805be0fea07888060c180c0183057d0060c13dc018305050060c1394018304e30060c140c018303950060c0ff4018305ad0060c14ac018301d90060c20cc018303510060c081c018302b50060c20d4018302d70060c13cc04690095806c802560afa0095806e802560c0600958300802560aae009583dd802560c0e00958302802560a12009582728025609ce0095819b802560182009580b7802560ff2009581fe8025607fe009582f480256106600958304802560bde00958200802560be6009580d3802560d320095819e80256010e0095804a8073610d601cd81e08073607f601cd824b80736050e01cd8296807360ac201cd81fb80736057a01cd81fc807360e46040480d3c140c034f050700d3c1414034f078900d3c1354034f004f00d3c0db4034f060500d3c1234034f060100d3c122c034f07bb00d3c1c24034f050900d3c1f3c034f01b300d3c0724034f087b00d3c071c034f06e700d3c06e4034f062900d3c18fc034f049f00d3c0454034f05b900d3c1d0c034f01af00d3c12fc0dc5) (ReplayFast.packedGroup 4 0x8790107c0d1c041f07090107c1424041f05070107c1414041f04df0107c1374041f04db0107c140c041f04e10107c12cc041f04b10107c026c041f06c70107c1a4c041f00ab0107c051c041f04bf0107c12f4041f00eb0107c117c041f020f012fc08cc04bf0443012fc104c04bf05ff012fc182c04bf05af012fc1e2404bf05f3012fc17bc04bf05e9012fc178c04bf05dd012fc192c04bf05d3012fc090c04bf076f012fc002c04bf0055012fc184c04bf0659012fc02c404bf0237012fc06ec019102438159816b2046f0347011bc02c4046f00cb011bc11a40b61023380da8074a041f00610107c1814041f048d0107c1e04041f06010107c122c041f07bb0107c180c041f05570107c016c041f00f30107c03f4041f057d0107c026c041f06c70107c040c041f07090107c11f4041f00ab0107c12fc041f00eb0107c117c041f01470107c0d6c041f06930107c1dec041f04b10107c12cc041f08790107c03fc041f08770107c075c041f01c90107c0d1c041f004f0107c0db4041f06070107c0cd4041f020f0119c103c046704350119c0aa4046702630119c0b9c046702f30119c0bbc0467035f0119c0c84046700c90119c0314046705b50119c10bc046700b10119c114c046704d90119c1cb40ce5020f83008083e0916020f83c08083e0c0a020f82468083e0f76020f83018083e0aae020f80798083e0206020f82be8083e0136020f83848083e08fa020f807e8083e0156020f825f8083e01d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6010107c122c041f07bb0107c180c041f05570107c016c041f00f30107c03fc041f00610107c15f4041f047d0107c21dc041f01d50107c0414041f01030107c03f4041f) (ReplayFast.packedGroup 0 0x107c1814041f048d0107c1e04041f))))
def a1 : List (Nat × Nat) := [(45,0xe2024c12207d02080c405c02d), (48,0xe202a412609103e810405c02d), (74,0x3880af0548264126091), (96,0x7f83e41ec0ee070833c17c07e), (110,0x71015e0a9049824411002e), (183,0x3dc1e00c805f02f016e0b00548298148093), (211,0x6af0e205f012607d03601840ac03c), (230,0x38817e07f02b812607d03b01b807c02e), (232,0x38817c057024c12207d036015807802e), (235,0x71015c0a804981f40d406402080c005c024), (251,0x3fc1f20f6078839817c0bb05c02a014e093), (259,0x10007f83e41ec0e807302f81760b8054029c126078), (263,0xe2024c12207d033810405c02d), (281,0x17e07f02000fe07d03b01b807c03b), (283,0x27412c03d00f807803b01800b404800b), (289,0x1f20c905b8264126091)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b83c08016e0f76005b802d8018601e60061843c8018601fa0061807f8018600c2018f82be8063e08fa018f843b8063e03ae018f80c78083e041e0301823c80c060eae0301834980c060156030181af80c0602d6030181e880c0606b6030181ec80c0605520301813180c0605ce02f28107c063c041f020f0180c181c060306030180c016c060307bb0180c18140603048d0180c1e04060306010180c122c060305570180c03cc060308790180c01840603057d0180c11f4060300ff0180c21dc060301d70180c0a14060301c90180c03f40603004f0180c0db4060305090180c141c060305050180c13a4060304e50180c0cd4060305030180c13840603076d0180c176c060305e10180c179c060305ed0180c111c060306f30180c1dfc06030301018ac0a7c062b04fb018ac1e7c062b02f9018ac09dc062b0341018ac07dc062b00ab018ac0d6c062b0207018ac0c7c062b0311018ac1824062b06e3018ac1864062b0645018ac05ac062b072d018ac1d1c0d01031183dd80c460c0e0311830280c46099e0311821980c4602d605b48180c063c0603020f0180c016c060307bb0180c18140603048d0180c1e04060306010180c122c060306030180c155c060300f30180c21e4060300610180c15f40603047d0180c03fc060308770180c075c060301b30180c03f4060306070180c1424060304d50180c16d40603035f0180c05ac060301710180c0b640603035b0180c0554060303010188c18240623040d0188c10cc062302a90188c098c062302e7017940c060a060301828380c060a0a0301822380c060de6030183bf80c060dc60301830c80c060f120301813180c0605ce0301831080c06054e02f2816cc02ac05b300e703e640a7e0a12029f821d80a7e0c1a060a80c7c083c031f060500c7c1234031f078100c7c1804031f048b00c7c1eec031f060300c7c155c031f005b00c7c03cc031f00ff00c7c0184031f057d00c7c11f4031f087700c7c21e4031f050900c7c141c031f050500c7c140c031f04e100c7c097c031f029f00c7c0ad4031f076d00c7c176c031f05e100c7c179c031f05ed00c7c111c031f06f300c7c1dfc031f018f016cc10ec05b3060d03054063e00b6018f80308063e0afa018f823e8063e0f76018f83028063e091a018f83c08063e0c02018f82458063e0c06018f82ab8063e01e6018f843c8063e01fe018f843b8063e041e018f812f8063e053e018f815a8063e036a018f80ea8063e0392018f80d98063e009e018f83848063e0c0e018f819a8063e09aa018f83ed8063e0342018f83928063e0b82018f80d88063e0b6a018f80a88063e0b9a018f80e98063e0a8e018f81a98063e0942018f82dc8063e06a2018f80b88063e06c2018f80c28063e0d02018f82d68063e031e02d981cf80b660f360130815ac1814056b01b5015ac1234056b0781015ac1804056b048b015ac1eec056b0603015ac155c056b00f3015ac0754056b01c9015ac06cc056b0105015ac03fc056b0347015ac013c056b0709015ac0cd4056b047b015ac12e4056b03db015ac032c056b07e1015ac16c4056b04d5015ac0684056b0725015ac1704056b07a1015ac151c056b04a1015ac16e40da5029f830280a7e0f02029f824680a7e00b6029f830080a7e0916029f83dd80a7e0c06029f82ab80a7e01e6029f807f80a7e020a029f803080a7e0afa029f823e80a7e10f2029f843b80a7e041e029f812f80a7e036a029f811b80a7e03ae029f80e480a7e01fa029f819980a7e068e029f81b680a7e06d2029f814f80ad608f202b5822680ad608f602b583ab80ad60d2602b5805580ad60e9202b5806580ad60fc202b581af80ad607a202b581ad80ad607b202b5819780ad607a602b580ac80ad604c602b5841780ad602b602b5819c80082053f0605014fc1eec053f048d014fc1e04053f0601014fc122c053f0603014fc155c053f005b014fc03cc053f0879014fc03fc053f0061014fc15f4053f047d014fc21dc053f020f014fc097c053f01b5014fc075c053f01d5014fc013c053f0607014fc1424053f07cf014fc141c053f0505014fc140c053f04e1014fc1db4053f05db014fc1784053f05e7014fc17b4053f0447014fc0ad4053f0493014fc1264053f04cf014fc1344053f06c5014fc18a4053f05b5014fc1734053f0361014fc18fc053f035f014fc05ac053f0637014fc10cc053f029f016cc098c0d3902b5827080ad60eda02b582ed80ad60bc202b582f380ad60c0a02b583c080ad6091a02b5802d80ad60c0202b5824580ad60f7602b5830180ad60aae02b5807980ad601fe02b5808280ad600c202b582be80ad608fa02b5843c80ad610ee02b5810780ad604be02b580da80ad6046e02b580ea80ad601fa02b5828480ad60a0e02b5828280ad6066a02b5828180ad60c1202b5833d80ad60dc602b583c480ad60be602b5815a80b660c1e02d9834980b6601ce02d9844180b660b9a02d980e980b660e6a02d981b080b6602a60184815ac1384056b0503015ac141c056b0505015ac1eec056b0605015ac1234056b0781015ac1804056b048b015ac180c056b0557015ac016c056b00f3015ac21e4056b020f015ac03fc056b0061015ac15f4056b047d015ac21dc056b0509015ac1824056b06e3015ac1e24056b05f3015ac17bc056b05e9015ac178c056b05dd015ac192c056b05d3015ac19e4056b0369015ac0414056b025f015ac06d4056b0237015ac0754056b01c9015ac03f4056b004f015ac0db4056b0709015ac0cd4056b034d015ac090c056b076f015ac09ec056b000b015ac11c4056b06c7015ac02a4056b0659015ac039c056b035b015ac0564056b04d9015ac151c056b016b015ac1a04056b04a100e1409ee0afa027b826f809ee09ba027b819a809ee09b6027b8441809ee0c26027b800281b1a04bf0509012fc141c04bf0505012fc140c04bf04e1012fc10fc04bf03df012fc17fc04bf076d012fc182c04bf05db012fc1dfc04bf05e1012fc1bcc04bf05e7012fc111c0bd9) (ReplayFast.packedGroup 3 0x6930009c1c340027035b0009c114c002703610009c12f4002703310009c119c0027045d0009c004c004301870010c06d4004305b10010c0184004301590010c056c0043015d0010c008403170691001c4018606de00618229801860c0a00618246801860f0200618300801860916006183dd801860c06006182ab8018601e6006180e4801860366006183848018609c60061819a8018606d20061826a8018603420061839280186056a0061832c801860f42006180d8801860b720061802e81982002704530009c0cb40027035b0009c0cbc0027018b0009c0624002701910009c0084002700130030c056400c304d503cd4016e068e005b83028016e091a005b83018016e0c02005b82ab8016e0916))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x48d0009c1e04002706010009c122c002707bb0009c180c002705570009c016c002700d10009c03cc002700ff0009c0d1c002700af0009c032c0027032f0009c03240027016b0009c1f84002708770009c0414002701010009c03f4002708790009c0d24002703330009c1c240027057d0009c025c002707730009c1c2c002707750009c1ebc0027) (ReplayFast.packedGroup 0 0x9c18140027))))
def a2 : List (Nat × Nat) := [(9,0xe202a012609103e810405a024), (45,0x71012609103e810405c02d), (303,0x1fc09303f01a80cc064), (317,0x57e09402a0126072035019006e0300168064014004), (335,0x3a083e0126078), (346,0x7101fc0f804981fc0fa04101800b4048023), (364,0x17809402dc15008003e81e40d003801b80c0052024), (392,0x388141078024c0fa07301e00c005a024)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x117823b8045e067e011780d98045e02020117843c8045e015e011784198045e04d6011780b28045e00420117808b806a60a7201a980d1806a6097a07cc80b2c140c02cb050700b2c141402cb04e100b2c1db402cb05db00b2c178402cb05e700b2c17b402cb044700b2c1bcc02cb060500b2c123402cb078100b2c180402cb048b00b2c1eec02cb060300b2c155c02cb00f300b2c040c02cb010100b2c0d2402cb070900b2c181c02cb04e500b2c137c02cb04dd00b2c136c02cb04e700b2c056c02cb029f00b2c027c02cb05af00b2c203402cb053900b2c1c3402cb00cf00b2c1e2402cb044300b2c1b7c02cb042700b2c0cc402cb05f300b2c0a2402cb046500b2c17bc02cb05e900b2c178c02cb05dd00b2c192c02cb05d300b2c184c02cb003300b2c14dc0795015781b68055e036e015780b28071a022f0013008bc11f4022f057d008bc09ac022f0833008bc0d8c022f0603008bc13dc022f0487008bc11dc022f033f008bc1814022f048d008bc1e04022f0601008bc122c022f07bb008bc155c022f005b008bc0344022f00f3008bc0724022f01b3008bc0404022f0879008bc02bc022f0349008bc21ec022f0021008bc14e4022f070d008bc0d84022f011700abc055c035307db00d4c1bd40353067b00c34055e0afa015781358055e06c6015781ad8055e00c2015780ee808d2022f0361008bc1d34022f0695008bc061c022f04d1033d4018606b6006180ab80186081a06788010c13dc004303410010c039c0043023b0010c0d6c0f99001383028004e091a001383c08004e0c02001382458004e0f76001383018004e0aae0013802d8004e01a2001380798004e0366001380808004e01fe0013843c8004e015e001381a48004e068e001383848004e066a0013843b8004e0192001380658004e02d600138009800860686002180108018606c200618367801860a72006183ea8018601ce0061804e80186013e00618233801860316006184198018602b60061826a801860f9a0061832c801860d2a006181ad8018608b20061832d8055a004300130010c18140043048d0010c1e04004306010010c122c004307bb0010c180c004305570010c016c004300d10010c03cc004300ff0010c0d1c004300af0010c032c0043032f0010c03240043016b0010c0d7c004307e10010c0724004301b30010c040c004301010010c03e4004303490010c0ccc0043004f0010c1c24004306070010c1394004303350010c139c004300210030c0d6400c304b30030c12c400c3009f0030c14e400c3070d0030c033c00c304bd0030c060400c304c30030c1b7c00c303310030c119c00c307cd0030c119400c301170030c10d400c3006100d4c108c0353043900d4c20540353033900d4c1ce4035306a500d4c0a24035306b100d4c14dc0791011780d48045e0a12011782708045e1066011781358045e054e011782138045e05e6011781698045e05ae011782888045e10720117814780a4a004300130010c016c004300d10010c0d1c004306050010c1234004307810010c18040043048b0010c1eec004306030010c155c004300f30010c03fc004300af0010c03240043016b0010c0d7c004307e10010c032c004308770010c06cc004308790010c1c24004305090010c137c004304dd0010c136c004304e10010c0084022f04d5008bc1964022f0459008bc062c022f026b008bc063c022f0609008bc1b8c022f01170107c179c041f05e10107c176c041f05d70107c1db4041f05d30107c113c041f045103094063e06d2018f837a8063e0832018f81ad8063e054e02f2808bc140c022f0507008bc1414022f05ed008bc111c022f06f3008bc09ac022f0369008bc1eec022f0601008bc1e24022f05f3008bc1884022f02a7008bc1e64022f02f3008bc0d6c022f02d7008bc06bc022f07db008bc183c022f011700c7c097c031f032103224062e0c0a018b807f8062e10ee018b83dd8062e10f2018b82848062e0a0e018b82828062e0a06018b82708062e07b2018b81888062e0eda018b83048062e0bb6018b830c8062e0bc2018b83bf8062e0bce018b83798062e088e05ec8010c180c004300130010c13dc0043005b0010c0344004303470010c18140043048d0010c1e04004306010010c122c004307bb0010c155c004300f30010c03fc004300af0010c03240043016b0010c21dc004301030010c0404004308790010c0ccc0043004f0010c0db4004307090010c181c004304e90010c1394004303350010c00840317025f00c5c0a240317015b00c5c20cc031702f900c5c2054031703d900c5c0c440317006100c5c09dc0317067d00c5c0ce40317074500c5c1a940317034100c5c06ac0317082b00c5c19fc0317046500754056e0a0e015b82828056e0a06015b82708056e053e015b81ed8056e0efe015b83b68056e0de6015b82ed8056e088e015b82f08056e0bda05e68037c11a400df04670041401860c060061827b801860c0e0061821a80186076a0061840b8018609fe0061816a8206a004306050010c1234004307810010c18040043048b0010c1eec004306030010c155c0043005b0010c0344004300f30010c03fc004300af0010c1f84004300130010c0d1c004300c90010c05ac004301a90010c032c0043032f0010c0d7c004301c90010c0ccc0043036d0010c181c0043036f0010c06d4004300210030c018400df080f0037c202c00df01c50037c13fc00df035303ac401860c0600618300801860aae006183dd801860c0e0061841980186054e006181dc801860f320061824b80186044e032a8010c18140043048d0010c02bc004307810010c18040043048b0010c1eec004306030010c155c004300d10010c03cc004301050010c06d4004305b10010c0dbc004303470010c03fc004300c90010c05ac004300cb0010c21dc004301c90010c03e4004308790010c013c0043036d0010c1c24004303350010c0ce40043006f0010c1ce40043073d0010c1e84004304cf0010c203c004306810010c20cc0569) (ReplayFast.packedGroup 3 0x5f30135c17bc04d705e90135c178c04d705dd0135c192c04d705d30135c0da404d704830135c040c04d703470135c0db404d707090135c181c04d704df0135c137404d704db0135c03ac04d701b10135c119404d703510135c16b404d7076f0135c184c04d7004b0135c016404d7076b0135c1d1404d705610135c086c1051020f82848083e0f9e020f82838083e0a0a020f82818083e0f12020f83718083e0c12020f82498083e0932020f8314818fa0353009f00d4c068c0353053900d4c12f40f99011783028045e0f76011782468045e0f02011783008045e0916011783018045e0aae0117802d8045e01a2011780798045e0392011780098045e090e011780ab8045e08fa011782be8045e0906))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4770135c1db404d705db0135c178404d705e70135c17b404d704470135c016c04d700d10135c181404d700af0135c0d2404d7048d0135c1e0404d706010135c122c04d707bb0135c180c04d705570135c03cc04d701010135c1c3404d7004f0135c21e404d701c90135c121c04d701570135c06cc04d701a90135c083c04d706370135c033c04d7) (ReplayFast.packedGroup 0 0x4d704e10135c004c04d7))))
def a3 : List (Nat × Nat) := [(9,0x71012609103e810405a024), (16,0xbc02dc1600a905202000fa07901c00dc050027), (48,0x19009303801a80d20660320120050022), (55,0x8f027807c02000f805801a00b), (139,0x7101e209304881f408202d), (171,0xbe02000fa07403580f007602d), (173,0x1f009303c01a80cc064), (178,0xe203e0126078035019008203001780a8044004), (197,0x7102820f004981f40e006601e00c005a024), (199,0x17807883b81d80b0049824410007903981c0098038), (212,0xbc04b810007d03c819c07c03801b80c005e02a), (263,0xd5e09303501980c8056), (309,0x1c404982440fa07903b010405a026)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77f002dc17cc00b705ef002dc17a400b707f9002dc0a1400b7022d002dc00f400b70261002dc20f400b70791002dc0b441039003d8284800f60c32003d82198182200770605001dc123400770781001dc18040077048b001dc1eec00770603001dc155c007700f3001dc0724007701b3001dc03fc007700f5001dc21e400770013001dc013c00770509001dc141c00770505001dc137c007704dd001dc0cd4007704db001dc140c007704e1001dc02bc0077003b001ec0d04007b0479001ec039c007b0097001ec0274007b009f001ec1db4007b057d001ec176c007b04f7001ec1784007b05e7001ec17b4007b0447001ec1bcc007b003d002dc0cfc00b70487002dc120c00b70157002dc083c00b7077f002dc17cc00b705ef002dc17a400b705e3002dc177400b7064b002dc174c00b70785002dc184c00b70017002dc009400b706ed002dc05ac00b7005b00a7c20cc029f061900a7c10cc0c11005b819a8016e0ba6005b83c28016e0afa005b80ad8016e0d2a005b83e68016e0c1e005b81ad8016e0472005b81968016e03be005b80248016e0126076e801ec1804007b003b001ec025c007b057d001ec027c007b009d001ec180c007b00e7001ec11e4007b0605001ec02bc007b048d001ec1e04007b048b001ec1eec007b0557001ec03cc007b01b3001ec03fc007b0879001ec004c007b0347001ec1c24007b0335001ec21dc007b00c9001ec032c007b016b001ec062c007b0833001ec056c007b04d5001ec1a54007b07cd001ec1964007b052f001ec1164007b0679001ec196c007b001701c3400ee0c0a003b8057800ee0692003b8246800ee0f02003b8300800ee0916003b83dd800ee0c06003b82ab800ee01e6003b80d9800ee0202003b807f800ee10f2003b8009800ee068e003b8027800ee0a12003b8283800ee0a0a003b8281800ee09c2003b8067800ee00b6003b843b800ee0192003b8065800ee02d6003b8233800ee022e003b82e9800ee0076003d8325800f60bba003d82f1800f60bd2003d82f7800f60be6003d83c4800f6041e003d82d7800f60962003d80d4800f60c12003d814f800f610ea003d830c800f61066057c801dc18140077048d001dc1e0400770601001dc122c007707bb001dc180c00770557001dc03cc007700ff001dc0d1c007700af001dc032c0077032f001dc1f8400770331001dc181c007704e3001dc139c00770377001dc0f4c007705c5001dc00bc0077003b001ec00f4029f03a700a7c0ef4029f04ff00a7c082c029f080500a7c1d6c029f035300a7c0d54029f057501eb4045e09be0117826e8045e066a0117826d8045e0f0a0117800d8045e0ad60612802dc181400b700af002dc0d2400b7048d002dc1e0400b70601002dc122c00b707bb002dc180c00b70557002dc03cc00b70101002dc033c00b701c9002dc21e400b70013002dc013c00b704df002dc137400b70335002dc136c00b704e1002dc11dc00b70487002dc120c00b70157002dc016c022f020f008bc17cc022f05ef008bc17a4022f05e3008bc1774022f064b008bc174c022f0785008bc0094022f056b03094016e08fa005b82be8016e0c0a005b83dd8016e091a005b83c08016e0c02005b82458016e0c06005b82ab8016e01e6005b80e48016e090e005b80ab8016e0906005b823b8016e015e005b81a48016e0202005b80678016e0a72005b80d98016e01fe005b843c8016e0026005b81a38016e0c0e005b81ac8016e0e62005b80d48016e0302005b840f8016e02ca005b81448016e1066005b83cb80e12002703470009c013c0027036d0009c18140027048d0009c180c002706010009c155c0027048b0009c1e04002707bb0009c1c24002706070009c1424002705070009c1414002705030009c0ccc0027005b0009c0d24002700d10009c02bc002700f30009c21e4002701010009c040c002701c90009c004c022f033f008bc11dc022f0487008bc11f4022f0483008bc15f4022f04f7008bc055c022f011700a7c053c04f30165013cc205c04f30525013cc0b5404f3081b013cc1bec04f3027d013cc09e4056b0341015ac09d4056b0539015ac1c34056b00cf015ac0c2c056b0307015ac0d84056b02b7015ac0ca4056b036f015ac0c4c056b026b015ac03ac056b0465015ac0a3c056b0789015ac083c056b05af015ac12c4056b0731015ac18240c31028f827080a3e0eda028f82ed80a3e0bc2028f82f380a3e0bda028f822380a3e09be028f826e80a3e09b6028f82f980a3e0c6e028f82f780a3e057e028f82f480a3e0bc6028f82ee80a3e0c96028f83b580a3e0ba6028f80198184a04d704d10135c130c04d7067d00d54053e022e014f80098053e08fa014f82be8053e067e014f83028053e091a014f83c08053e0c02014f82458053e0f76014f83018053e0aae014f802d8053e01a2014f80798053e0366014f80808053e015e014f81a48053e068e014f80ff8053e0a72014f81b08053a03ff04f700ffc155c03ff048b00ffc0d0403ff00e700ffc1bec03ff035b03e64053e009e014f83dd8053e0c0a014f82468053e0f02014f83008053e0916014f83018053e0aae014f802d8053e01a2014f80798053e10f2014f80e48053e0026014f82438053e02ae014f80578053e0202014f80d98053e0352014f81078053e0be6014f82818053e0a0e014f82828053e09c2014f823b8053e0eda014f82ed8053e0bc2014f82f38053e0bda014f82238053e0de6014f83bf8053e06d2014f808b8053e08fa014f82be8053e067e014f807f8053e0692014f81a38053e06da014f82848053e066a014f83868053e019e014f81988053e0c6e014f81358053e09a2014f80d08053e0c12014f812f8053e0c32014f80b58053e0d4e014f83bb8053e0dce014f81b58053e0372014f81978053e0d02014f80a7807fe093601ae80a7c0da4029f04f700a7c0ccc029f035b00a7c1bec029f027100a7c09d4029f014f00ffc183c03ff031300ffc0c6403ff01dd00ffc0a6c03ff01ff0147c0b14064d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5db0057c1784015f05e70057c17b4015f04470057c1bcc015f00ff0057c02c4015f06ed0057c05ac015f005b0057c05c4015f04f70057c0754015f01b30057c040c015f00130057c1c24015f04e50057c138c015f01a30057c1a54015f07cd0057c06c4015f035b0057c12f4015f04c10057c0d44015f07910057c0734015f00eb0057c0dec015f03f70057c0fd4015f02a30057c02bc029f039500a7c077c040500af81a8802be0c0a00af8058802be091a00af83c0802be0c0200af8245802be0f7600af8301802be0aae00af8079802be068e00af808c802be009600af802c802be108a00af81e0802be0e8a00af8190802be057a00af8165802be043a03aa802dc181c00b70603002dc083c00b7) (ReplayFast.packedGroup 2 0x57c11f4015f057d0057c20cc015f004f0057c1eec015f06050057c1234015f07810057c1804015f048b0057c180c015f05570057c03cc015f08790057c00ec015f033f0057c0724015f04870057c055c015f05030057c141c015f05050057c1384015f04770057c1db4015f))))
def a4 : List (Nat × Nat) := [(9,0x38809304881f408202d), (29,0x71012607d02080c005e02d), (30,0x3a083c0126070), (45,0x1bb43880a9052024c0e006a03301900ac02e), (87,0x7101e209303e81e4082030016809401800b), (139,0x2bf04b812609002080f806e02f01680a801a00a), (255,0x2f00f005b82b81580a905202000fa07902080dc060027), (309,0xf603f01e00ee06f03501900ac022), (327,0xd5c0ff06f824c09c02f011003c00c004)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5983c0801660c0200598245801660f7600598301801660aae005980798016603aa005980e4801660366005980828016602060059843c801660026005980278016606da0059830380166067e0059823b80166090e0059823e801660906005980ab801660afa0059805780166017600598061801660ffe005980e3801660dce00598269801660372005981a98016600b6005981ac8016600fe0059807480166033a0059815a801660fda0059815b8016605f20059805e801660f9a005980a18016600b20238815ac0cbc056b04e3015ac139c056b037b015ac0074056b03ab015ac13fc0415019d81978067609c6019d8273806760716019d800e806760776019d827f8082a017b032f005ec138c017b04e7005ec0e24017b001d005ec0ee4017b04ff01054016e0a06005b82838016e0a0a005b82708016e0eda005b82ed8016e0bc2005b82f38016e0bda005b82238016e0de6005b83018016e066a005b81078016e00b600bd812f802f60d0200bd82f9802f6093600bd82f7802f60bd200bd83fc802f60fda00bd81b3802f605f200bd829a8056a00ff00af003fc02ec00ff047d003fc15f400ff003b003fc181400ff048d003fc1e0400ff0601003fc122c00ff07bb003fc180c00ff0557003fc03cc00ff01d5003fc067c00ff0105003fc040c00ff0709003fc0d6400ff02c5003fc02f400ff07ed003fc0adc00ff0367003fc01fc033b08890075402f60e1200bd83dd802f60f0200bd8300802f6091600bd8302802f6091a00bd8301802f60aae00bd8079802f6058a00bd8081802f60dbe00bd80e4802f6090e00bd81b6802f6015e00bd8061802f60ffe00bd823e802f60afa00bd801d802f6033e00bd8200802f6112600bd8419802f6111200bd80ce802f6097e00ea8057c140c015f05070057c1414015f04e10057c11dc015f076d0057c176c015f05e10057c179c015f05ed0057c111c015f06f30057c11f4015f057d0057c1814015f07bb0057c1234015f07810057c1804015f048b0057c180c015f05570057c03cc015f01c90057c121c015f01570057c120c015f033f0057c00ec015f01d50057c06cc015f01050057c040c015f00ff0057c03d4015f08790057c004c015f004f0057c09f4015f05f50057c17c4015f05eb0057c1c24015f06070057c02bc017b01cd005ec05ac017b00bd015ac016c056b0359015ac08e4056b0833015ac0adc056b0401015ac0ad4058b01a30162c06cc058b01030162c1f34058b04c1007540ade0c0602b7813080ade107a0842815ac0dec056b0655015ac177404f1027d8284809f60f9e027d82fb809f60a0e027d8282809f60a06027d8320809f60c7a027d8248818a204f30601013cc137c04f304dd013cc136c04f304e1013cc192c04f305d3013cc184c04f30051013cc117c04f30465013cc1dac04f30049013cc0cf410c902398027808e60afa02398281808e60a0e02398282808e609c2023983b6808e60bb6023982f0808e60bce023982f6808e6088e02398379808e600b602398301808e609ee02398300808e60916023983c0808e60f7602398384808e609be0239826e808e609b6023981fe808e6007a023983f6808e6045a023982d7808e60f12023982f9808e60bde023982f4808e600fe023981b3808e60bc6023981b4808e60d2a023983e6808e60bba02398205808e606b602398260808e60c960239811c809e601d6027982e9809e603be02798309809e6009a076e803fc181400ff048d003fc1e0400ff0601003fc223400ff01b5003fc16c400ff036f003fc069400ff0605003fc223400ff01b5003fc1e0400ff07bb003fc151c00ff0355003fc053c00ff007f03aa4053e0792014f80a782012039b034700e6c0db4039b01c700e6c03bc0eed014f83dd8053e0c0a014f81fe8053e111a014f80f88053e036a014f82e68108a015f05030057c141c015f05050057c1384015f04770057c1db4015f05db0057c1784015f05e70057c17b4015f04470057c1bcc015f047d0057c15f4015f06050057c1eec015f048d0057c1e04015f06010057c122c015f06030057c155c015f00f30057c0724015f04870057c055c015f033f0057c00ec015f01d50057c0414015f00ff0057c21e4015f004f0057c1424015f00b10057c1bb4015f016b0057c016c015f04b10057c1824015f00af00a7c0ff4029f061900a7c1fb4029f05af00a7c0d9c029f078900a7c17cc029f05ef00a7c17a4029f05e300a7c1774029f005900a7c0da4029f02f900a7c2234029f01b500a7c1734029f054700a7c16c4029f063700a7c0d54029f006900a7c1dac029f01f104024016609c20059823b801660a0600598283801660a0a005983dd801660c0a00598246801660f020059830080166091600598301801660aae005980798016610f2005980e480166090e005980ab801660a12005980278016600760059819f8016608fa005982be801660eda005982ed801660bc2005982f3801660bda00598223801660de60059802d80166096200598304801660c32005982d7801660f12005982f9801660bde005982f4801660bc6005982ee801660c96005981fe801660fda005981b380166045a0059830380166050a005981ac8016609ee005980d9801660206005983848016609ca0059827380166086a00598345801660d2a005983e6801660362005982058016606b600598260801660472005980758016603be005983b7801660232005980258016600b2014f83228053e0ed6014f83a28053e057a014f810a8053e043a07708057c013c015f07bb0057c1814015f048d0057c1e04015f06010057c122c015f06030057c155c015f00f30057c21e4015f003b0057c0cfc015f01c90057c121c015f01570057c11f4015f057d0057c140c015f05070057c1414015f04e10057c11dc015f076d0057c176c015f05e10057c179c015f05ed0057c111c015f06f30057c03fc015f00b10057c1bb4015f016b0057c016c015f03590057c20cc015f00af00a7c1004029f026100a7c20f41085) (ReplayFast.packedGroup 3 0x8770057c0754015f08790057c013c015f06070057c0cd4015f005b0057c0e9c015f03b50057c05ac015f06e50057c16d4015f04d90340401fe065e007f81a9801fe00b2007f8302801fe091a007f83c0801fe0c02007f8245801fe0f76007f8301801fe0aae007f8079801fe0366007f8082801fe0026007f8027801fe0e12007f8303801fe0a12007f83e7801fe0a0e007f8282801fe0a06007f8270801fe017a007f826a801fe0b72007f82da801fe0cb2007f805f801fe037a007f8039801fe0b62007f8252801fe0c52007f831f801fe0be6007f82f7801fe0bd2007f82f1801fe0bba007f802d801fe074e007f832581dc200b704e3002dc139c00b704ff01054016600760059830280166091a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaf8079802be01fe00af802c802be10ee00af80ea802be039200af843c802be002600af8027802be06da00af819a802be062200af8057802ee003a00bb839e802ee070a00bb81bb802ee0dca06808057c1814015f048d0057c1e04015f06010057c122c015f07bb0057c180c015f05570057c03cc015f00590057c0c44015f01b50057c03fc015f) (ReplayFast.packedGroup 1 0xaf8302802be036a00af8197802be091a00af83c0802be0c0200af8245802be0f7600af8301802be0aae))))
def a5 : List (Nat × Nat) := [(44,0x71012607d02080c005a025), (45,0x1b80bb04e824c11801c), (63,0x3880f804981f40ec05d02080c005a00d), (87,0x7101e00dc04981fc0fa05a02080c005a00d), (94,0x7c037017609304801e005a00d), (167,0x1c40bf03c01bc0a904981f40f007603800f805c01e), (206,0x7f037017609304801f805a00d), (230,0xbe04b017608003e81d00d803c01d80c005a00c), (316,0x5d00e2044015c09304800c00440170088030014004), (318,0x1ac4126056), (346,0x6e02ec15c09304800b805a00d), (347,0x3880f107302bc152093), (354,0x28208003e81e40ce03e01c00dc064016)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x418020801460c2600518330801460ba60051831a801460dba00518325801460c9e0051827f801460bba00518106801460bc60051810e801460bd200518323801460bde0051831f817ca0083027d0020c17d4008305f10020c17ac008305e50020c177c008304e10020c1934008306050020c1234008307810020c18040083048b0020c1eec008306030020c155c008300f30020c03ec008306070020c1424008307cf0020c1414008304e30020c140c008304e70020c014400830041002fc174c00bf0635002fc192c00bf064f002fc13fc00bf05dd002fc083400bf05e3002fc087400bf05e9002fc191c00bf05ef002fc18fc0be5005180448014600a205448020c18140083048d0020c1e04008306010020c122c008307bb0020c180c008305570020c03cc008300fd0020c03d4008306070020c138400830041002fc0f0400bf03c9002fc0f1400bf064f002fc0f1c00bf03a5002fc0a1400bf0497002fc0cf400bf0225002fc1dbc00bf0001002fc09ec00bf0049002fc08b400bf0261002fc0cc404b100418281801060a0e004182828010609c2004183b6801060bb6004182f0801060bce004182f680106088e00418379801060c0a00418246801060f0200418300801060916004183dd801060c06004182ab8010601e6004180868010601fa004183038010609ca0041827180106066a0041827380106050e0041802f80106067a00418049801060a5a004182a68010610ca00418341801060662004180f98010606b20041805080106008200bb8057802ee056e00bb8363815f2015f03b50057c125c082d00418020802be000600af8231802be021600af82be802be056e0422802fc180c00bf0607002fc0a1c00bf0605002fc123400bf0781002fc180400bf048b002fc1eec00bf0557002fc03cc00bf0103002fc03f400bf00f5002fc1c2400bf005f0057c1534015f08650057c0cc4015f00490057c1184015f00030057c15f4015f07ed0057c117c015f036700754017e00be00af81d9802be0f5a00af810f802be066200af81c6802be00020048802fc142400bf0609002fc180400bf021d002fc086400bf03fb002fc10ac00bf0645002fc0e6c00bf06e3002fc09ec00bf0359015b4007e0a0a001f82818007e093e001f82708007e0eda001f82ed8007e0bc2001f82f38007e0bda001f82238007e0c4a001f831d8007e0c0a001f82468007e0f02001f83008007e0916001f83dd8007e0c06001f82ab8007e01e6001f807d8007e01ee001f83038007e0a12001f83e78007e0a0e001f826f8007e09ba001f826d8007e0c52001f831f8007e0be6001f83108007e0bde001f82f48007e0bc6001f82ee8007e0c96001f82e98007e0ee2001f83098007e092e001f819e8007e003e005f803f8017e0ed6005f810c8017e0ede005f80268017e0002005f802f802be0276057e803fc0cec00ff0051003fc00a40105001f819e8007e09c2001f83258007e0ee2001f824f8007e06a6001f82848007e0f9e001f82838007e09c6001f819a8007e0c92001f80988007e043a001f832f8007e0ed6001f80268007e00520082800ec1414003b004f000ec140c003b0605000ec1234003b0781000ec1804003b048b000ec1eec003b0603000ec155c003b00f3000ec0164003b0709000ec0d1c003b00ff000ec0064003b00c5000ec06fc003b0659000ec127c003b04e1000ec14ec003b047b000ec1db4003b05db000ec1784003b05e7000ec17b4003b0447000ec1894003b063b000ec02c4003b00f5000ec004c003b036d000ec181c003b0509000ec1f3c003b0507000ec137c003b04dd000ec0cd4003b04db000ec048c003b0475000ec04a4003b0741000ec1e6c003b0629000ec1924003b063f000ec17cc003b05ef000ec17a4003b05e3000ec1774003b064b000ec174c003b076f000ec1e14003b0613000ec1664003b032d000ec0124003b0331000ec00a4003b082303b54006606a60019830280066091a001983c0800660c0200198245800660f7600198301800660aae001980798006601fe0019802c8006610ee0019801d8006601fa0019843c800660026001980278006604fa001982fa800660be2001982f5800660bca001982ef800660e120019830380066066a0019815a8006600fe001983f6800660afa0019805780066003a0019800c8007e003e00bb8091802ee00e600bb8094802ee025a00bb81c3802ee070600bb81bb802ee0cb200bb8340802ee110600bb81b2802ee09aa00bb83bd802ee015600bb805e802ee070a00bb81ad802ee09f600bb819280c2a015f057d0057c0cbc015f06070057c1804015f04df0057c1374015f03350057c136c015f04e10057c016c015f03730057c0e9c015f03b70057c006c015f00170057c1934015f08830057c18d4015f06c70057c000c0c25007f8197801fe06a6007f8302801fe091a007f83c0801fe0c02007f8245801fe0f76007f8301801fe0aae007f8079801fe01fe007f802c801fe10ee007f80ea801fe020a007f8081801fe01fa007f843c801fe0026007f8027801fe04fa007f82fa801fe0be2007f82f5801fe0bca007f82ef801fe0e12007f8303801fe09be007f826e801fe066a007f826d801fe09c2007f81b3801fe00fe00af817c802be033a00af80da802be0a8e00af811b802be094200af8057802ee106600bb82be802ee017600bf802d802fe06e600bf81d3802fe076e00bf800d802fe0c9a00bf8441802fe0c6a00bf8075802fe0d8e00bf822f8184a01770605005dc123401770781005dc18040177048b005dc1eec01770603005dc155c017700f3005dc075401770367005dc01fc017702f9005dc181c01770013005dc0d4c0177019d005dc151c017704a1005dc0d54017700ff005dc041401770059005dc06d401770237005dc173401770877005dc072401770103005dc21e40177004f005dc0db401770335005dc00740177001f005dc1cf401770129005dc0e1c01770377005dc19a401770681005dc19cc01770139005dc01440ea9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5ef0020c17cc0083063f0020c18a40083073f03234007e003a001f83028007e091a001f83c08007e0c02001f82458007e0f76001f83018007e0aae001f80798007e00b2001f83848007e068e001f807f8007e0032001f80628007e037e001f832c8007e093e001f80278007e04fa001f82fa8007e0be2001f82f58007e0bca001f82ef8007e09c2001f829d8007e08f6001f83268007e02e2001f80b58007e0162001f83038007e01da001f81a28007e06a6001f843b8007e0076001f80e48007e01f6001f843c8007e0026001f81b68007e0a12001f83e78007e0a0a001f826f8007e09ba001f82718007e066a001f826d8007e0a06001f82738007e003e0041824c801060e7e00418250801060946) (ReplayFast.packedGroup 2 0x20c09f4008305f50020c17c4008305eb0020c1794008305df0020c13840083064d0020c0db4008307bb0020c181c008306050020c1424008307cf0020c141c008305050020c138c008305030020c139c008305d30020c18d4008306330020c192c008304ff0020c17740083020d0020c178c008302250020c17a40083))))
def a6 : List (Nat × Nat) := [(12,0xe2024c0fa05d02080c005a00d), (14,0xe2024c0fa05d02080c005a01d), (15,0x1c404981f40ba04101800b4022004), (32,0x57f0e205f01b809303e81d00ac05401e0088038018), (63,0x8f00f806e02000f8068022007), (87,0x3c01760a004981c009801c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55807f8015600b20055843b801560076005580818015610f200558027801560e120055822f8015608c2005580018015601d6005582be8015606ce00558003801560fda005583fc801560802005582f480156058a005582f780156041e05f2800bc0d1c002f00b1000bc005c0195005183018014609f600518196801460f76005183028014609ca0051826f8014609ba005182718014609b60051827080146040a005182c28014604060051819e8014606a2005181598014607a200518308801460812005182f480146027a005182f180146007e005182ee801460a7600518325801460162005182e98184a001f04e50007c138c001f039d0007c102c001f02b301014001e0c060007827d8001e06d2000780008001e065a0007802c8001e0076000783028001e091a000783c08001e0c02000782458001e0f76000782ab8001e01e6000780ea8001e1066000780c58001e073a000784468001e0b0a000781b78001e034a000782a38001e0856000781aa8001e026a014e8000c007c000300190000c18140003048d0000c1e04000306010000c122c000307bb0000c180c000305570000c03cc000300ff0000c0164000308770000c00ec000301050000c21e4000305070000c1414000304df0000c1374000304db0000c140c000304e10000c001c0003000d0000c003c000300010028c15f400a30051002ac16bc00ab0789002ac17cc00ab05ef002ac17a400ab05e3002ac1fe400ab05dd002ac015400bb0369002ec20cc00bb088d002ec0f6400bb01b5002ec192c00bb0237002ec174c0c25005583f68015606ce0055830280156091a00558300801560916005583dd801560e120055802a8017602b6005d821a8017606b202b6802ac06cc00ab04d5002ac06c400ab005d032c401460afa005180e4801460366005180278014606da0051830280146091a00518300801460916005183c0801460f760051838480146066a0051801e8014610660051814f8014609aa0051832c80146038a0051802a8014608e60051802e8014609a6005180dc80146058a005180d7801460cd6052e800fc1814003f048d000fc1e04003f0601000fc122c003f07bb000fc180c003f0557000fc03cc003f00ff000fc0164003f0877000fc00ec003f0105000fc040c003f00fd000fc21e4003f0013000fc0d1c003f004f000fc09f4003f05f5000fc17c4003f05eb000fc1794003f05df000fc1c24003f0559000fc141c003f0505000fc137c003f04dd000fc136c003f0503000fc1384003f061d000fc0ddc003f037b000fc0e14003f05d3000fc1934003f064b000fc1754003f05dd000fc178c003f05e9000fc17bc003f05f3000fc1e24003f020f000fc16bc003f0359000fc0adc003f057d000fc026c003f06c7000fc02ac003f0693000fc0cb4003f04bf000fc051c003f037d000fc03ac003f029f000fc117c003f04fb000fc0074003f000b000fc0154003f061f000fc1964003f00b1000fc08dc003f01bb00644007609ca001d82718007606e2001d81598080a00330605000cc123400330781000cc18040033048b000cc1eec00330603000cc155c003300f3000cc03fc00330059000cc21dc0033003b000cc0724003300fd000cc21e400330013000cc0d1c0033004f000cc09f4003305f5000cc17c4003305eb000cc1794003305df000cc1c2400330559000cc137c003304dd000cc136c003304e1000cc0d4c00330019000ec14ec003b00c5000ec11ec003b00b1000ec05ac003b01bf000ec1934003b0659000ec1754003b049f000ec0074003f001f0028c187400a3037b0028c0e1400a305d30028c010400a3064b0028c11c400a305dd0028c187c00a305e30028c17a400a305ef0028c17cc00a3020f0028c0d6400a300a10028c0adc00a3057d0028c00140d8d001f800e8007e0a0a001f80278007e0a06001f83028007e091a001f83c08007e0c02001f82458007e0f76001f83018007e0aae001f80798007e00b2001f83848007e068e001f807f8007e0032001f80628007e037e001f832c8007e093e001f82708007e0a76001f823d8007e0eda001f82ed8007e0bc2001f82f38007e0bda001f82238007e0c4a001f831d8007e02e2001f80b58007e068a001f843b8007e0076001f807e8007e01ea001f843c8007e0026001f83038007e0a12001f83e78007e0a0e001f800f8014608aa005182388014601760051819e8014600920051839b80146066200518028802fe0c5200bf8313802fe0c7e00bf82d7802fe0be600bf831b802fe007a00bf82f7802fe0bd200bf83fc802fe050a00bf8174802fe0e9e00bf834d802fe068200bf8363815f200a300130028c00ec00a306050028c123400a307810028c180400a3048b0028c1eec00a306030028c155c00a300f30028c03fc00a300590028c006400a3053b0028c0d1400a303470028c031400a3016b0028c05c400a3001d0028c1c2400a301bf0028c196400a3001f0028c115400a304710028c02ec00a301c90028c0db400a3073f0028c128400a100bb8303802ee0c0600bb8272802ee09ba00bb8271802ee09b600bb8057802ee00be00bb827c802ee0fb200bb8049802ee040a00bb80f1802ee050a00bb80f0802ee045a00bb815b802ee04c200bb81728095a012703f70049c125c0755005f81c68017e092e03968028c181400a3048d0028c1e0400a306010028c122c00a307bb0028c180c00a305570028c03cc00a300fd0028c03ec00a300f50028c181c00a3033d0028c012400a307370028c0cc400a30051002fc017c012703ab0049c0ed4012707ad0049c0ec4012702850049c0ba4012705550049c1a6c012700e50049c1b1c0af9005f819e8017e0c0e005f83028017e0c06005f83008017e043a005f81128017e072a005f81ce8017e0732005f81c78017e050a005f81748017e0aaa005f834d8017e01ca005f8363815f200a306070028c180c00a306010028c0fec00a3042b0028c108400a302850028c0ba400a3074f0028c1a6c00a303410028c1b1c0af9) (ReplayFast.packedGroup 3 0x4e3001fc1384007f05d9001fc192c007f0633001fc11ec007f04f9001fc0814007f0585001fc080c007f00cb001fc0cf4007f03d7001fc0d44007f003f009e401760c0e005d8301801760a12005d82748017609ca005d8270801760afa005d802e802860be600a182f7802860bd200a182f1802860ff200a182ee80286050a00a18116802860c9600a181ec80286056e00a18130802860a1e0542802ec09f400bb05f5002ec17c400bb05eb002ec141c00bb0505002ec140c00bb04e1002ec1e2400bb020f002ec16bc00bb0359002ec12cc00bb003d002ec192c00bb02b7002ec19540bb90055800f801560c0a00558246801560f0200558300801560916005583dd801560c06005582ab8015601e6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f826e800fe09b6003f8281800fe09c2003f8309800fe0ba6003f802e800fe0686003f8008800fe007e005182ee801460bc6005182f4801460bde005182f9801460f1200518107801460b5e0051825980146013600518326801460156005180a3801460c660051802880a7a007f05d3001fc0cb4007f0347001fc1eec007f0603001fc1394007f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3f8301800fe0aae003f8079800fe01fe003f800b800fe0282003f807e800fe04fa003f82fa800fe0be2003f82f5800fe0bca003f82ef800fe0a0e003f8282800fe09be) (ReplayFast.packedGroup 0 0xfe065a003f8302800fe091a003f83c0800fe0c02003f8245800fe0f76))))))
def a7 : List (Nat × Nat) := [(0,0x1c404981f40e004101800b4032009), (3,0x3880f9054824c0fa07002080c005a009), (7,0x7c83c017009304401c0090018), (11,0x9600f0076030016809002200b), (12,0x71012607d02e810406002d), (14,0x7c83241700930480220030010), (15,0xe2024c0fa07002080c005a010), (31,0x1c404981c00d406402e015808203001700b4048018008802400c004), (42,0x1c404981f40e004101800b4012007), (47,0x2ec1400980498130038018), (73,0x2ec15c0a0049813005c01c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f8284800fe0f9e003f8283800fe0a0a003f8274800fe09c6003f8281800fe09fa003f8275800fe09ea003f81b2800fe007e005780828015e0392005784038015e10aa005780e38015e038a005782898015e0036005780848015e04a2005781258015e0bd2005781a28015e0bde005782d88015e0be6005783118015e094a005780f58015e0c520057831f8015e0e7a005781d58015e01aa0372801fc13a4007f0607001fc13f4007f04e3001fc180c007f04f7001fc13ac007f04f5001fc0d0c007f0001001fc0db4007f0601001fc155c007f048b001fc1e04007f07bb001fc1814007f04e7001fc1a64007f0729001fc0cf4007f0385001fc1e0c007f0833001fc0adc007f0591001fc2194007f0513001fc1d8c007f0375001fc092c007f0373001fc021c007f0551001fc0834007f0371001fc1d7c007f054b001fc0b1c0f65003b8301800ee09ee003b8000800ee009e003b81b6800ee0c02003b82ab800ee0916003b83c0800ee0f76003b8303800ee0c0a003b8284800ee0f9e003b8283800ee09c6003b8273800ee06d6003b80da800ee036e003b80dc800ee0c52003b800c800ee003e003b827e800ee0076003f8437800fe0d32003f8394800fe067a003f81c2800fe0716003f8432800fe0fce003f8144800fe0ec6003f81ba800fe06e6003f8043800fe041a003f8429800fe06e2003f83af800fe0a96003f816080c5a007704eb001dc181c007704fd001dc180c007704f7001dc0d0c0077034b001dc09f4007705f5001dc18040077048b001dc1eec00770507001dc141400770503001dc06cc00770819001dc201c00770855001dc0d5c007705a3001dc006c00770235001dc17a4007705ef001dc17cc00770789001dc083c0077063f001dc16bc0077029f001dc068c00770695001dc06c400770611001dc0454007701df001dc0e54007700d501b84007e0c06001f81bc8007e07d6001f81f98007e01aa001f81f08007e0fda001f817e80ada00370559000dc1384003705e3000dc1fe4003705dd000dc03540037061d000dc0ddc0037064b02e9400660a0a001982748006609c6001982818006606ca0019826c800660c7e001982f9800660bde001982f4800660bc6001980098006609fa00198275813d2002704e10009c0f340027065103b64000606da00018301800060026000180008006601b20019843f8006609ee057c8000c0d1c0003036d0000c18140003048d0000c180c000306010000c155c0003048b0000c1e04000307bb0000c181c000300f30000c03fc000301c90000c0164000300190000c00040037016b000dc0324003700ef03e8400060f760001830280006091a000183c0800060c0200018245800060c06000182ab8000601e6000180e4800060032000180288000601fe0001802c8000610ee0001801d8000601fa0001843c80006009e000181b6800060e120001830380006066a0001800f80006002e000180008006e0036003f802a800fe0afa003f801f8015e0cb2005780e28015e036a005780778015e0372005782e28015e00ae005d8107801760316005d812f801760be6005d82f7801760bd2005d83fc801760fda005d817e80ada00af01b3002bc013c00af0601002bc122c00af0781002bc1eec00af0709002bc138c00af0335002bc0d6400af005d002bc0da400af02c5002bc068c00af01b1002bc127400af0057033a40176111a005d84198001a007f0335001fc1804007f07bb001fc1814007f048d001fc1e04007f048b001fc180c007f0557001fc03cc007f0879001fc03f4007f00ff001fc0164007f0877001fc0724007f0019001fc0144007f001f001fc005c007f0001001fc006c007f0055001fc15f4007f003b001fc0754007f004f001fc1414007f0503001fc1384007f04d5001fc1364007f005d001fc12cc007f003f0050c1db40143063b0050c176c014306250050c1784014304470050c17b40bcd005d819a801760c02005d83dd801760c0a005d8246801760f02005d8245801760c06005d82ab8017601e6005d843c8017601fa005d807f8017600b2005d843b801760392005d800c8017600a2005d800f80176002e005d8000801760036005d802a801760afa005d80c5801761066015a802ac0d0c00ab088303634014606da005182678014609a601c4800dc00040037001f000dc006400370605000dc123400370781000dc18040037048b000dc1eec00370603000dc155c003700f3000dc03fc00370059000dc21dc003701c9000dc03f400370879000dc004c00370347000dc0db400370607000dc1424003704db000dc11340037001b0028c1a8400a300c50028c03bc00a301710028c071400a304890028c133c00a304d50028c195c00a306090028c014400ab057d002ac1b1c00ab00a9002ac026c00ab035b002ac19e400ab015b002ac056400ab0107002ac15fc00ab008f002ac1cac00ab033d002ac181c00ab0885002f401460a0a00518027801460a06005183dd8014600320051830280146091a005183c0801460c0200518245801460c06005182ab8014601e6005180e48014606da0051830380146003e0051807f80146068e005183508014601de005180e28014609b20051827080146089a005183b6801460bb6005182f0801460bce005182f680146088e00518312801460c760051826a8014600b20051843b801460076005180ea8014610f20051801f801460316005184198056a007f0781001fc1814007f0601001fc141c007f0359001fc001c007f0833001fc00f4007f088d001fc16bc007f036f001fc0694007f0547001fc189c007f0355001fc04dc029d0007821a8001e056e04008000c007c000300190000c18140003048d0000c1e04000306010000c122c000307bb0000c180c000305570000c03cc000300ff0000c0164000308770000c00ec000308790000c013c000307090000c0004000f00550003c00fc000f04550003c0024000f06590003c15f4000f04d50003c001c00a3015b0028c10d400a304010028c0d64056d) (ReplayFast.packedGroup 3 0x3b81a1800ee0696003b8000800ee0c0e003b801d800fe06c6003f8071800fe01ae003f81bc800fe06f6003f827e800fe09d6003f8142800fe0fda003f8116800fe047a003f811d800fe03ca016e801dc0d2c00770001001dc18140077048d001dc180c00770601001dc155c0077048b001dc1e04007707bb001dc181c0077003b001fc00fc00af0379002bc0fac00af001f002bc1ca400af00d5002bc20cc00af03e1002bc0fbc00af0285002bc1fb400af022d002bc0adc00af083d002bc1d9c00af05c1002bc163400af083b002bc0ab407d1003f801d800fe0c06003f827b800fe0686003f81a5800fe0002003f8027800fe04fa003f81b6800fe0c0a003f8246800fe0f02003f83dd800fe0c0e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5780b78015e03ba06d4801fc13ac007f0607001fc13f4007f0603001fc0d24007f0285001fc20fc007f00dd001fc1fb4007f022d001fc077402dd003b8301800ee09ee) (ReplayFast.packedGroup 0 0x5782758015e0c0e0057827e8015e0c060057827b8015e0c020057813a8015e04e6))))
def a8 : List (Nat × Nat) := [(0,0x1c404981f408202d), (3,0xe203e01cc0a904981e00e002e), (9,0x2fc02b012602c), (12,0x6da05d82e015209303e81d40ac02c), (13,0xc680ae0498240082031), (15,0x3880ac054824c12007e038010406202c), (29,0x71015209304801f4082031), (31,0x7101600af05682a4126091), (40,0x2f808003e81cc0b803c), (42,0x9401c80d406401b80c005a0290090028010004), (43,0xe203dc1e00b005682a4126091)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6070086c13f4021b00e10086c0d2c021b00010086c1814021b06010086c1424021b04e10086c0ed4021b03ab0086c218c021b02850086c08fc021b05790086c022c021b05b70086c1adc021b03b30086c1654021b03af0086c0aac021b07a50086c1c8c021b03bb0086c1fcc021b02e70086c0c84021b02570086c1ecc021b02310288401ae0c0e006b801d801ae0afa006b8069801ae01c6006b827e801ae01c2006b81a5801ae0002006b8027801ae06da006b8302801ae091a006b8301801ae0c02006b82ab801ae0f76006b8284801ae0f9e006b8283801ae0a0a006b8281801ae09c2006b834c801ae0392006b8086801ae076a006b83b8801ae0756006b81d3801ae050a006b811f801ae10de006b8325801ae0b6e006b835b801ae06d6006b82ee801ae0762006b81d7801ae0bc6006b82f4801ae0bde006b82f9801ae0262006b808d801ae00d6013b8314804ee0c7e013b826c804ee025601c48098c181c026306030098c0a14026303a50098c07b4026307510098c1a241009011b83038046e0c06011b83008046e0aae011b83028046e0f76011b834c8046e0366011b80a08046e01f6011b827e8046e0916011b83c08046e0ace011b834b8046e0ac6011b80748046e071a011b81d98046e09f2011b82d68046e0f4a011b82b98046e06a2011b826a806c2021b06070086c180c021b06010086c155c021b06050086c1eec021b06990086c0724021b01050086c03e4021b003b0086c15f4021b00d30086c038c021b04fd0086c0d2c021b00010086c0db4021b048d0086c1e04021b05090086c1384021b00d70086c17cc021b05ef0086c17a4021b05e30086c1fe4021b05dd0086c08fc021b086f0086c0dac021b010b0086c0194021b05b10086c11ec021b08270086c1db4021b05db0086c1784021b05e70086c17b4021b06210086c07a4021b06bb0086c1b5c021b07150086c1444021b059d0086c13c4021b023104004042e0c0e010b83018042e050a010b80838042e03da010b83a88042e0d1208048083c1384020f03bd03b54038e000200e383018038e0c0200e382ab8038e0f7600e383038038e0c0a00e380098038e07c200e381d48038e0bc600e381428038e0bd200e382f78038e0be600e3806a8038e0d3200e380e48035e0c0e00d783018035e0c0200d782ab8035e0c0a00d783dd8035e0d3200d7807c8035e009e00d781b68035e091a00d782848035e0f9e00d782838035e0a0a00d782818035e0e7200d783148035e0c7e00d7839e8035e01e200ba806ac0ea401ab07bd006ac021401ab057901df402ee091a00bb834c802ee01f2073a801dc0d2c00770001001dc013c0077036d001dc18140077048d001dc180c00770601001dc155c007707bb001dc181c00770509001dc1f3c00770507001dc141400770503001dc00ec017700a1005dc004c017705e3005dc17a4017705ef005dc17cc017700bb006ac1a6401ab00f9006ac072401ab00c5006ac0ea401ab0739006ac18a401ab063f006ac1cf401ab00f1039d403160c0e00c58301803160c0200c582ab803160c0a00c583dd803160d3200c580ea80316039200c5807b80316000200c58009803160bc600c582f4803160bde00c582f980316009e00c58245803160f0200c58284803160f9e00c58283803160a0a00c5828180316017e00c581df80316018600c5811380316044600c581f480316072600c5842880316037200c58314803160c7e00c58239803160226074a8061c181c018704ff0061c15dc018703530061c180c018704f70061c00040187004f0061c0db4018706050061c1234018707bb0061c1424018707cf0061c141c018704e50061c138c0187052b0061c125c018708530061c0e4c018703e50061c211c018708510061c0fac018701b90061c05a4018706290061c00640dcd00bf8303802fe09fe00bf81b6802fe109600bf810d8214a0177034b005dc00ec017700a1005dc00040177036d005dc181c01770603005dc1394017704e3005dc139c0177033d005dc20440177052b005dc13fc01770853005dc0e4c01770847005dc021c01770809005dc0efc017703e1005dc0a1c017701ed0299402860c0600a1827b80286000200a181b6802860c0200a182ab802860f7600a18303802860c0a00a182748028609c600a1827e8028609d600a1827a80286014200bb82d1802ee100e00bb82c8802ee0d3200bb817f802ee060600bb819e802ee00ba00bb82d6802ee10da00bb81438164a014304e90050c181c014304fd0050c138c014306030050c13dc014304eb0050c13d4014303650050c0d0c014300010050c0db4014306050050c1234014306010050c122c0143023b0050c08d4014302710050c09d40143032d0050c0764014301dd0050c0174014303570050c215c014305130050c1b44014301e70050c07e4014301e90050c07d4014308690050c1534014300f90050c03dc014301b30050c0724014305930050c02fc014300c30050c0284017700bb0062c17a4018b05e302ee4030e09d200c383038030e09fa00c382718030e0c0600c3827b8030e09d600c3827a8030e06ca00c381b68030e0f7600c383028030e083600c381dc8030e025e07dc805fc13a4017f0607005fc13f4017f04e3005fc180c017f04f7005fc13ac017f04f5005fc0d94017f036d005fc1eec017f0605005fc0eb4017f0407005fc04bc0fb900bb83dd802ee0c0600bb8300802ee09c200bb805d802fe072200bf808d820da0177064b005dc1dac0177076f005dc046c0e2500b1825b802c6036e00b18325802c60ed600b182d8802c600ca07708050c013c0143027d0050c17d4014306050050c1234014306010050c122c014307bb0050c17bc014306110050c17cc014306230050c1a54014301a30050c083c01430163037f4017609d6005d83038017609fa005d83018017609ee005d82848017609d2005d82728017609c2005d813b80176045e005d8288801760482005d83c68094200b30607002cc13f400b3033d002cc21b410d5) (ReplayFast.packedGroup 3 0x143811f8050e0af20143808d8050e0792014380978050e0d6e03c4809dc139402770603009dc13e4027704e3009dc0cdc02770205009dc16b4027701e3009dc181c02770605009dc1804027704e7009dc0fd4027703c1009dc0fec02770287009dc085402770573009dc0d54027702bd009dc10040277072702024046e0c06011b82d68046e06a2011b827c8046e066e011b81b68046e0c0a011b82468046e0c02011b82458046e0f76011b83038046e050a011b84378046e0af2011b81b58046e0786011b81e38046e0ae6011b81e58046e09aa011b80aa8046e038a011b80e5806ba021b06030086c00ec021b057d0086c034c021b00e30086c01ac021b00590086c13e4021b03370086c0cf4021b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6b8271801ae01c6006b827e801ae00d6010d819e8043600b2010d819b8043609f2010d82d680436040a010d80f180436021a014380428050e01220143809d8050e050a) (ReplayFast.packedGroup 0 0x6b801d801ae0afa006b8070801ae01a6006b8000801ae0c0e006b8301801ae09ca))))
def a9 : List (Nat × Nat) := [(29,0x3880a904981f4082031), (44,0xe202b4130093048810405c021), (46,0x1c407b039017c0b005682a412602c), (53,0x71013809304881f4082031), (80,0xe202c015a0a904982440fa041), (88,0x17402740a204f02700fa06b01f00f007602a), (93,0x30017609c04001f40aa04101d808003a01a), (95,0x38817e056027c13a09304881f407c02c), (97,0x7102f80ac054828013c09d04982440fa041), (98,0x1c405602a413a09304881f4082020), (106,0xbe05782b01380930488104058021), (107,0x6af0e205f013809303e810404001d), (113,0xe202b013809304881f408202e), (131,0x2e8027812601e), (133,0xba01c407e03ec1600af055024c12201e), (141,0x1c406402bc15a09904982440fa06002e010405201e), (152,0x7101f80fb05802bc15409c049824403c01c), (157,0x71015c0a004c824c12207d030010405c01e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1378272804de09ce0137819e804de0b1e01378429804de06a601378070804de0f4e013781b8804de010e013781ba804de050e01378432804de042a013782a6804de03e201378437804de06aa0137815e804de0702013781b5804de0716013782e6804de038a013780e1804de0b9e013780d2804de0912082c8070c138401c303770070c156401c3061d0070c174c01c3064b0070c177401c305e30070c17a401c305ef0070c17cc01c300010070c0de401c306050070c123401c307810070c180401c3048b0070c1eec01c306030070c155c01c3003b0070c03cc01c301c90070c06cc01c301010070c013c01c3036d0070c181c01c303430070c13dc01c308190070c201c01c308550070c0e2401c303570070c0dec01c304d50070c071401c300ef0070c06dc01c301a90107401ae09c2006b81bb801ae0ab2006b830e801ae0ba6006b8325801ae0bba006b82f1801ae0bd2006b82f7801ae0be6006b8000801ae06f2006b8302801ae091a006b83c0801ae0c02006b8245801ae0f76006b8301801ae0aae006b801d801ae01e6006b80e4801ae06e6006b806b801ae067a006b83df801ae0ec6006b8086801ae09f2006b8432801ae06860854801dc180c00770601001dc155c007707bb001dc181c00770605001dc1564007704e1001dc00ec00d7057d0035c037c00d7006b0070c187401c303770070c174c01c3064b0070c177401c305e30070c17a401c305ef0070c17cc01c300e1009bc0dcc026f010d009bc1a64026f01c9006b4043606e6010d819e804360f7e010d8048804360f4e03828070c181c01c3003b0070c15f401c300df0070c000401c3006b0070c0de401c304fd0070c034c01c3037b0070c21bc01c306030070c0a1401c300e10086c0e14021b034b0086c0db4021b06010086c155c021b07bb0086c1814021b04e50086c139c021b010d009bc1a64026f033d009bc163c026f0853009bc1e9c026f0371009bc021c026f0375009bc0854026f075d009bc0b0c026f02bd009bc1a24026f02f1009bc0b6c0b39010d819c8043609c2010d801d804360afa010d806f8043600d6010d81bb804360ab2010d830e804360ba6010d8325804360bba010d82f1804360bd2010d82f7804360be6010d80008043606f2010d807080436070a010d80698043606f6010d81a580436009e010d830280436091a010d8303804360a12010d83e7804360a0e010d8282804360a06010d80e48043603aa010d8086804de00b6013780f5804de06fe0137809b805ae0242016b8095805ae0c52063e809bc1384026f003b009bc15f4026f00df009bc01ac026f0377009bc1564026f061d009bc174c026f064b009bc1774026f05e3009bc17a4026f05ef009bc17cc026f0001009bc0de4026f00d3009bc0dec026f086f009bc0dac026f0607009bc0db4026f034b009bc13f4026f00e1009bc0e14026f0603009bc0a14026f023f009bc050c026f004f009bc1814026f048d009bc1e04026f07bb009bc1804026f0509009bc1f3c026f0507009bc1414026f0503009bc0714026f01c3009bc1354026f04d9009bc135c026f0163009bc0e24026f063f009bc083c026f0871009bc18a4026f07f3009bc0e2c026f01a5009bc1734026f0531009bc0e04026f013700b5c07c406e9010d81bc8043610de010d81b5804360c0e010d827e804360c02010d83f3804360c06010d81428043606da010d83dd8043606a6010d80a780436038a010d80f58043606ca010d826a804360b36010d81c48043609f6010d8192804360f6a010d816380c2200d7003b0035c15f400d700e10035c034c00d7034b0035c000400d7036d0035c181400d7048d0035c180c00d706010035c155c00d707bb0035c181c00d704e90035c139400d7006b0086c0ce4021b04ff0086c15dc021b03530086c043402d7086100b5c1ee402d701e700b5c0cf402d7069900b5c072402d7014f00b5c0ff402d706b700b5c0a9c02d702e100b5c09fc02d7024b00b5c13c402d704ef00b5c1fa402d7059f00b5c0bcc02d7051b00b5c147404ed014f81b68053e0f76014f83038053e047e014f84378053e049e014f81b58053e06be01c28086c0db4021b00010086c00ec021b057d0086c034c021b00e10086c01ac021b010d00a7c0cec029f060700a7c13fc029f057700a7c0d2c029f004f00a7c1814029f048d00a7c180c029f060100a7c155c029f078100a7c1eec029f001300a7c0f84029f03eb00a7c178c029f05e900a7c17bc029f05f300a7c053c02d7033d00b5c089c02d7022300b5c1a6402d703e900b5c166c02d7039300b5c165c02d701c900b5c069c02d702a700b5c214402d7084d00b5c0d7c02d701bb00b5c0b9c02d702f300b5c1a7402d7035b00b5c1da407dd014f801d8053e0afa014f80698053e0002014f81f08053e06da014f80708053e00d6014f80868053e0676014f83038053e09fe014f819c8053e0c06014f83008053e0aae014f83c08053e0f76014f83028053e09c6014f82738053e0422014f84298053e029e016b80f7805ae03ea016b81f3805ae0b32016b81c9805ae0b2e016b8424805ae10a2016b834c805ae01e2016b807d8159a029f000100a7c00ec029f057d00a7c0384029f03eb00a7c0db4029f060700a7c01ac029f04ff00a7c214c029f02ab00a7c180c029f00d300a7c0f84029f028500a7c0434029f033b00a7c15dc029f035300a7c037c029f034b00a7c1814029f060100a7c07ec029f014300a7c0a04029f014f00b5c0fcc02d702e700b5c0c8402d705a100b5c09d40631014f80008053e0c0a014f82468053e0c02014f82458053e0c06014f80da8053e10a2014f81c98053e09f2014f82b98053e03b6014f81f78053e07c6014f83928053e0396074c80a1c13a4028704e700a1c0a0c0287075100a1c1e4c028702e702ce404360c0e010d830180436021a014381f08050e077e014381428050e0436014380f681532021b04ff0086c0ce4021b08610086c1ee4021b021b0086c0f04021b03c90086c08fc0d6d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x60900b5c17ec02d704fd00b5c181402d7048d00b5c1e0402d7060100b5c122c02d707bb00b5c155c02d7003b00b5c03cc02d701d500b5c03f402d7048700b5c135402d704d700b5c0e2402d704fb00b5c1e7c02d7085700b5c21c402d7063100b5c1fcc02d7009b00b5c0e2c02d705290055404de00d601378281804de0a0e01378282804de09c2013781bb804de0ab20137830e804de0ba601378325804de0bba013782f1804de0bd2013782f7804de0be6013783c4804de0a12013781c3804de0c1201378303804de0002013781bc804de09fa01378302804de091a013783c0804de0c0201378245804de0f7601378301804de0aae0137801d804de01e6013780ea804de0392013781b6804de0e12) (ReplayFast.packedGroup 2 0xb5c000402d7037900b5c21bc02d7036b00b5c181c02d7060300b5c0a1402d7057d00b5c140c02d7050700b5c141402d704e100b5c0ddc02d7055900b5c187402d705d300b5c192c02d705dd00b5c178c02d705e900b5c17bc02d705f300b5c1e2402d7050900b5c0e1c02d7))))
def a10 : List (Nat × Nat) := [(29,0x1c404981f4082031), (53,0x71013809304801f4082010), (112,0xe202a412609003e8170082010), (134,0x5b82a01380930480104042010), (155,0x71012609003e8104042010), (161,0x1f80f105f02f01760b005782a812608e), (167,0xe205f01780b005782b412608c03e817007802c), (181,0x1c405782a012609003e81d4082010)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x119819e8046604320119837b8046606aa011981cc804660232013e809bc181c026f0603009bc1804026f04e5009bc139c026f04e1009bc056c026f03db009bc110c026f009f009bc0a24026f070d009bc033c026f0427009bc0cc4026f002f009bc14dc0ed500e1830280386036e00e183038038601de00e18246803860f0200e1830080386091600e183dd803860c0600e182ab80386007600e1807980386036600e1808080386009e00e18283803860a0a00e18281803860f1200e18107803860fea00e180d480a7a00d700010035c013c00d706070035c0de400d7006b0070c05c401c300e1009bc01ac026f04e1009bc0ddc026f0559009bc1874026f05d3009bc192c026f05dd009bc178c026f05e9009bc17bc026f05f3009bc181c026f0001009bc0de4026f04fd009bc1814026f048d009bc1e04026f0601009bc122c026f07bb009bc180c026f0557009bc00ec026f00f3009bc0724026f00fd009bc013c026f027d009bc15f4026f016b009bc0dec026f0097009bc04dc02d3062300b4c1ec402d3038300b4c069c02d3016900c5c12ec0df901698301805a60c0e01698302805a60f7601698246805a60f0201698300805a60916016982ab805a6007601698079805a6039201698027805a60002016981bc805a600d6016980b8805a606da016980b48062e038a018b80da8062e0716018b81448062e0202018b82be8062e02d6018b81bd8062e012e018b80778062e0a72018b80db8062e0a06018b82838062e0a0a018b82708062e06ee018b82ac8062e0c3a018b82e98062e0c96018b82ee8062e0bc6018b82f48062e0bde018b82f98062e0f12018b82848062e070e018b83048062e0366018b82748062e09ca018b81078062e0dde018b81ac8062e0352018b81c28062e0aa6018b81c48062e0fce018b827d809da02d3060500b4c123402d3004f00b4c1e0402d3060100b4c122c02d307bb00b4c180c02d3055700b4c00ec02d300f300b4c072402d304e100b4c0ddc02d3055900b4c187402d305d300b4c192c02d305dd00b4c178c02d305e900b4c17bc02d305f300b4c000402d3037900b4c181c02d304fd00b4c01ac02d3027d00b4c04dc02d3062300b4c1ec402d3038300b4c069c02d3057d00b4c05ac02d3037b00b4c025c02d3050300b4c141c02d3050500b4c1e2402d305f500b4c17c402d305eb00b4c179402d305df00b4c193402d305d500b4c142402d3038700b4c182402d300fd00b4c137c02d304dd00b4c136c02d3048700b4c135402d304d700b4c02b402d3069300b4c1f8c02d3038900b4c0cb402d3061100b4c02d402d304fb00b4c007402d3000500b4c002c0c3d013780b4804de0c02013782be804de02d6013781bd804de012e01378303804de009e01378000804de06f201378035804de02e20137809b8062e0672018b82708062e06ee018b82ac8062e0c3a018b82e98062e0c96018b82ee8062e0bc6018b82f48062e0bde018b82f98062e09fa018b83028062e091a018b83c08062e0916018b83dd8062e0c06018b82ab8062e0076018b80798062e0392018b80818062e0202018b807e8062e01ee018b81b68062e0e12018b82848062e0f9e018b82838062e0a0a018b82818062e069e018b82d38062e0b36018b81048062e0f4e018b84328062e06e2018b81ba8062e0096018b80758062e031601bb831f806ee0c5201bb80dc806ee0de201bb80e2806ee02da01bb80b1806ee090e01bb8107806ee097e00aa80c5c0d9c0317004b00c5c0db4031704d900c5c11cc0317071d00c5c07040317074b00c5c06d4031700ef00c5c06dc0317016d00c5c04540317026b029c405a60c02016982be805a602d6016981bd805a6012e01698303805a6009e01698000805a606f201698035805a602e20169819c805a609c2016981bb805a60ab20169830e805a60ba601698325805a60bba016982f1805a60bd2016982f7805a60be601698302805a6091a016983c0805a60916016983dd805a60c06016982ab805a6007601698079805a60392016980d9805a60202016981b6805a60a12016983e7805a60a0e01698282805a60a060169802d805a603d6016981bf805a6031601698314805a60c7e0169826c805a6038a016980e0805a606d6016980da805a601de016980db805a602da016980b4806ee071601bb829c806ee041e01bb81c2806ee051201bb81b0806ee035201bb83f3806ee063201bb818e80e220317000100c5c0de40317006b00c5c181c0317033900c5c016c031701eb00c5c0dfc031704fd00c5c163c0317060100c5c15f40317016b00c5c0dec0317009700c5c013c0317017100c5c04dc031704e100c5c0ddc0317055900c5c1874031705d300c5c192c031705dd00c5c178c031705e900c5c17bc031705f300c5c18140317048d00c5c1e040317048b00c5c1eec0317060300c5c155c0317003b00c5c03cc031701c900c5c03f40317027d00c5c17d40317036d00c5c13a4031704e500c5c06e4031706f100c5c07140317016d00c5c05a40317016300c5c121c0317036500c5c13540317038500c5c083c031700ab00c5c1a4c0317038900c5c1f9c0317035900c5c0d6c0317061100c5c13ec0317055300c5c0c2c0317030700c5c09dc0317032500c5c0acc031702870114405c6067201718270805c606ee017182ac805c60c3a017182e9805c60c96017182ee805c60bc6017182f4805c60bde017182f9805c60a12017183e7805c60a0e01718282805c60a06017181a9805c600b6017180f5805c606fe01718090805c6025601718314818fa02d7006b00b5c0ce402d704e100b5c0ddc02d7055900b5c187402d705d300b5c192c02d705dd00b5c178c02d705e900b5c17bc02d7000100b5c0de402d7060500b5c123402d7078100b5c180402d7048b00b5c1eec02d7060300b5c155c02d7003b00b5c03cc02d701c900b5c013c02d7027d00b5c0db402d7060700b5c21bc02d7036b00b5c05ac02e301c500b8c071c02e3035300b8c042402e3005b00b8c07ac0c45) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x51008cc0ce402330807008cc0d5c0233050b008cc0d0c02330855008cc20640233006b008cc06cc02330141008cc040402330001008cc013c02330709008cc0cd4023304e7008cc0384023305f3008cc17bc023305e9008cc178c023305dd008cc04dc023301a9008cc097c02330289008cc0a0c0233011900b4c0d0402d3047900b4c039c02d3002100b4c16a402d3068100b4c19e402d301b100b4c1a5402d307cd00b4c091c02d3032d00b4c127402d3052f00b4c084402d3065900b4c066402d3033d00b4c1a1402d3045b02bf404660c0601198303804660512011983dd8046609ca01198273804660e1a011980678046606620119801780466020e0119843280466043a0119829b80466100a) (ReplayFast.packedGroup 2 0x8cc1814023307bb008cc123402330781008cc18040233048b008cc180c02330557008cc00ec023300f3008cc0724023304e9008cc181c023304fd008cc138c023304f7008cc13ac023304f5008cc0d940233036d008cc0714023301b9008cc06dc023300ef008cc06d40233036b008cc07040233))))
def a11 : List (Nat × Nat) := [(53,0x38809304801f4082010), (112,0xd5e1c407c039812607d03d819008202f), (140,0x3880ad054827412609003e817008202f), (155,0x174038812e07c02b812607e03c01a80c803e01800bc054011), (184,0xbb056827412609003e81740ac010)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d82f4802760bc6009d82ee802760376009d8096802760c0a009d8246802760f02009d8300802760916009d83dd802760c06009d82ab802760076009d8079802760392009d8274802760c0e009d827e8027609c6009d827b8027609d6009d827a8027606ca009d82b280276100e009d8286802760a16009d840c80276009e009d8283802760a0a009d82818027609c2009d83b6802760bb6009d82f0802760bce009d82f680276088e009d8312802760c76009d8313802760892009d804e802c6053e00b18225802c60c2a00b18257818b2013b0605004ec1234013b0781004ec1804013b048b004ec1eec013b0603004ec155c013b003b004ec03cc013b01c9004ec13a4013b0607004ec13f4013b04e3004ec13dc013b04eb004ec13d4013b0365004ec0454013b006b004ec0384013b05f3004ec17bc013b05e9004ec178c013b05dd004ec06ec013b0565004ec04a4013b0509004ec1f3c013b0507004ec1414013b004f004ec140c013b012d004ec1384013b076d004ec176c013b05e1004ec179c013b05ed004ec111c013b0625004ec18ec013b0649004ec189c013b064b004ec174c013b0169004ec023c013b0807004ec144c013b05a5004ec168c013b0357004ec1434013b050b004ec0d0c013b0855004ec2064013b00f5004ec03e4013b0001004ec0db4013b04df004ec1374013b04db004ec02c4013b07f5004ec06f4013b0345004ec03bc013b00ed004ec02d4013b06d7004ec0944013b01c7004ec1a8c013b032f004ec099c013b0613004ec00f4013b002b004ec0274039707c700e5c0654008d01bd8302806f6091a01bd83c0806f60c0201bd8245806f60f7601bd8301806f60aae01bd801d806f601e601bd80e4806f60aca01bd8094806f60a1201bd83e7806f60a0e01bd8282806f6009e01bd8281806f6025a01bd8270806f60eda01bd82ed806f60bc201bd82f3806f60bda01bd8223806f60c4a01bd831d806f60c9201bd81a9806f6036601bd8082806f6020201bd8303806f609ca01bd826f806f6066a01bd8273806f6035201bd8340806f609a201bd8269806f6036201bd834a806f60b6201bd81a8806f6081a01bd8032806f6054201bd8083806f6052a01bd8146806f6050e01bd8299806f6052e068c8058c18140163048d0058c1e04016306010058c122c016307bb0058c180c016305570058c00ec016300f30058c0724016301050058c181c016304e50058c139c016304e10058c1bfc016304c90058c1314016300b100dec1f54037b033b00dec0a1c037b03310299406ee09c201bb83b8806ee074e064a8070c181401c3048d0070c1e0401c306010070c122c01c307bb0070c180c01c305570070c00ec01c300f30070c201c01c304e90070c181c01c304fd0070c138c01c304f70070c13ac01c304f50070c144c01c303650070c0d5c01c3050b0070c206401c303430070c072401c301b30070c040401c300010070c013c01c3036d0070c142401c305070070c141401c305030070c1e2401c300e100ddc071c0377018b00ddc0edc037703b900ddc1824037707c100ddc0ed40377026700ddc00840377025100ddc0d14037701a900ddc14e4037704c501074062e0c0a018b82468062e0f02018b83008062e0916018b83dd8062e0c06018b82ab8062e0076018b80798062e0392018b80478035a02d3060500b4c123402d3078100b4c180402d3048b00b4c1eec02d3060300b4c155c02d3003b00b4c03cc02d301c900b4c0ebc02d3016b00b4c023c01ad0115830280456091a011583c0804560c0201158245804560f7601158301804560aae0115801d8045601e6011584038045609d2011583038045609fa011582718045609ee011582758045609ea011582898045606ca011581ab804560a16011581a18045610aa0115840c8045600d6011580e480456036601158080804560002011580278045606da01158284804560a0e01158282804560a060115819c80456022a016981a9805a60b1e0169802d805a603d60169808c805a602d2018b83c48062e01c2018b80e38062e0212018b820d8062e0832018b83048062e0f82018b820b8062e04ce018b80108062e04a2018b81a28062e0352018b829c8062e098a020e80b4c013c02d3011900b4c17cc02d305ef00b4c17a402d305e300b4c177402d3016b00b4c04ac02d3012100b4405ae09c2016b81e9805ae0c42016b83b6805ae0bda016b82ed805ae0bce05e080b4c141402d3004f00b4c141c02d3050300b4c1c6402d3064300b4c0cf402d3033900b4c181402d3048d00b4c1e0402d3060100b4c122c02d307bb00b4c180c02d3055700b4c00ec02d300f300b4c072402d301b300b4c040402d300fb00b4c0db402d3070900b4c181c02d3050900b4c138c02d3033500b4c049c02d3010900b4c071c02d307ff00b4c134c02d300ef00b4c03c402d301b700b4c182402d3066900b4c04dc02d301a900b4c1b8c02d3068100b4c191402d3047700b4c11e402d3044d00b4c087402d3065900b4c1c3402d3067500b4c0ef402d306cb02e3404660a12011983e7804660a0e01198282804660a06011983fc8046607ee011982f480466024201198095804660bde01198314804660c7e05f2808ac13a4022b0607008ac13f4022b04e3008ac180c022b04f7008ac13ac022b04f5008ac0d94022b0605008ac1234022b0781008ac1804022b048b008ac1eec022b0557008ac00ec022b00f3008ac201c022b05a3008ac0d5c022b0343008ac2154022b0819008ac0724022b01b3008ac013c022b027d008ac17d4022b05f1008ac17ac022b036d008ac1424022b07cf008ac141c022b0505008ac140c022b04e1008ac0144022b01c5008ac1824022b01b7008ac06e4022b0629008ac0464022b0655008ac1004022b03cf008ac1fe4022b05dd008ac192c022b05e9008ac17bc022b05f3008ac1e24022b020f008ac18fc022b07c1008ac068c022b03fd008ac06c4022b0695008ac099c022b011500b4c184402d3023500b4c077c0edd) (ReplayFast.packedGroup 3 0x51000ac2094002b01c5000ac1964002b01b5000ac03bc002b00f1000ac06dc002b056b000ac01d4002b0137000ac0cbc002b00150097c06a4025f024d0097c16ec025f025f0097c09fc025f04790097c1c34025f00cf0097c0f54025f03310097c00bc025f0537008340276022a009d80358027601c2009d82f9802760bde009d82f4802760bc6009d82ee802760376009d81a1802760c0a009d8246802760f02009d8300802760916009d83dd802760c06009d82ab802760076009d80798027609ee009d842a802760202009d8094802760162009d809780272016304790058c11ec016303d70058c033c016303310058c00bc01630823008340276022a009d80358027601c2009d82f9802760bde))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4e3000ac13dc002b04eb000ac13d4002b0513000ac0d94002b0357000ac0d0c002b0855000ac2064002b006b000ac0724002b01b3000ac0404002b00f9000ac0004002b004f000ac0db4002b0709000ac1394002b0335000ac139c002b00e1000ac17cc002b05ef000ac17a4002b05e3000ac1774002b01bb000ac023c002b0565000ac0274002b) (ReplayFast.packedGroup 1 0xac0454002b0605000ac1234002b0781000ac1804002b048b000ac1eec002b0603000ac155c002b003b000ac03cc002b0807000ac13a4002b0607000ac13f4002b))))
def a12 : List (Nat × Nat) := [(10,0xe202b415209304801f408202f), (88,0x174038812e057024c0c003e01800bc046011), (138,0xe202b415209d04982400fa041), (140,0x33015c09303e81740ac02e), (181,0x357033012604c), (197,0x357871013809303e810403a011), (221,0x2e8027012601c)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14b81f48052e0dfa014b825d8069a022b00fd008ac02b4022b069f008ac121c0f85009d8301802760c0e009d8144802760a06009d8283802760a0a009d8000802760026009d82f1802760bd2009d82f7802760be6009d83c48027609c2009d80278027604fa009d82fa802760be2009d82f5802760bca009d832980276079a009d8325802760ba6009d82848027607da009d830480276002a009d82be8027600d6009d830280276091a009d83c0802760c02009d8245802760f76009d82ab802760076009d8079802760202009d807e8027609be009d826e8027609b6009d81a480276012e009d842d80276025e009d842c80276019e009d805680276016a009d80018184a002b006b000ac1814002b048d000ac1e04002b0601000ac122c002b07bb000ac180c002b0557000ac00ec002b00f3000ac0414002b0001000ac1c24002b0607000ac1424002b0507000ac1414002b04e9000ac140c002b04e7000ac0054013b03ed004ec004c013b0609004ec178c013b05e9004ec17bc013b05f3004ec1e24013b0449004ec01d4013b03a9004ec13fc013b009d008ac0f84022b011500a5c0fcc0297028900a5c04bc0297018b00a5c052c02d307c700b4c1f5402d3009f00b4c0d1402d300ed00b4c02dc02d3062d00b4c0a0c02d3055f030b4052e0076014b82848052e0002014b81f68052e0c12014b82818052e0a0e014b82828052e0026014b82f18052e0bd2014b82f78052e0be6014b83c48052e0892014b81f08052e022a014b81f98052e02d2014b83018052e0c0e014b81448052e09ee014b83028052e091a014b83c08052e0c02014b82458052e0f76014b82ab8052e01e6014b80e48052e0202014b80278052e09d2014b82728052e037a014b80678052e0682014b804f8052e04ee014b817c8052e07de014b808e8052e041e014b826281bfa023b0001008ec0fbc023b04d5008ec1804023b048b008ec1814023b048d008ec1e04023b07bb008ec180c023b0557008ec00ec023b00f3008ec06cc023b01b1008ec0d44023b07cd008ec1a54023b0013008ec178c023b05e9008ec17bc023b05f3008ec0fb4023b01c9008ec013c023b036d008ec0cd4023b014b008ec12ec023b03eb008ec1b9c023b01a7008ec071c023b05b9008ec0fa4023b01b9008ec199c023b0847008e406f6000201bd808a806f607e601bd80c5806f60c0601bd8303806f6051201bd8281806f60a0e01bd8282806f6002601bd82f1806f60bd201bd82f7806f60be601bd83c4806f6089201bd8284806f607da01bd8304806f609ee01bd8302806f6091a01bd83c0806f60c0201bd8245806f60f7601bd82ab806f6007601bd8079806f6036601bd8082806f60e1201bd8274806f609ce01bd8270806f6068a01bd8076806f6016e01bd8141806f60abe01bd830b806f60a2201bd8316806f60b4601bd825e806f6103601bd83e680fba0317060300c5c13dc0317022f0400405a60c0601698303805a605120169827b805a60c0a01698246805a60f0201698300805a60916016983dd805a60aae01698079805a6020a01698080805a60e1201698274805a609ca01698273805a606ce01698073805a604ee01698117805a60f8e01698067805a60986016981a2805a601da0169805b805a60c5a01698141805a60abe06168097c0f84025f04e50097c139c025f03310097c20c4025f00310097c00bc025f053701f340456000201158009804560bc6011582f4804560bde011582f9804560c0a01158246804560f0201158300804560916011583dd804560c06011582ab80456007601158079804560392011580278045606de011580da80456022a012f80d2804be0342012f81f7804be1066012f81f5804be0d9a012f80bd804be1006020e808ac0dbc022b0001008ac004c022b05e3008ac17a4022b05ef008ac17cc022b0605008ac1234022b0781008ac1804022b048b008ac1eec022b0603008ac155c022b003b008ac03cc022b01d5008ac06cc022b004f008ac1424022b07cf008ac141c022b0505008ac140c022b0233008ac151c022b01150097c05ec025f04a10097c0fac025f06290097c20cc025f063f0097c16e407dd009d830380276002a009d80008027600d6009d8009802760bc6009d82f4802760bde009d82f98027600ea009d81d48027609fe009d8281802760a0e009d8282802760f12009d82848027607da009d8304802760c06009d827b802760c0a009d8246802760f02009d8300802760916009d83dd802760aae009d801d8027601e6009d80ea802760392009d808180276009e009d81b6802760e12009d83e7802760fda009d81b380276013a012f81f9804be036a012f8119804be0a8e012f808a804be0942012f81a9804be0c52012f82c7804be00b6012f800c804be0c7e012f83be804be0ffe012f8092804be093e012f81f4804be105a012f83ad804be044a012f82cb81d52022b0605008ac06d4022b0503008ac141c022b0505008ac0004022b0013008ac178c022b05e9008ac17bc022b05f3008ac1e24022b0509008ac0fb4022b0609008ac1234022b0781008ac1804022b048b008ac1eec022b0603008ac155c022b003b008ac03cc022b01d5008ac0724022b036d008ac1c24022b0725008ac0714022b01c3008ac0fbc022b04c5008ac1224022b0833008ac1fc41059008181aa8020606620081804080386100a0106804ec1fb4013b0503004ec141c013b0505004ec0004013b0013004ec178c013b05e9004ec17bc013b05f3004ec1e24013b0509004ec0fb4013b0609004ec1814013b048d004ec1e04013b0601004ec122c013b07bb004ec180c013b0557004ec00ec013b00f3004ec1fbc013b02f9004ec0d5c013b083d004ec0fbc013b07c101f5401d60672018a800ac180c002b04f7000ac0d0c002b006b000ac1814002b048d000ac1e04002b0601000ac122c002b07bb000ac155c002b003b000ac03cc002b0855000ac0454002b0015003ac1fe400eb03ab003ac17a400eb018b003ac17cc0bdd) (ReplayFast.packedGroup 3 0x351008ac0acc022b03bf008ac0cf4022b03ef008ac01a4022b0083008ac1354022b00e900d8403b60c0200ed8245803b60c0a00ed8246803b60f0200ed83dd803b60c0600ed82ab803b6007600ed8079803b601fa00ed800a803b60afa00ed8035803b610b200ed8281803b60a0e00ed8282803b6000200ed8009803b60bc600ed82f4803b60bde00ed82f9803b60f1200ed8270803b6009e00ed813e803b60bea00ed82f8803b60bd600ed82f2803b60ca600ed81e6803b60c9600ed82e9803b60a1200ed81f6803b60c1200ed80e4803b60c0e00ed826f803b609ba00ed826d803b601de00ed807680456022a014b81968052e0006014b80068052e0c26014b81c98052e0172014b82cc8052e041e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13008ac178c022b05e9008ac17bc022b05f3008ac01d4022b03a9008ac0054022b057d008ac1814022b048d008ac1e04022b0601008ac122c022b07bb008ac180c022b0557008ac00ec022b00f3008ac06cc022b00fb008ac1394022b04e3008ac0cb4022b0011008ac0034022b03e3008ac0e4c022b04f9008ac080c022b05cb008ac0814022b) (ReplayFast.packedGroup 0 0x22b0001008ac01ac022b))))
def a13 : List (Nat × Nat) := [(10,0x3880a904982400fa041), (58,0x1abc38809303e810403a011), (64,0xba01c4049817c03600f), (78,0x1c407f82b012609003e819808202f), (112,0xba01c406f024c11c01e), (118,0x1c4056024c12007d0330104056026), (138,0x1c4056024c12007d0208038016009), (142,0x1c407c02b015209303e81d80ca041), (151,0xff05f02b815809304800b002200f), (197,0x1c407f839c152093)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c90011c0414004700010011c013c0047027d0011c17d4004705f10011c17ac004705e50011c0db4004707090011c1424004707cf0011c141c004705050011c140c004703ed0011c194c004700130011c1824004705e30011c17a4004705ef0011c17cc004707890011c008c005303f30014c06d4005300290016c00b401db03410076c039401db00e70076c025c01db02330076c173401db05470076c195401db03610076c0f9c01db009d0076c03b4022b04a7008ac18a4022b063f008ac1364022b07ff008ac0714022b049f0416403b60c0e00ed8301803b6009e00ed813e803b60bea00ed82f8803b60bd600ed8000803b6002600ed832a803b6050a00ed82f1803b60bd200ed82f7803b60be600ed803a803b6075200ed827f803b60c0a00ed8246803b60f0200ed8300803b6091600ed83dd803b60aae00ed801d803b601e600ed8082803b601f600ed81b6803b60b6200ed81a2803b610be00ed81df803b601120082804ec181c013b0603004ec0a14013b0605004ec1234013b0781004ec0cc4013b0081004ec1d3c013b034502d8400b60052002d8302800b60002002d8011800b607e6002d80da800b600d6002d8009800b60bc6002d82f4800b60bde002d82f9800b600ea002d81d4800b609c2002d8027800b604fa002d82fa800b60be2002d82f5800b60bca002d8329800b6079a002d8325800b60ba6002d800a800b60afa002d8246800b60f02002d8300800b60916002d83dd800b60c06002d82ab800b60076002d8079800b603aa002d80e4800b6020a002d807e800b606da002d8076800b60296002d82d8800b60396002d8040800b6090e002d8240800b60b7a002d83ff800b6098a020e8014c1814005300010014c008c005303f30014c06d4005300150014c15f40053006b0014c1234005307810014c18040053048b0014c1eec005306030014c155c0053003b0014c03cc005301d50014c06cc005300fd0014c1394005304e30014c026c005305290014c06940053069f0014c1f340053032d0014c00440053000d0014c0fbc005303e30014c0e4c005304fb0014c0acc0405002383038008e0002002380358008e0026002382f18008e0bd2002382f78008e0be60023803a8008e07520023827f8008e09c2002380278008e04fa002382fa8008e0be2002382f58008e0bca002383298008e079a002383258008e0ba60023800a8008e0afa002383028008e091a002383c08008e0c02002382458008e0f76002383018008e0aae0023801d8008e01e60023807e8008e09be0023826e8008e09b6002380148008e01360023842c8008e0046002d8013800b60f92002d834f800b6022a06128013c0d64004f06030013c181c004f02890013c051c004f01450013c0fbc004f03eb0013c13ec004f031d03db4008e0c02002382458008e0c0a002382468008e0f02002383dd8008e0c06002382ab8008e0076002380798008e01fa0023800a8008e0afa002380358008e00520023804d8008e10b2002383038008e0512002382708008e009e0023813e8008e0bea002382f88008e0bd6002382f28008e0002002383298008e079a002383258008e0ba6002380818008e09be0023826e8008e09b6002380978008e005a002383098008e00460027801380276020e009d82bd80f9a005b06010016c026c005b048b0016c1e04005b07090016c1f24005b04650016c12fc01d500298000800a600d600298009800a60bc6002982f4800a60bde002982f9800a600ea002981d4800a609c200298027800a604fa002982fa800a60be2002982f5800a60bca00298329800a6079a00298325800a60ba60029800a800a60afa00298302800a6091a002983c0800a60c0200298245800a60f7600298301800a60aae0029801d800a601e600298082800a601fa0029826f800a609ba0029826d800a6013a0029832a800a6037a0029842c800a601da002980a5800a6039600298240800a6041e002980db800a60b6200298236800a60c2600298014800b6005a01d98083807660af603e680e5c15f40397085900e5c1394039704df00e5c1374039704db00e5c161c039700ad00e5c0e4c0397032d00e5c000c039704f900e5c172c0397061300e5c008c077d01bd8301806f60c0e01bd8144806f60a0601bd8283806f60a0a01bd8000806f6002601bd82f1806f60bd201bd82f7806f60be601bd83c4806f60a1201bd81f6806f60c1201bd8302806f6091a01bd83c0806f60c0201bd8245806f60f7601bd82ab806f6007601bd8079806f6039201bd80d9806f6009e01bd81b6806f60e1201bd83e7806f6068201bd8073806f602d201bd81f7806f609aa01bd83e6806f6029a01bd80d8806f6014601bd8107806f60cb201bd80db806f6093a01bd83e1806f6038a01bd831f806f6094a062880b4c13a402d304e500b4c13ec02d302f9013b4052e0c0e014b80008052e00d6014b80098052e0bc6014b82f48052e0bde014b82f98052e00ea014b81d48052e09fe014b82708052e009e014b813e8052e0bea014b82f88052e0bd6014b82f28052e0ca6014b81e68052e0c96014b82e98052e002a014b82be8052e0c0a014b82468052e0f02014b83008052e0916014b83dd8052e0c06014b82ab8052e0076014b80798052e0392014b807e8052e01ea014b81b68052e09be014b826e8052e09b6014b842c8052e029601698309805a6000601698056805a6090e01698240805a6041e016980db805a6038a016981a9805a60b1e0169802d805a6067a0169819780122029700ed00a5c181c0297000100a5c01ac0297001300a5c178c029705e900a5c17bc029705f300a5c01d4029703a900a5c13fc0297001500a5c15f40297060500a5c12340297078100a5c18040297048b00a5c1eec0297060300a5c155c0297003b00a5c03cc029701c900a5c0414029700fd00a5c03d40297004f00a5c0db40297011500a5c02b40297048700a5c12040297020f00a5c06dc029705b100a5c07140297046900a5c0d4c0297004900a5c0cf40b1d) (ReplayFast.packedGroup 3 0x36d0014c0a140053023f0014c21bc005302570014c16740053025d0014c0d74005300290016c041c005b085f0016c18dc005b04230016c1b34041d002982e9800a60afa00298302800a6091a002983c0800a60c0200298245800a60f7600298301800a60aae00298079800a601fa0029807a800a60c0e0029826f800a609ba00298271800a609b600298273800a6011200298032800a6026a00298034800a60ee200298309800a608fe00298004800a6015200298024800a6008a00298197800a6032e00298108800a600b600298109810aa004700150011c15f40047006b0011c18140047048d0011c1e04004706010011c122c004707bb0011c180c004705570011c00ec004700f30011c07540047))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x48d0014c18040053048b0014c180c005305570014c00ec005300f30014c0754005300e70014c0dbc005302330014c0d84005305470014c17340053076d0014c176c005305e10014c179c005305ed0014c111c005300150014c15f40053009b0014c0264005300970014c0d04005306070014c008c005304fd0014c01ac005301c90014c013c0053) (ReplayFast.packedGroup 0 0x5304e10014c11e40053064b0014c1814005307bb0014c1e040053))))
def a14 : List (Nat × Nat) := [(17,0x3880ac04982400fa041), (19,0x1c407f82f0158093034819c058029), (20,0x2e8071015e09304801fc0fa07a020809c03600e), (78,0x174038813a07702bc14c09303d017c08200f), (180,0x1fe0f905f02dc14c093)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ef0039c17cc00e707890039c01d400e700690039c026400e701c50039c012400e7029f0039c0edc00e707cd0039c16e400e706090039c1f0c00e7063f0039c12940c51006784378019e0c0e0067811f8019e0c06006781428019e09fa006781b68019e0f76006782848019e087e006782ff8019e0b3a006782878019e06ba006783c98019e0c5e0067812f8019e04ae006783668019e04ba061a8021c1384008704790021c192c008706070021c180c008700450021c0a140087076d0021c176c008705e10021c179c008705ed0021c111c008706010021c00540087057d0021c026c008703410021c008c0087006b0021c18140087048d0021c1e040087048b0021c1eec008705570021c00ec008700f30021c0724008700f90021c00040087004f0021c141c008705050021c140c008701690021c020c008700430033c122400cf04d50033c136400cf04d70033c01a400cf06250033c056c00cf063b0033c189c00cf00670039c01cc00ef0353003bc048400ef008900b5401ce0c0e0073827e801ce06da007383dd801ce0386007380b1801ce02c2007380b5801ce086a007380f5801ce04ba014e8033c123400cf01bb0033c023c00cf01230033c019c00ed004382708010e08f2004383258010e0c06004383038010e008a004381428010e0682004380b48010e0106004382f98010e0046004383f98010e0eda004382ed8010e0bc2004382f38010e0bda004382238010e0c020043800a8010e0afa0043804d8010e01ce004380358010e0c0a004382468010e0f02004382458010e0f76004382ab8010e0076004380798010e0392004380d98010e009e004381b68010e0e12004382848010e0f9e004382838010e0a0a004382818010e038a004380e38010e06a6004380848010e02d6004380448010e03760043839e8010e0aca004380948010e0c4a0043831d8010e0c4e004383248010e01320043814f8010e0f9a00438021801ce0146007380398196201330449004cc112c01330615004cc18b4013304ab004cc142c0c55004380478010e0c06004383008010e01ce004383028010e091a004383c08010e0916004382ab8010e01e6004380d98010e01ea004383848010e0f9a0043834a8010e0146004380528010e02a2004383078010e0f360043839b8010e008600998150802660dd60099808f80442011303390044c07ac00b5008383008020e002a008382be8020e0136008383018020e01ce008380118020e00d6008383028020e091a008383c08020e0916008383dd8020e0aae0083801d8020e01e6008380e48020e0366008380278020e06da008383038020e0a12008383e78020e0a0e008382828020e0a06008383c48020e00ea008383b88020e00d2008380e28020e038e008381a98020e02120083802d8020e03d60083820d8020e0832008383e68020e0b72008383048020e0f860083831f8020e094a06288034c112400d304d50034c135c00d3029f0034c112c00d3062d0034c142c0c55004981b6801260f760049830380126038a004980e38012606a6004980848012600b6004980f58188a008b00290022c1804008b00150022c15f4008b00970022c11e4008b03410022c008c008b006b0022c1814008b048d0022c1e04008b048b0022c1eec008b06030022c155c008b003b0022c03cc008b01c90022c013c008b027d0022c17d4008b05f10022c17ac008b036d0022c181c008b04e10022c1954008b07f90022c1014008b05dd0022c17a4008b02890022c192c008b05ef0022c05a4008b05f30022c1004008b00750022c1354008b07710022c0714008b03530022c0464008b01eb002d400a60c020029800a800a60afa0029804d800a6012e00298301800a601ce002981a0800a6004600298302800a6091a002983c0800a60916002983dd800a60aae0029801d800a601e6002980ea800a6039200298082800a6009e002981b7800a60466002982a3800a606c200298022800a60bba002980148012601020049804e801260b6200498266800b2008b036f0022c09f4008b05f50022c17c4008b05eb0022c0db4008b06070022c180c008b05e30022c1954008b05e90022c0a14008b023f0022c21bc008b02570022c17bc008b059d0022c0974008b05f30022c143c008b035d0022400a60c0a002983dd800a60f0200298246800a60c0200298245800a60c06002982ab800a6007600298079800a603aa00298073800a606de00298119800a606c2002982e6800a609c20029823c800a60eda002982ed800a60bc2002982f3800a60bda00298223800a6002a002982be800a601360029804b800a601ca002981a0800a60c0e00298011800a609fa00298035800a6039200298082800a601f600298027800a606da00298014801260b62004981a280126099a0049801680126050a004984378012604ae004982ce8012604ba0049828780126008a0049831b8012610be0049808380126011200828022c1eec008b06050022c141c008b05050022c140c008b07890022c083c008b07f50022c1c1c0079002d8302800b60f76002d83c0800b6091a002d8300800b60916002d8301800b60aae002d801d800b601e6002d80ea800b601ce002d81b7800b60466002d81b0800b60a8e002d82e6800b60136002d804b800b60392002d8027800b606da002d8384800b6066a002d81ff800b60ff2002d82f4800b60bde002d82f9800b6041e002d826b800b60e0e002d8240800b6038a002d80c2800b60cb2002d8250800b6093e066e8014c18140053048d0014c1e04005306010014c122c005307bb0014c180c005305570014c00ec005300f30014c07540053036f0014c039c005305470014c08cc005300150014c15f40053009b0014c025c005301c90014c013c0053036d0014c1c24005305090014c1f3c005305070014c1414005305030014c129c005306290014c00a4005b03ff0016c1fe4005b06090016c17a4005b05ef0016c17cc005b07890016c18fc005b04d90016c1ffc005b01c50016c127c1059) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4381b58010e036a004380db8010e10de004383fc8010e080a004382f48010e0512004380b48010e0bde004382008010e0be6004383e68010e029a020e8014c140c005305070014c1414005304e10014c11e40053076d0014c176c005305e10014c179c005305ed0014c111c005306f30014c17e4005306010014c00540053057d0014c026c005300970014c180c005300e70014c0d04005300230014c01ac005306050014c1234005307810014c122c005307bb0014c155c0053003b0014c03cc005301c90014c06cc0053004f0014c09f40053036d0014c181c005305090014c1f3c005300290021c0114008702850021c019c008707f30021c05a4008700430039c177400e705e30039c17a400e7) (ReplayFast.packedGroup 2 0x21c15f4008707f90021c1004008705e90021c17bc008705f30021c083c0087014d037e400a600460029800a800a60afa00298302800a6091a002983c0800a60c0200298245800a60f7600298301800a60aae0029801d800a601e6002980d9800a6009e00298303800a6068200298073800a6012e0029804d800a60052))))
def a15 : List (Nat × Nat) := [(20,0x38809304801f4082027), (22,0x3880ae04981fc0fa07a0350104052027), (33,0x9403e015c0a804981a80cc05601c00c005c026), (36,0x3581a1c38817c056827412607d03d01d007801c), (51,0xe2a1c40be03f815e0ad053024c0fc07d03d019807802e), (52,0xe060f804981f40ea066), (68,0x1b80cd05d82b413a093), (76,0x3a01c0c1d4066)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5380278014e04fa005382fa8014e0be2005382f58014e06da005383848014e0a12005382838014e0a0a005382818014e06b60053804d8014e0912005382438014e099e005381b28014e09aa0053826c8014e0b0e005380568014e0d26005383048014e065a005380018014e00ea005380e18014e00a600a58052803b601da011582ee804560bc6011582f4804560bde011582f9804560f12011581078045600d20115841680456099201158438804560a7206548076c180c01db01110076c1eec01db04e50076c138c01db04e10076c06ec01db064b0076c1dbc01db04f90076c166401db02030076c081401db05cb0076c03b4022b0351008ac0cf4022b076b008ac04cc027d011182728044609c6011181ed8044607a2011181c88044609f6011181598080a014b035b0052c1424014b07cf0052c141c014b05050052c0cd4014b05030052c18a4014b066b0052c18fc014b01590052c17cc014b01930052c0584014b05ef0052c056c014b06810052c17a4014b08710052c1b3c0ff1005380148014e00d6005383028014e091a005383c08014e0c02005382458014e0f76005383018014e0aae0053801d8014e01e6005380818014e01f2005380278014e0e12005382728014e066a0053819c8014e011e005382b48014e0b92005383328014e0ce2005380298029601d600a581b3806aa00eb0605003ac123400eb0781003ac180400eb048b003ac1eec00eb0603003ac155c00eb003b003ac03cc00eb00fd003ac005400eb057d003ac00a400eb009b003ac121c00eb00ad003ac0cb400eb0693003ac01ac00eb0587003ac135400eb0365003ac0d6c00eb0023003ac072400eb004f003ac138400eb00a5003ac01d4022301290088c17cc022305ef0088c17a4022305e30088c1774022300ed0088c16640223076f0088c0e440c9500ed8217803b601ca00ed827d803b605f203068052c06fc014b03530052c1354014b03650052c181c014b06030052c029401db04fb0076c0be401db030b0076c0c1c01db031f0076c039401db01a70076c049c015100e58204803960566039a8052c0d4c014b04d50052c181c014b06030052c141c014b05050052c140c014b00690052c0e84014b07890052c1664014b00a90052c049c085d009b81ad8026e0086009b80118026e0fe6009b800a8026e0afa009b83028026e091a009b83c08026e0c02009b82458026e0f76009b83018026e0aae009b801d8026e01e6009b80e48026e020a009b80808026e009e009b81b68026e0c0e009b82848026e0f9e009b82838026e0a0a009b82818026e09c2009b80e28026e038e009b81a98026e0212009b81af8026e013600a5825b802960d7200a5826280296099200a583b6802960b6200a583ba802960bb600a58252802960bc200a58314802960bce00a582f680296088e00a5805180296014a00e58054803960f0e00e583c4803960c7e00e5804c80396024a00e5801e803960c9200e5812e8039605ce00e5819080bd2015305f30054c05ac015305ef0054c0224015305e90054c06ec015305e302ee402960c0e00a5811f802960f7600a5830280296091a00a583c0802960c0200a58245802960c0600a582ab80296007600a5807980296039200a581b680296038a00a5825280296038e00a581af8029609fa00a5800080296009e00a58384802960a0e00a58282802960a0600a5839e8029600e200a58312802960cb200a5831d80296067e00a583138029604a200a5804c8029604ba003c8051c0d4c014700230051c01ac0147004f0051c181c014701190051c1fe4014700890051c17a4014703ab0051c17bc0147007502f94026e0f76009b80218026e0c0a009b82468026e0f02009b83008026e0916009b83018026e0aae009b801d8026e01e6009b80e48026e06da009b80e38026e038a009b80848026e06a6009b81ad8026e01fa009b800a8026e0afa009b80148026e0106009b80118026e0fe6009b83038026e0512009b827e8026e00d6009b80d98026e0202009b807a8026e0002009b80278026e0a0e009b82828026e066a009b82818026e09c2009b81078026e0be6009b80b58026e0bde009b80448026e0bd2009b82f18026e0bba009b80dd8026e011e009b839e8026e0aca009b80948026e0e32009b83218026e0efe009b804d8028e0ff200a380588028e0eda00a383408028e0bb600a382688028e085a00a382f08028e0bce00a380518029606d200a5827d8029605f200a580b480296063e00a58182802960ade00a5815780296084a00a5830780296006206b28051c083c0147016b0051c056c014701510051c06c4014706ad0051c00f4014703510051c05cc014702a50051c0c84014706eb0051c0b34014702c90051c0cdc0147021701154026e0a0a009b82838026e0a06009b838c8026e0c86009b83bf8026e041e009b80b58026e06be009b81ad8026e066a009b84388026e02b6009b80a88026e02aa009b83568026e007a009b83368026e04ba009b81738026e085a009b82068026e054202f28041c0db4010704d70041c1bf4010704bb00e34010e0046004383f98010e0c06004383038010e0512004381b78010e00520043827e8010e002a004382be8010e00d6004383028010e091a004383c08010e0c02004382458010e0f76004382ab8010e0076004380798010e02020043807e8010e009e004382848010e09c2004382698010e06d6004380778010e036e004384378010e00ee004383fc8010e0086008382f48020e09f60083842b8020e0bde008382888020e0be6008382c58020e041e0083818e8020e0e0603fc803bc0dbc00ef057d003bc216400ef0335003bc033c00ef0031003bc009400ef002f003bc00ac00ef0775003bc0cc400ef0073003bc12b400ef0703003bc19740a790073826f801ce09ba0073826d801ce0c26007382e9801ce0bae007382ed801ce0bc2007382f3801ce0bda00738223801ce09ca0073819a801ce09ce00738107801ce0cfe0073831b801ce0a6e03bc8022c05340df9) (ReplayFast.packedGroup 4 0x758270801d6005200758302801d6091a007583c0801d60c0200758245801d60f7600758301801d60aae0075801d801d601e60075807e801d6002a007582be801d600a600758055801d608ee007583b6801d60bb6007582f0801d60bce007582f6801d6088e00758021801d60392007581b6801d6090e007580e3801d6038a00758084801d606a600758035801d60d3e00758006801d6002200758001801d60046007583f9801d60c0e0075827e801d6009e00758284801d60f9e00758283801d60a0a00758281801d60c4a0075831d801d6008200758314801d60c4e0075831f801d60132007582f9801d601520075814f801d60c1e00758094801d609f60075842b801d60c920075818f801d6055e07a88020c1eec008306050020c1234008307810020c18040083048b0020c180c008305570020c00ec008300f30020c07240083036d0020c071c008301c50020c0424008303530020c03f4008300150020c15f4008300290020c020c0083006b0020c2164008300230020c04140083004f0020c181c008304df0020c1374008304db0020c1594008304a50020c010400eb00a9003ac16c400eb0613003ac02e4041d005383dd8014e0c02005382458014e0c0a005382468014e0076005383c08014e0c06005382ab8014e01e60053807e8014e03920053800a8014e0afa005380148014e0086005380418014e0046005383f98014e0c0e005381448014e06de0053827e8014e00d6005380a08014e0202))
def a16 : List (Nat × Nat) := [(32,0x1c404982400fa07a03a01980b60540208088030006), (33,0xe203fc12609003e81ec0cc041), (34,0x9402a00f206501c00c0052026), (41,0xe203fc12609003e81a40cc041), (57,0x1fe0be04982380e406a03301900ac04e00f002800c004), (58,0x1c407f824c12007d03c01980a8041), (59,0x4b82500ff05f02b815009303901a80cc05601f00e006e03001780a804c011), (65,0xbe04a015008003e81e80ca03c01c00c0052026), (81,0xe202b812609003e817408202e), (84,0x1ab81b80bb056824c09801c), (114,0x3e41c00d90498180090018), (136,0x2dc12608803c0120046018)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35d0023c083c008f05f30023c17bc008f05e90023c178c008f05dd0023c011c01370051004dc1c94013701c5004dc070c0137015b004dc121c013704fb004dc161c013700ab004dc02b401370693004dc0d6c0137032d004dc04440137064b004dc19e40137076f004dc056401370599004dc080c01370205004dc066401370351004dc03940137033d009e4011e001a004781b68011e0046004784378011e0b3a004781ae8011e0a42004781a48011e0f76004783008011e0916004783028011e091a0047801d8011e0f02004783018011e0aae004780798011e01fa004780e48011e002a004782be8011e0052004780418011e00a6004780358011e03aa004780d98011e01ee004780278011e008e009b82c38026e0156009b80568026e0d26009b81968026e00ea009b80ad8026e09aa009b82e08026e0342009b80a88026e0b72009b81198026e0b9a009b83758026e031a0184803ac083c00eb05f3003ac17bc00eb05e9003ac178c00eb05dd003ac180c00eb0509003ac139400eb04e3003ac138400eb0369003ac13ec00eb0111003ac192c00eb0011003ac1dbc00eb06e3003ac080c00eb0609003ac0acc0819004781a98011e009e004780298011e001a004781b68011e0046004784378011e0b3a004781ae8011e041e004782f98011e0bde004782f48011e0bc6004782ee8011e0a1e0047828f8011e0c0e0047811f8011e00520047827e8011e002a004780358011e0c0a004782468011e0f02004783008011e0916004783dd8011e0c06004782ab8011e0076004780798011e03aa004780e48011e01fa0047807b8011e01ea0047807c8011e0002004782848011e067e004782428011e08ee004782438011e049a004781288011e0022004783ff8011e065e0047812e8011e0fea004783718011e02120047801e8011e0c12004780548011e09a2004783628011e011e004782a08011e0a8e004780ca8011e010200468029c003400a700290029c181c00a700230029c13f400a700150029c15f400a7006b0029c181400a7048d0029c1e0400a706010029c122c00a707bb0029c180c00a705570029c00ec00a700f30029c075400a701b30029c03f400a700f70029c000400a7004f0029c142400a704e10029c0d6400a704b30029c12bc00a704b10029c010c00a70053003ac004400eb07f5003ac182c00eb029f003ac17fc00eb0041003ac06d400eb0529003ac069400eb07f1003ac144400eb00ab003ac08cc00eb02db003ac090400eb033f003ac060400eb0251003ac09740145005381ac8014e001a005380148014e0c0e005380118014e09fa0053800a8014e00d6005383028014e091a005383c08014e0c02005382458014e0f76005383018014e0aae0053801d8014e01e6005382848014e09c200538029801d609f600758020801d60a2200758120801d600ea009b81b58026e036a009b84378026e0ff60404803ac15f400eb00f3003ac075400eb01c9003ac03f400eb036d003ac139400eb04e3003ac071400eb0487003ac161c00eb00ab003ac02b400eb0693003ac14a400eb032d003ac104c00eb03a3003ac0acc0405005383008014e0f76005382458014e0c0a005382468014e0f02005383018014e0aae0053801d8014e01e6005380d98014e002a005382be8014e0086005382578014e0966005382548014e001a0053807e8014e00d6005380148014e10b2005380118014e03aa005380e48014e06da005382218014e0096005382948014e038a00538243802aa001b06010006c122c001b06050006c1234001b07810006c1eec001b06030006c155c001b003b0006c03cc001b00fd0006c0054001b057d0006c01ac001b00290006c2164001b06070006c008c001b04fd0006c0724001b01b30006c03dc001b004f0006c0db4001b05090006c141c001b05050006c13a4001b04e30006c140c001b04e10006c1fcc001b000d0029c0d6400a704a90029c12cc00a704af0029c144400a704ef0029c010400a700430029c0a7c00a705af0029c1e2400a705f30029c17bc00a705e90029c178c00a705dd0029c004400a7064b0029c012c00a701c50029c121c00a703650029c161c00a704f50029c13e40edd004b83038012e0c0a004b81b58012e01de004b84378012e02ca04008008c140c002305070008c1414002307890008c13840023076d0008c176c002305e10008c179c002305ed0008c111c002306070008c0d4c002300110025c18ec009706250025c04b40097012b0054400460a0600118283800460a0a001183c4800460c4e0011809180042008701a30021c051c0f990041827d8215a002303530008c181c002304fd0008c15f4002306010008c1424002307cf0008c141c002304e10008c17cc002300a90008c17bc002301270008c0484002305e90008c1924002305e30008c1774002301bb0008c192c0023058f0008c08740023033d0008c08940023076b0008c1dbc0023004b0364400360052000d801180036002a000d82be8003600d6000d830280036091a000d83c0800360c02000d8245800360f76000d8301800360aae000d801d8003601e6000d80e4800360366000d807e8003606da000d8303800360a12000d83e7800360a0e000d819a800360086000d8029800360d3e000d8055800360006000d800880036001a0041823b80106090e004180e280106038e004181a98010602120041803a8010606d20041837a80106035e0041824d801060082009b835e8026e0c52009b80948026e0aba00a8803ac1eec00eb0043003ac181400eb048d003ac1e0400eb0601003ac122c00eb0603003ac155c00eb003b003ac03cc00eb01c9003ac0db400eb0029003ac03f400eb0015003ac15f400eb0053003ac02ac00eb0487003ac071c00eb01c5003ac042400eb0353003ac008c00eb07f3003ac181c00eb0289003ac13f400eb0509003ac141c00eb0505003ac140c00eb0075004dc124c0137073d004dc1824013700a9004dc1e2401370099004dc216c0137029f004dc21c40145) (ReplayFast.packedGroup 3 0x32d0001c044400070003004dc1314013704c9004dc058401370711004dc16c401370159004dc129c0cd50003800a8000e0afa000380358000e0c0a000382468000e0f02000383008000e0916000383dd8000e0c06000382ab8000e0076000380798000e01fa000380148000e015a000380018026e00a6009b842c8026e0202009b819a8026e03ae009b833f8026e004a009b805a81eba008f07bb0023c1804008f048b0023c1814008f048d0023c00ec008f07810023c180c008f05570023c03cc008f00fd0023c0724008f00150023c15f4008f00290023c020c008f00530023c0034008f00230023c01ac008f01410023c013c008f036d0023c1394008f04e30023c1384008f086f0023c1674008f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6050001c12340007003b0001c1e04000706030001c155c000700f30001c03f4000701c90001c00540007057d0001c00a4000700830001c014c0007000d0001c01ac000701d50001c04140007004f0001c0db4000703350001c0144000707250001c0714000701c30001c121c000704d90001c161c000700ab0001c02b4000706930001c0d6c0007) (ReplayFast.packedGroup 0 0x700470001c1eec000706010001c122c0007))))
def a17 : List (Nat × Nat) := [(1,0xe2024c12007f03e81e80b8041), (6,0x3880ff04982400fa041), (8,0x1c0838812808c02b415009303e81740ac0380180098044011), (32,0x1f20e505e02dc15a093), (33,0xbc02000fa07903380e006e029), (35,0xe202bc12609003f81f40f4041), (37,0xe203e015a09303d81e00d406402080c0044004), (41,0x38809304801f40ce041), (58,0xe204a02300f905682a012608803e81a80cc06402e81580900380180098030011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33f0019c0594006700290019c0fcc006704390019c13f4006702690019c0104006707df0288400a60c0e00298301800a6051201688012c000c004b00010012c0054004b03ef0012c20cc07d5000d8303800360c0a000d80788003601de000d81b5800360006000d8246800360f02000d8300800360916000d83dd800360c06000d82ab800360076000d8079800360202000d807d800360002000d802780036001a0025800a800960026002581f9800960bc600258144800960bd2002582f7800960be60025810780096004a00298419800a6023a002981b3800a601d200298073800a607e6002981a4800a60a7200298386800a606c2002981f3800a60626002981aa800a605760029815f800a607d2002981df800a6011605448012c013c004b00010012c000c004b000d0012c0054004b00130012c178c004b05e90012c17bc004b05f30012c083c004b03570012c1414004b05090012c1f3c004b05070012c1814004b01b90012c18a4004b05030012c18fc004b07890012c181c004b06030012c13dc004b00190012c134c004b06090012c03bc004b048d0012c1e04004b06010012c122c004b07bb0012c155c004b003b0012c03cc004b01c90012c06cc004b03eb0012c204c004b01670012c0fbc004b06e70012c1b04004b049b00d74005604ca00a08006c1814001b01b90006c181c001b00ef0006c134c001b03490006c1234001b07810006c1804001b048b0006c1eec001b06030006c155c001b003b0006c03cc001b01010006c013c001b07090006c1394001b03350006c139c001b04e10006c15f4001b00970006c1dd4001b07af0006c1c34001b03310006c0034002b025f000ac083c002b0289000ac17cc002b05ef000ac17a4002b05e3000ac1774002b00150012c11dc004b076d0012c176c004b05e10012c179c004b05ed0012c111c004b06370012c008c004b00350012c14dc020d0023823f8008e08ee002382f98008e0bde002382f48008e0bc6002382ee8008e06620023819a8008e0d5e002381478008e006600e0800ac00ec002b0605000ac181c002b00ef000ac1e04002b0601000ac1234002b048b000ac1eec002b0603000ac155c002b00f3000ac0404002b057d000ac1dd4002b0361000ac0d24002b0097000ac1c34002b0335000ac1c24002b004f000ac000c002b0333000ac134c002b01b9000ac0034002b00150011c061c0047036b0011c097c004702890011c139c004704e90011c00040047020f0011c17cc004705ef0011c17a4004705e30011c004c004704fd0011c0a0c004705050011c141c004705090011c1824004706e30011c189c0047063b0011c1ebc004703310011c03f4004704e30011c140c004700ab0011c02b4004706930011c064c004701510011c0cb40047015b0011c13ec004707010011c008c004b03650012c1364004b04f50012c1a04004b07170012c0914004b02490012c0f44004b029b00fe4008e08ba002381968008e0c0e002380008008e0be6002382f78008e0bd2002382f18008e00260023827e8008e0bba002380018008e0c0a002382468008e0f02002383008008e0916002383dd8008e0c06002382ab8008e0076002380798008e0392002383848008e0cb2002383738008e08aa002381a98008e051e002382bb8008e022200238237806ea002b00fd000ac0624002b067b000ac19bc002b0477000ac113c002b044d000ac1364002b00ad000ac1a4c002b0659000ac11cc0d55000d81b0800360392000d807e8003609ae000d8381800360902000d837e800360cb2000d80c3800360976000d833780036093e06e68001c18140007048d0001c1e04000706010001c122c000707bb0001c180c000705570001c00ec000700f30001c0404000700fd0001c181c000703350001c01ac000700150001c15f4000700230001c00a4000708590001c0034000700530001c000c004b036b0012c06d4004b00ef0012c06dc004b086f0012c0f7c004b025f0012c1014004b07030012c14e4004b070d0012c033c004b056b0012c0d84004b01870012c00940cb9000380298000e001a000380148000e00460003800a8000e0afa000380358000e0c0a000382468000e0f02000383008000e0916000383dd8000e0c06000382ab8000e0076000380798000e0392000380808000e01fa0003807b8000e009e000381b68000e0a12000380418000e00060047821f8011e0bfe004781ef8011e04be004783058011e06ba004782ce8011e0132004784378011e0022004782028011e03860047805b8011e098a05388001c1eec000706010001c122c000706050001c12340007003b0001c1e04000706030001c155c000700f30001c03f4000701c90001c00540007057d0001c00a4000700830001c014c0007000d0001c01ac000708590001c008c000701d50001c0414000700fb0001c03dc000700f90001c00040007004f0001c0db4000706070001c1424000704df0001c1374000704db0001c1384000700470001c000c00eb0353003ac028c00eb009b003ac083c00eb05f3003ac17bc00eb05e9003ac178c00eb05dd003ac01d400f30485003cc11dc00f30487003cc004400f3064b003cc1ffc00f306e3003cc174c00f30109003cc182400f300a9003cc126400f304d1003cc1fdc00f30339003cc023c00f30129003cc173400f30547003cc0d8c00f30355003cc1ab400f30175003cc04e400f30065003cc01fc00f305b1003cc01e4014b046b0309401d60c0200758301801d60c0a007583dd801d60f020075801d801d6091a00758245801d60aae00758079801d6001a00758023801d6000600758051801d601360075807e801d603920075800a801d60afa00758014801d6010600758029801d6004600758035801d603660075807b801d6000200758027801d606da00758303801d60b0e00758056801d60d2600758196801d600ea00a580ad8029609aa00a58387802960b8200a580d0802960ffe00a582dc80296021200a583758029602e606ac804dc05f41005) (ReplayFast.packedGroup 3 0x4780c38011e07b200478219819ea006703690019c0db4006703630019c09a40067031d0019c0c2c006702f50019c0d940067035f00e34009609fa002582be800960a12002582708009604be002581ac80096097a002580bc800960a2200258055800960872002581208009605b60025819f8009604d202508006c0d24001b00030006c1814001b048d0006c1e04001b06010006c122c001b07bb0006c180c001b05570006c00ec001b00f30006c06cc001b01010006c03f4001b00010006c181c001b05090006c1384001b00ef0006c0034004b03590012c12a4004b04b30012c027c004b01a90012c14e4004b04bd0012c05e4004b00250019c15f4006705530019c1a7c006700ab0019c115c0067))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x20f0029c17cc00a705ef0029c17a400a705e30029c177400a7046d0029c0cc400a700030029c0ccc00a706050029c123400a707810029c180400a7048b0029c1eec00a706030029c155c00a7003b0029c03cc00a701030029c1c2400a7026b0029c03ac00a704650029c01f400a700390029c041c00a700e10029c19dc00a702bf02124011e06c2) (ReplayFast.packedGroup 0 0x29c013c00a7))))
def a18 : List (Nat × Nat) := [(1,0x1c404982400fa041), (6,0xe2024c0fc07d03d81a808202f), (10,0x71015a0a904982440fa041), (17,0x6ae0e203fc126072035019809c02f014809401e006), (18,0x12807f03901760ad054024c12207e03781a80c803801800bc058026), (20,0x1c407f83e414c093), (25,0x2f80ff07c83d81e20ee07402e015a09104001f40f403c), (35,0xf004981f80e006f03501980c804e), (41,0x1c407f83d812607e03e81e00de06a033019009c041013008803600f), (77,0x5041fc0b704001fc0d603e01d80dc06002f)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b30005c03f4001700010005c013c001705070005c1414001705030005c15f4001700970005c020c0017000b0012c004c004b03f30012c178c004b05e90012c17bc004b05f30012c1e24004b020f0012c16bc004b03590012c010c004b05530012c00a4053d000b83dd8002e0c02000b82458002e0c0a000b82468002e0076000b83c08002e0c06000b82ab8002e01e6000b807e8002e0392000b82be8002e001a000b804b8002e0106000b81a48002e0206000b80278002e0e12000b826f8002e09ba000b826d8002e09c2000b80298002e08f6000b805a8002e00d6000b81b48002e004a000b812f8002e041e000b817c8002e0be6000b82f78002e0bd2000b82f18002e0bba000b83258002e0ba6000b8005800ce0d3e00338055800ce00e20033822b800ce0f8e00338309800ce04d60033822f803aa001704e10005c014c0017047b0005c013c001707bb0005c18040017048b0005c18140017048d0005c00ec001707810005c180c001705570005c03cc001700fd0005c07240017057d0005c0034001700970005c020c001700250005c083c001705f30005c17bc001705e90005c178c001705dd0005c192c001705d30005c140c001705070005c14140017076d0005c176c001705e10005c179c001705ed0005c111c001706f30005c1dfc001700030005c01ac0017025f0005c0be4001704fb0005c0d24001700290005c154c001705190005c1474001700330005c00f4001703690005c02d4001701030005c0db4001707090005c137c001704dd0005c136c001701530005c183c001702430005c1dbc001700630005c1f1c0017026b0005c064c001700eb0005c071c0017004d0005c121c001706130005c002c0159006382be8018e0c0a006382468018e0f02006383008018e0916006383dd8018e0c06006382ab8018e0076006380798018e03920063807e8018e01ee006381b68018e0c0e0063826f8018e09ba0063826d8018e00ea006380568018e090a006382438018e08fe006380e28018e038e006383098018e06a6006380848018e08ca006380548018e011a0062803ac137c00eb04dd003ac136c00eb045d003ac002c0c2500258301800960c0e0025827e8009600d600258020800960c0a0025802980096016a0025823d800960f760025830080096091600258246800960076002583c0800960aae002580798009601fa002580e4800960afa0025800680096012e002580418009606920025800180096020600258000800960e1200258284800960a0e002582828009609be0025826e8009609b6002582818009609c2002581ac800960962002582a9800960052002582ff80096004a00758305801d60f8e007582d7801d60f12007582f9801d60bde007582f4801d60bc6007582ee801d60c96007582e9801d600e2007580a4801d6097e00758209801d601d600758121801d608ca007583b7801d60c2600758005801d608fe00ac8038c15f400e304df0038c137400e304db0038c1f5c00e3069f0038c02ac00e304570309401ae0c0a006b8029801ae016a006b823d801ae068a006b8303801ae09fa006b83dd801ae0c02006b8245801ae091a006b801d801ae0f02006b8301801ae0aae006b8079801ae01fa006b80e4801ae0afa006b8006801ae012e006b8041801ae0692006b8001801ae0366006b80cf801ae0002006b8284801ae0a0e006b8282801ae066a006b8281801ae09c2006b8035801c606b200718258801c6008600718221801c6053e007183f9801c60b5e00718288801c60f1200718277801c60b060071821a801c602f2007183bd801c6028a00718374801c60f8e007183eb801c602d6007180f481ad200d705030035c141c00d705050035c138400d7076d0035c176c00d705e10035c179c00d705ed0035c111c00d706f30035c181c00d704fd0035c000c00d706050035c123400d707810035c180400d7048b0035c1eec00d706030035c155c00d7003b0035c03cc00d701c90035c06cc00d700010035c013c00d7036d0035c0cd400d7020f0035c056c00d7077f0035c135400d701c50035c071c00d703530035c042400d700a90035c05ac00d7073d0035c159400d706b70035c1a0400d7003d0035c05440de9005383dd8014e0c02005382458014e0c0a005382468014e0076005383c08014e0c06005382ab8014e01e60053807e8014e0392005382be8014e001a0053804b8014e0106005380828014e0202005383038014e0b62005383d78014e066200538029801ae00e2006b812f801ae0512006a8038c00ec00e3057d0038c1e0400e306010038c181400e3048d0038c122c00e307bb0038c180c00e305570038c03cc00e301010038c1dd400e300970038c06cc00e300fd0038c12cc00e301a90038c12f400e301650038c11fc0155006b8001801ae0c0a006b8246801ae0f02006b8300801ae0916006b83dd801ae0c06006b82ab801ae0076006b8079801ae0392006b8027801ae06da006b8384801ae0c0e006b819a801ae041e006b80ad801ae0be6006b826a801ae0bde006b80e2801ae038e006b82f4801ae06a6006b8252801ae0212006b82f1801ae0152006b82ee801ae0e7a006b8094801ae00e2006b8032801ae0cb2006b8083801ae08ee006b82a6801ae0442006b821681a0200a706050029c123400a707810029c180400a7048b0029c1eec00a706030029c155c00a7003b0029c03cc00a701050029c003400a705b10029c15f400a701010029c1ebc00a7046d0029c0cc400a707750029c0d8400a700970029c0d2400a7070d0029c181c00a704fd0029c03f400a701c90029c020c00a700030029c03dc00a700010029c013c00a7036d0029c0da400a704fb0029c010400a700250029c0a2400a702f90029c00a400a705530029c0d6400a705190029c00cc00a700470029c014c00d704770035c113c00d7044d0035c12e400d700ab0035c02b400d706930035c01cc00d701930035c0cb400d703d10035c01ec00d7007d0035c071c00d701110035c090c0d7d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x15827c800560b5a001582b98005606a2001581588005607de001581f18005609aa001580aa806ba001b00030006c1814001b048d0006c1e04001b06010006c122c001b07bb0006c180c001b05570006c00ec001b00f30006c0754001b01c90006c0004001b00150006c0034004b00c50012c02fc004b033d0061400360002000d800180036002a000d8009800360bc6000d82f4800360bde000d82f9800360c0a000d8246800360f02000d8300800360916000d83dd800360c06000d82ab800360076000d8079800360392000d81d480036102200d68005c0034001703490005c18140017048d0005c1e04001706010005c122c001707bb0005c180c001705570005c00ec001700f30005c07240017) (ReplayFast.packedGroup 2 0x560002001583c08005600060015830280056091a00158300800560916001583dd800560c06001582ab800560076001580798005603aa0015805f80056077e001583038005609fe00158006800560afa001580d98005606da0015819e80056010e00158429800560726))))
def a19 : List (Nat × Nat) := [(5,0xe202a012607e03e81a808202f), (6,0x1c4054824c0fa041), (10,0x71015809d04981f4082021), (56,0xafc128054024c0d0038018009801e00a), (58,0x15f812602900c803c014009)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3550026c07b4009b07330026c151c009b05bd0026c1fe4009b01a10026c060c009b04270026c0e64009b04fb03d1400560f760015830280056091a001583c0800560c0200158245800560c06001582ab80056007600158079800560392001581b6800560016001580da800560bc6001582ee8005603760015839e80056001a001582be800560006001581998005603aa001580d980056020a001580808005601fa0015807c80056009e0015819a800560e720015800a80136005a004d83fc801360106004d801980136009a005382678014e09a2005380288014e0fee005383628014e0ffe005382e68014e0252005380848014e06c6005381348014e06c2005381af8014e084a005382168014e031e0053814e8014e0d3a043a8026c1814009b048d0026c1e04009b06010026c198c009b06810026c113c009b04510026c11ec009b07af0026c16c4009b070d0026c0cc4009b0065001c400ce06de003380c0800ce034a0232800ac06ec002b0607000ac13f4002b0605000ac06d4002b036f000ac000c002b048d000ac1e04002b0601000ac122c002b07bb000ac180c002b0557000ac00ec002b00f3000ac0724002b0105000ac03e4002b0001000ac0db4002b0285000ac08fc002b086f000ac096c002b059d000ac042c002b0793000ac1e34002b0065000ac1d44002b024f000ac16c4002b068f000ac07bc002b01e9000ac209c0829000b80068002e0006000b83028002e091a000b83c08002e0c02000b82458002e0f76000b83018002e0aae000b801d8002e01e6000b80e48002e020a000b807c8002e0002000b81b68002e0c0e000b82848002e09c2000b800580056002a0033827e800ce0066004d82f9801360bde004d82f4801360bc6004d83fc801360bba004d811f8013610de004d812d80136004a004d80dd801360216004d81b58013600ca004d8042801360b62004d84138013602d6004d80f4801360dae004d835d801360e2a004d8288801360b3a004d827880136046208008019c00540067000d0019c002c006706050019c1234006707810019c18040067048b0019c1eec006706030019c155c0067003b0019c03cc006701c90019c00cc009b00530026c035c009b033d00264014e002a005380068014e0016005380198014e0096005384378014e06d6005380018014e04b6005383038014e047e005383018014e050a005382818014e0a0e005382828014e0f12005382248014e09fa005382be8014e0c0a005382468014e0f02005383008014e0916005383dd8014e0aae0053801d8014e01e6005380d98014e06da005382848014e0776005381db8014e0262005383f98014e0c120053819d8014e0c2a0053830b8014e10e20053814f8014e0086005383e28014e0c5a0053801e8014e0462005381758014e0b6e079c8026c012c009b06070026c13f4009b000d0026c15f4009b00030026c1814009b048d0026c1e04009b06010026c122c009b07bb0026c180c009b05570026c00ec009b00f30026c06cc009b04e50026c138c009b00590026c0cdc009b04f90026c16b4009b02050026c0d44009b01e30026c013400a700850029c022c00a703ad0029c0ecc00a707a50029c15cc00a704d50029c0554035d004d8001801360c0e004d830180136050a004d82bc8013610de004d81b580136001a004d82be801360c0a004d8246801360f02004d8300801360916004d83dd801360aae004d801d8013601e6004d80e480136009e004d81b6801360a12004d83e7801360a0e004d8282801360a06004d81d2801360e7a004d8048801360c7e004d808d80136024606288025c000c009706050025c1234009707810025c18040097048b0025c1eec009706030025c155c0097003b0025c03cc009701c90025c0eac009700d70025c0cf4009700590025c021400970091009d400ce0a0600338283800ce0a0a003383c4800ce0c0e0033800a800ce09fa00338006800ce0016003382be800ce000600338302800ce091a003383c0800ce0c0200338245800ce0f7600338301800ce0aae0033801d800ce01e6003380e4800ce036600338000800ce009e003381b6800ce0a12003382bb800ce06a600338028800ce0c1200338012800ce03a200338202800ce079e003383f9800ce0c2e003380198012e04d2004b81fe8012e02ce004b80eb8012e041e004b83158012e090e004b823f8012e0086004b80208012e009601c48019c18140067048d0019c013c006700030019c1e04006706010019c122c006707bb0019c180c006705570019c00ec006700f30019c07240067000d0019c002c006700010019c0054006700250019c07440067035f0019c1014006701e70019c181c006704fd0019c15f4006700fd0019c092c0067024f0019c13c40067033f0019c13bc006707e90019c075c006708010019c12ec00670341037e400960c0e0025827e800960aee002581a98009603ce0025812d8053a002b000d000ac002c002b0003000ac1814002b048d000ac1e04002b0601000ac122c002b07bb000ac180c002b0557000ac00ec002b00f3000ac0754002b00f7000ac0004002b004f000ac1424002b07cf000ac141c002b0505000ac140c002b0013000ac038c002b03f3000ac0f84002b05e3000ac02fc002b05e9000ac0efc002b05ef000ac17cc002b00150012c0094006702270019c088c006703e90019c0e4c006708510019c06e4006706290019c18fc006704730019c044c0ef100258000800960026002582f1800960bd2002582f7800960be6002583038009609fe00258001800960aee002581a9800960c060025814480096001a002581b680096092e002584298009607ca00258012800ce07de0033827d800ce0f3e0033817c800ce00520033818f800ce040e003382d1815c2004b000d0012c15f4004b06050012c1234004b07810012c1804004b048b0012c1eec004b06030012c155c004b003b0012c03cc004b01c90012c06cc004b004f0012c0db4004b04d50012c010c004b01c10012c05b4041d) (ReplayFast.packedGroup 3 0x7510029c095c00a702510029c07bc00a703410029c0cfc00a706390029c020c00a700ab0029c173400a704bf0107401360c0a004d800580136036a004d8006801360afa004d8246801360f02004d8300801360916004d83dd801360c06004d82ab801360076004d80798013603aa004d80e48013601fa004d802780136012e004d8019801360106020e800ac002c002b036f000ac000c002b0605000ac1234002b0781000ac1804002b048b000ac1eec002b0603000ac155c002b003b000ac03cc002b01d5000ac181c002b0507000ac1414002b04e5000ac139c002b05e3000ac1774002b01bb000ac0054009b033d0026c0234009b00850026c041c009b02870026c0854009b054d0026c1584009b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd000ac15f4002b0003000ac1234002b0781000ac1804002b048b000ac1eec002b0603000ac155c002b003b000ac03cc002b01d5000ac0724002b00fd000ac0004002b004f000ac09f4002b036d000ac005400a705e90029c17bc00a705f30029c013400a7004b0029c0a1400a7023f0029c21bc00a7025b0029c167400a707930029c1e3400a7) (ReplayFast.packedGroup 0 0x2b0607000ac13f4002b0605000ac002c002b01b5000ac0dbc002b))))
def a20 : List (Nat × Nat) := [(5,0x38809303f01f40d4041), (10,0x71015a09c04981f40d4041), (18,0x38817c05782b413a09304881f407802c), (25,0x17e04001fc0fa06701f00ec06e02f), (37,0x6af0e202b815a09c04981f408202e), (38,0x1abc38809303e81a808202f)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd824a8003610ba000d803680036001a001583c78005607de001581c48005608860015821a80056081e0015815480056063605488006c13ec001b04f90006c16cc074100098236800260662000980818002601fa0009825a80026096e000980ae80026035a00098384800260c02000980568002608ba0009832d800260012000d822a800360072000d832c8003600fa000d81b28003601d6000d83438003606ce000d8247806aa001703490005c0004001706050005c1234001706030005c1804001705570005c122c001707810005c1eec001705090005c141c001705050005c140c001704370005c0f740017043d0005c17f4001704410005c1044001706790005c182c001708330005c0d74001700b70005c02640017057d0005c1e24001700d30005c025c001705f30005c03cc001705ef0005c03fc001701010005c17a4001707750005c1c34001705e30005c0d840017017d0005c1314001704290005c1114001702990005c0c74001707ab0005c004c0017047d0064400060c0a00018246800060c0600018300800060aae00018245800060f02000183dd80006066a000181b680006009e0001801d8000601e60001807e8000602020001808280006039200018006800060afa000180058000609560001825780006096a000180db8000600020015805b80056012e001583ba800560b62001582628005602ee001583e8800560dfe001580e380056094a001582438005609b200158335800560156001583498000e06b601588000c00b4000305030000c141c000305050000c13840003000b0000c12dc0003076d0000c176c000305e10000c179c000305ed0000c111c000306f30000c17e4000306050000c06dc0003035d0000c12bc000300030000c1234000307810000c18040003048b0000c1eec000306030000c155c0003003b0000c03cc000301c90000c067c00030001000ac013c002b036d000ac181c002b00150025c13f40097004d0025c012c00a7023f0029c21bc00a7025b0029c0a1400a700530035c21c400d7059d0035c019c00d704f10035c09bc00d704f90035c094400d702570035c1cbc00d702590035c0d7c00d703610035c0b9c00d701ed0035c1bfc00d707950035c106c00d704270035c043c0335006782848019e09d2006782718019e09c2006780328019e0462006782888019e09de006781288019e0a2604f48032c13a400cb04e50032c095c00cb030f013b4018e0c0e0063811f8018e09fa006383018018e0a12006382708018e049e0063838a8018e09e20063828a8018e0a22006381188200200a7025b0029c181c00a7023f0029c13f400a706030029c142400a704e10029c07a400a706d70029c1c5400a705110029c13c400a702310029c200400cd004b83028012e091a004b80278012e0002004b83c08012e0c02004b82458012e0f76004b83018012e0aae004b801d8012e01e6004b80e48012e0006004b80058012e005a004b800a8012e009a004b83fc8012e0096005382f48014e0be605ee8026c181c009b04fd0026c1814009b01b70026c0db4009b07bb0026c180c009b04e70026c15dc009b07b90026c0094009b07210026c1ec4009b03530026c1014009b01d10026c0714009b01610026c0d94009b04d50026c0ff4009b04010026c0c740a9d002d8302800b60016002d80db800b606ba002d825b800b60006002d8246800b60f02002d8300800b60916002d83dd800b60c06002d82ab800b60076002d8079800b603aa002d80e4800b6020a002d807b800b6009e002d813e800b60bea002d82f8800b60bd6002d81b6800b60c0e002d8284800b60f9e002d8283800b60a0a002d8281800b609ce002d8270800b606de002d804d800b60b3a002d800a800b609fa002d8437800b60caa002d83fc800b603a2002d82ee800b60bd2002d8262800b60992002d80b1800b60c96002d82f7800b60b9e002d8119800b60b62002d81fb800b60be6002d8253800b601d2002d80f4800b60096002d8314800b60db2002d831f800b600b2002d838e81dba002b0605000ac002c002b01b7000ac000c002b048d000ac1e04002b0601000ac122c002b07bb000ac180c002b0557000ac00ec002b00f3000ac0754002b01c9000ac0004002b036d000ac181c002b04e3000ac136c002b04e1000ac038c002b04ff000ac15dc002b00bf000ac0d4c002b0851000ac070c002b0393000ac058c002b04f9000ac1b6c07c9000b80018002e0c0a000b82468002e0f02000b83008002e0916000b83dd8002e0c06000b82ab8002e0076000b80798002e03aa000b80e48002e0002000b81b68002e0c0e000b82718002e09b6000b82708002e0016001580da80056002a002d8009800b60bc6002d82f4800b60bde002d82f9800b6009a002d8071800b609fe002d82bb800b6017e002d81a9800b610a2002d8392800b60726002d81f7800b609f2002d836d800b60446002d83d18166a002b0605000ac002c002b01b5000ac0034002b057d000ac000c002b048d000ac1e04002b0601000ac122c002b07bb000ac180c002b0557000ac00ec002b00f3000ac0754002b01c9000ac040c002b00fd000ac03ec002b00f7000ac0004002b004f000ac0db4002b0709000ac181c002b0335000ac13f4002b00150016c15dc005b086d0016c1ee4005b00250016c0d4c005b033d0016c089c005b021b0016c088c005b002d0029c014400a707250029c071400a700830029c121c00a704d90029c075c00a700ab0029c00cc00a7004d0029c0d6c00a7015b0029c17cc00a704fb0029c17bc00a705e90029c178c00a705dd0029c041c00a700530031c1aa400c7071f0031c03ac00c706810031c0d9c00c706bf01c84014e0c0e0053827e8014e06de005380068014e0afa005380018014e0c0a005382468014e0f02005383008014e0916005383dd8014e0c06005382ab8014e0076005380798014e0202005380008014e0ffa005383d78014e0ba2005380bd8014e068a0053809a8014e0d6e042a801bc00dc0e35) (ReplayFast.packedGroup 3 0x15837c8005607de0015801480fca001b06030006c13dc001b06070006c1404001b05090006c13a4001b04e30006c1384001b04f50006c1e3c001b05270006c110c001b018b0288400260c0a00098246800260f0200098300800260916000983dd800260c06000982ab8002601e60009808280026016e00098265800260b62000980bf8002602fa000981b0800260206000980808002601ee0009825a80026096e000981ad800260006000980058002602be000980d680026000200098384800260c0e0009819a8002609ce000982be80026012e000983d78002608da0009800480036067e000d823e8003608fe000d8053800360cb6000d801580036006a000d82328003601d6000d81b3800360356))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x48b000ac1eec002b0603000ac155c002b00f3000ac03fc002b0821000ac2064002b00c901f5400260c0a00098246800260f0200098300800260916000983dd800260c06000982ab8002601e60009807f80026016e000981ae8002606b600098001800260016000982848002602fa0009800480056001a0015819f8005609d600158276800560192) (ReplayFast.packedGroup 0 0x2b0605000ac1234002b0781000ac1804002b))))
def a21 : List (Nat × Nat) := [(0,0xe2024c0fa041), (1,0x5a00f007003481980c8048), (4,0x38809303c01c00de06c03581a40cc064024010406002f), (5,0xe205a41f80e804981e00e0066032012008202f), (6,0xe203f41d40a9052024c0fc078), (10,0x7101fa0f9054824c0e006c02080c0054024), (27,0x3880ae04001fc0fa04f01800bc04001f), (49,0x1c407f83a81600af056824c11802c), (50,0x3fc1f60be05c02dc1600af055029812602e), (51,0x1fe0fb07502f81780b805b82c015e0ad055024c05c02c)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x509001ac141c006b0505001ac140c006b04e1001ac00d400a704010029c0a7c00a7040f0029c0a1400a700990029c1e2400a705f30029c17bc00a705e90029c178c00a705dd0029c192c00a705d30029c014c00d703470035c0b7c00d7023f0035c097400d702510035c13bc00d707d30035c144400d70231012b4014e06ba005383028014e091a005383038014e0c06005382848014e09c2005381f78014e01660053801c8014e0fa60053801d8014e01fe005380278014e009a005381548014e04c6005380258014e05c602ee8026c0fbc009b03890026c036c0099004f819f8013e08fa004f83c8815f2009b03890026c0fbc009b00cb0026c1f84009b05c50026c02f4009b041b0026c0ae40771004b81548012e04c602f2801dc000400770603001dc180400770557001dc122c00770781001dc1eec00770607001dc181400770335001dc1c1400770729001dc036400770785001dc21040af9003981f7800e60c0e00398301800e6050a00398280800e60c0a00398246800e60c02003982ab800e60916003983c0800e60f7600398283800e60a0a00398274800e609ca0039826f800e609ce00398285800e60a4e0039816e800e6107a003982be800e608fa0039806c800e601e60039807f800e60196003983f0800e6065e0039820d800e6054600398145800e60b0200398149800e6052200398167800e6063600398346800e6061a00398278800e60d1600398174800e605060039813b800e604a602f2801ac181c006b0501001ac0d74006b0001001ac1814006b048d001ac180c006b0601001ac155c006b048b001ac1e04006b07bb001ac13ec006b078f001ac148c006b0833001ac0c8c006b033f001ac15f4006b030b001ac0d9c006b078b001ac0be4006b02fb001ac1f94006b02dd001ac002c006b053f001ac03cc006b036b001ac03fc006b01d5001ac00d4007300b3001cc1f84007300c9001cc1314007301d3001cc101400730413001cc107c007302a302c0400d607c6003581f0800d607e6003582c0800d60b9a0035814c80f9a0063035d0018c12d4006300010018c181c006306030018c1424006305070018c1414006305030018c1384006304370018c17f4006304410018c1044006304030018c20cc0063060b0018c0a140063079f0018c15f4006300990018c1444006307890018c17cc006305ef0018c17a4006305e30018c177400630031001ac0364006b03f1001ac13f40081003181ae800c60a1200318270800c60c0600318303800c6050a003183cf800c60a2200318292800c600020031821b800c61066003182be800c609f600318302800c6091a00318300800c60aae00318245800c60f02003183dd800c609d200318271800c601e60031807f800c600620035827a800d609fe0035827e800d607e200358059800d608fa00358065800d60fc200358064800d60ec200358197800d6083a003581af800d604c6082e8018c18140063048d0018c1e04006306010018c122c006307bb0018c180c006305570018c03cc006301d50018c03fc0063035d0018c1424006304e10018c181c006302850018c1e7c006305110018c0004006304370018c141c006304e90018c137c006304e70018c13cc0063033f0018c13bc006305170018c1454006303f10018c02cc006300cb0018c1f84006300c90018c0cbc0063041d0018c1314006304c70018c0a8c006305810018c0a4c006303250018c0c740063068d0018c10c4006304450018c1674006302e90018c073c006302830018c0bcc006303550018c04d4006302550070400ae0322002b8000800ae005600318018800d607ba0035821e819e20063015b0018c20cc0063057d0018c180c006304fb0018c0004006306050018c1234006306010018c155c0063048b0018c1e04006307bb0018c181c006305010018c1e3c006305230018c0c8c0063030b0018c0d9c0063078b0018c0be4006304ef0018c0b740063025f0018c14fc0063036b0018c002c006300f30018c0754006301d30018c17340063036100c24002e0696000b806f8002e01b2000b81768002e06f2000b815480f8a001300030004c0d6c001300010004c18140013048d0004c180c001306010004c155c0013048b0004c1e04001307bb0004c181c001303490004c002c001305010004c00240063015b0018c13ec0063078f0018c148c0063002b0018c2084006303230018c15f40063030b0018c0d9c0063078b0018c0be4006304ef0018c0b740063025f0018c14fc0063036b0018c034c005f00f30017c0754005f01d30017c0d84005f02f70017c0bd4005f02010136400ae07b2002b8219819e20013035b0004c000c0013000b0004c0d24001306050004c1234001306030004c1804001305570004c122c001307810004c1eec0013035d0004c02dc0013002d0004c03cc001300090015c0404005701d50015c1314005704c70015c1dd4005700cd0015c14e40057057d0015c00ac005f00e70017c2084005f07eb0017c074c0871002d8303800b60a02002d8301800b60696002d8068800b601a6002d82be800b6002a002d8275800b607de002d841082022002b057d000ac13dc002b0509000ac13a4002b04e3000ac13d4002b023b000ac149c0df10009830280026016e000981ad8002600060009800580026069200098246800260c0600098300800260aae00098245800260f02000983dd800260c0e0009807980026020200098004800560eea00158066800560afa0015827b800560056001583c780056067e00148015c0cc4005706050015c1234005707810015c18040057048b0015c1eec005706030015c155c005700f30015c140c005705070015c1414005704e10015c12dc0057076d0015c176c005705e10015c179c005705ed0015c111c005706f30015c02dc0057035d0015c0004005706070015c1394005704e70015c10d40057029f0015c2104005700990015c2034005703890015c1e24005704430015c00bc005700310015c18dc005702890015c14dc0795) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5807e8001601fe000580828001603aa000582f1800160196000583f0800160192000582ee80016082e0005826280016098e00058325800160dc20005811b800160872000580e98001606ce0005807380016060e0005805680016056600058229800160ede000580028196a006b0607001ac00c4006b0501001ac0d74006b04b7001ac180c006b) (ReplayFast.packedGroup 0 0x160bde00058079800160bd2))))
def a22 : List (Nat × Nat) := [(2,0xd0c16907e83e41e80f007403241800bb05c02dc1580a8051024c10007c03c01c00d604101f00f007603801b80c005a02a0148090044012), (4,0x38809303c01c00d2066032012008202f), (5,0x4001e20ec07402b01260700240104062029), (10,0xfd07503a01780b70580290126028), (21,0xe205a41d009303c01c00d4066032012008202e), (22,0x1c407e83a81d009303c010406202f), (23,0x4001fc0f107603a01800ae05602a010007f03d01d80e004101f00f0070030), (24,0x7101f80e804981e00e006b033012008202e), (26,0xe203c41d009303c01c00d6066032012008202e), (28,0xe203f41f00f107503a01ca0c905782b0126078038019008202a), (29,0x15f8388140078824c08202d), (37,0x7883b81d80e806482bc122070), (38,0x9603f41f00bb056024c12007802080f0054024), (39,0x3c41d00b7057824c05a025)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1099 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 54, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1099 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<118) : outRef i%2≠0 → outRef i/2<1099 ∧ newAt (outRef i/2)=i := by
  by_cases he0_1 : i<64
  · have h := routePg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := routePg1 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<118 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<118 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<118 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<118 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<118 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<118 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<118 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<118 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<118 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<118 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<118 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<118 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<118 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<118 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<118 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<118 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<118 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 11, newAt (1088+i.val)<118 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1099) : newAt i<118 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_9 : i<576
  · by_cases he0_4 : i<256
    · by_cases he0_2 : i<128
      · by_cases he0_1 : i<64
        · have h := newPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · have h := newPg1 ⟨i-64,by omega⟩
          rw [show 64+(i-64)=i by omega] at h
          exact h
      · by_cases he2_3 : i<192
        · have h := newPg2 ⟨i-128,by omega⟩
          rw [show 128+(i-128)=i by omega] at h
          exact h
        · have h := newPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
    · by_cases he4_6 : i<384
      · by_cases he4_5 : i<320
        · have h := newPg4 ⟨i-256,by omega⟩
          rw [show 256+(i-256)=i by omega] at h
          exact h
        · have h := newPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
      · by_cases he6_7 : i<448
        · have h := newPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
        · by_cases he7_8 : i<512
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
  · by_cases he9_13 : i<832
    · by_cases he9_11 : i<704
      · by_cases he9_10 : i<640
        · have h := newPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
        · have h := newPg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
      · by_cases he11_12 : i<768
        · have h := newPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
        · have h := newPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
    · by_cases he13_15 : i<960
      · by_cases he13_14 : i<896
        · have h := newPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
        · have h := newPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
      · by_cases he15_16 : i<1024
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<7143 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 54, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<7143 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<118) : outRef i%2=0 → outRef i/2<7143 ∧ wantedMask i=rootMask (outRef i/2) := by
  by_cases he0_1 : i<64
  · have h := oldPg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := oldPg1 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2.H1 := by
  intro f h i hi
  change Replay.Sat f (wantedMask i)
  by_cases e : outRef i%2=0
  · have eq := oldEq i hi e
    rw [eq.2]
    exact h _ eq.1
  · have good := allReplay (seedInit f h)
    have rr := routeNew i hi e
    have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
    rw [rr.2] at ne
    rw [ne]
    exact good _
