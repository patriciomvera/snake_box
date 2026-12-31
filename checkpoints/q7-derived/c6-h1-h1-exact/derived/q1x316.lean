import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H1_R2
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3a4e0007f91fd77f043113494d243a38e950a28e900a20e8b7f8dfd67f00d213590d6d35941573589fd57efc7587ef9fa30c20705253827c252827a251dfa21bfc1531d7c754053875108201f307d81f00e343880e1c13604d425f0bfc2fa0be40bd02f025008141fe07f40b204a8129 else 0x2ea54fd2ed8bb7540157d568ca805258a8552655682a11498568605e2418901240156517205c117005c317153a4508e03480b2022805e0047fa1fdb7f15faa2f411477f9dfda254e0157f99fd97f0c72d1db0d741d911401da459e16745a316345a716585a08005fd87f0800135a0d6b) else (if page < 3 then 0x57115c65722095824e089811203a80ca028807a00a7fbdfe17f2dfb156d5664493604380e6031809e01d8025fca7ec1162459d168809a01c7f2608081d6012409102e54310305439031543d63a595208b81e4f655270f6b58994a05949fbb7df0e63397e0417eb953154c9534563a072 else (if page < 4 then 0x45ddd8073a1d2d7369d52737dcde749dd2672d190974358a67411ce95fbd7ed72b5b566ee5b3b6ce9beb6d29b496eb1bab6cc5bec6e4189c6269b875f79b056c0595e623988d641190261498505d697c64d7960b5a656d7825e096825208a811603b80ce029807e00b7fc1fe27f31fb2 else 0x55014a246a509a40d8f6c3a84e6435e4d2f2ee4a87257c90a1dc8712172c3bb0c8829708a81647905e427915f307619f4a758dd3b7501cf573d1cf773e5c3470e5bcd6f45b726dd5b777b8de867a15ecb7a25eb17a11ec962b17927959e554d19bfb7551b8149412554945af745bd174))) else (if page < 8 then (if page < 6 then 0x260c978220c87021e086f21b484f215484c210482f20e082d20a4828209c7fd200c7f81fd07ec1fc47ea1fa47e31f7c7d51f407c91eb47b51ea55e71a6d30219dc653191863d2d4862928bc61b220060f5c6170a5be16dd5aed6b15a85672599964b58b560d572d5b756a55995615571 else (if page < 7 then 0x37d8ded3748dd0373cdce3694d9d338ccda3358cb332dccb231f8b542d08b4a2d04b3d2cccb272c0cb0a2c04aff2bf4af92b4cad82b40acc2b00abd2ae4aaf2ab0aa628c4a20289ca1f2854a1d2850a0827f49f227989ed27909e226ec9c026dc9b326a49a6269499f265099a264498d else 0x344700184460017fc28d0998262095413d02fc0b5838168057a55d857794c252d14b951d147951ad3054be92f14be52ef4b9d2ed4b992e44b652d64b3d2cc4b2d2c44b092c03f7cfd73f30fd33e58f953e50f933e48f903c7cf0f3c10f0a3b68ed73ab0ea53860e113828e103800e06)) else (if page < 9 then 0x6b698a1623d87d5f517685d5556e58ad6b95a996a53a74e9f5144e9e5944d7535dd63634acd2d5888cdf5959639335d629257495c568077055e47105590695569c69355f069255b1567558d22345048f1393d13f1c44d2e1c251a61c30d260380d22037cd2031e8c6c31ac7070348702 else (if page < 10 then 0x831e0c683160c200f5296603d41761b1dbd48a14e849a890e406993b24b1d6545d80b15c882b33f2071f30387d1350129f46052991f5929e4170dde4c05af248d171e7d91f637d89c9c7ce5c557d51f467cf5ef1694dac37c69f027bd9bc574c1ddd7675b6773a9d9c6b41c906b81772 else 0x24ac6d73bb515f6b49ce75e0978529405e30054c65319001317e45f817d45eb009c02600946ea1bac6e21bb06e01b786e61b7cffa3ccce2a4d24a8c31a4c68580954c53a889458d561e52305fe59d5695593c04f50616d65a8d6a4776d213766513583560cf833a0cd832e0ca83260c8)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x224cced5839b3e5b54bb16261f66633507b5a4d21b03f85bc6f95b474879c282288b951c608d9246d61a3648f3238a56626db835078e54fa2db902c1acd21d732dcca7d95e1e3fa178042b95ce20611595860e671ce00f8174492239ac4db1cd8f396328f0b8344ba24cd46d424a872c else 0x529375404522909c85553fe0ffd3938d3549a0271051922b2550d08141c0cd23c08c97384a53487dc8924713276b1da517134a5f764d19268f03646fd173d5c5d33f137436814b5cf67bb1617834d7a52908a452259ce2710873c4d4194064e8d49493113a4871542295813400e04d3) else (if page < 14 then 0x64a5ad56b2d8c57b6c1a178b9e2f7cbd822639423856a81d77aad928728dedc75cdbe20ba1c2260a980c7091d7475ddd75603998564b192564c58dc76a181820c103e2ff017f0cfc0672e08c1029608e3295c1c0455ccec489932c29246b569d93285b713488365165405875a0e30e69 else (if page < 15 then 0x7bb55280d24bde2fe0ed336f9154227052b2fdc6b11db51881b10c08050ca730a182743d8c2c04c90fb72c953d920f92a24a8126949983670014c0c303cc0a0744cf434141d3073c2e30d0034b0d8d05e41803610db40000b582a106606b406546ca0af8175650410e6095db74ce9819 else 0x2950714291cfdd1b09d4f01cdd021c94f552a048a66d0ca4a243cd3740dc1d44925868033888d03251380a7c09424e894225046fa1bc493524d808715206d53d7923274f9d785fadc1749118cb6c992476f0193f5fa4bed4c8d33b4cf58091de023008d1cdb78c9cef6f057b461c174b))) else (if page < 19 then (if page < 17 then 0x71f158c0d5524248f072222f09041c819890d6034c490d3326d1517d45f94634c9529d6ccd32e4d0426c09b826b22f9098072d54a573deeb2414ffb4d2948e3cd4e2c53b1601567d34b3ff141a365959a518518c161c8f24d008d6070521a06d827744f05224ca86be24688bb552113b else (if page < 18 then 0x554977a542803104285805810f3a39c85851650d442fb954308b450465e8bf0156418c16d5acc537c16864b5a42363d6b28369a4813785a66911c456f0c4cf140573c583c804691cd0b55105722de8570551c57114215495294d903d1858e53704cd3f115542d9da4353edc8248e44d8 else 0x1d64b7b25d45b214e85d25dd9a1a64b8a7448ec54f58c45d36ec12302388610011c02e13e0e0d13715461468cd022b4a5b07ee0d7140d26d1459cd31425b737a4ca415ec852c2fc523714e024d093961665edd286d7c530686d8d4012c54065084e96fd4a3d4a60d7170fcff97221216)) else (if page < 20 then 0x140050607e8197735450a2dc8a6d13f96000b241f907b84d014845cc770c5ba45405ae16ad06316d055f14f0be0688852f5f98dd53e6451822e41882ec81a506901a6554c4d1301451c145c8ab146d979062c1f70d5cafb35f872622dd2f641048a807b410713b0f6715252702248d80 else (if page < 21 then 0x65f055e65dcbc66928bbf13c5a3813c055722e879b2a8c89f6ce5a12159c5742df8e46574965e3ad45023cc133966499934cf05751e51cd425e55c268c0c1213dce451ecc18a06682bd13d0bbe067854c13e44f614344f515805633cece6845b453913988ee069c54e06b45581654564 else 0x83844d913385651598be4688056a1380c49552ce8f146450e360c51513fc8a0233450b27edce315ac7e514305621fa1976233997d)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0x102001401d806b006a01cc015800b002201e401b806707e60fdc0178139002e00cc025804d00c204f418b807b0152021400a804f007e003c00f80e5004200c4014813b00ba020c013817f00d201d4038806f00ee09f403180450082000403f8009000e000c006801900fa012402a80390026017c01e8043 else 0x1b400d802301160094044801d00a2014c01681f3)
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3400700a0036004c01600e8015005004a00f001700d004b004402b000801b012c04b012c0050108043009002c00b4006012c010000000f008c00100f400400d403b00b801e00c404100e401d0064046012001f0084044012400800bc025000c037008800900e000c002c03e002800e else 0x12c04b012c04b012c04b012c04b012c04b012c04b012c020012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c027012c04b012c04b012c04b012c04b012c04b012c04b012c04b011c045012c026006803f) else (if page < 3 then 0x6004b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c02a0070030012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b else (if page < 4 then 0x12c04b012c04b012c04b010004b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b else 0x12c012012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b))) else (if page < 8 then (if page < 6 then 0x12c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b else (if page < 7 then 0x12c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b00a404b012c04b012c04b012c04b012c04b012c04b else 0x12c04b012c04b00c804b00cc04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b)) else (if page < 9 then 0x12c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b else (if page < 10 then 0x12c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b else 0x12c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x12c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b else 0x12c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b) else (if page < 14 then 0x12c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b else (if page < 15 then 0x12c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b else 0x12c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b))) else (if page < 19 then (if page < 17 then 0x12c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b else (if page < 18 then 0x12c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b else 0x12c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b)) else (if page < 20 then 0x12c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b else (if page < 21 then 0x12c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b else 0x12c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b012c04b)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x6f01880bc0572d094cb423f2d08ecb4233b405a025006ed01880b404bb405a02b012ed01880b4057ac07602f015f602f015802f580ec05a02bec05a02b005f602f01680ae5211f94847652119d20310148097480c4052027ce037017809f380dc052027dc052027003ee02f014809e3e11d8f8466f807c0360178e84663a111ba01d00a8036e8074036015b603b00f806fb00f806c0176c07601d00df601d00d802fb00f807403719088d900c805c02b5c06e017003d701b807c02f5c06e01900bee01900b801f700f806402f44062011004d100880340134402200f004c401e00d004e202f008803e7807c02200fbc03e011007de011007801fe011007801fe011007802f1016804401b3403a011006da01d0088036d008803400bd008803400bd0088034017880a4022009920190088026900c80440139008802400b48044012007c8044012007,0xa3f0a1109fb09e509cf09b9098b095d092f090108d308a60878084b081e080807f207dc07ae07800752072406f706ca06b4069e0670065a0644061605e805ba058d055f0532050504ef04c1049304650437040a03dd03af03810353032702fa02cc029f02720246021a01ed01bf019201650139010d00e000b200850059002c0000) else (0x7f02f813c03ffc0be057027ff02f816c03ffc0c205f00fff030817c09ffc0c205f02bff030817c0b7f40ba05500efd02e815409bf40c205d00efd030817409bf40c205d02afd02e816c03bf40ba05b026fd03081740b7590a5f90308164033e40b205500ce102c8154033e40c205902af10308144023c40a2049008e10288124023840a204d008e1028813c023b40a204d022e102c81440934109dd0426f41097d0425b41094d0423f4108ed0423341088d0010004101f00f00700300107f01f80ec06f3b08fcec23b7603b015806e6e12d9b847e6e11d9b84666c07601f00e006e032013005adc0ee03700bdb81dc06e027b701b809c02f6e07701c80dedc07203700bf101880a402304062029008c101880b4023880b4052011820310178047101780a4023880bc05a0119784a65e11d978467780bc04e00fde02f015809f780c405e027,0xa2709f909cb099d096f0941091308e508b70889085b082d07ff07d107a30775075f0731070306d506a70679064b061d05ef05c105930565054f05390523050d04f704e104cb04b5049f043b040d03f703e103b2039c03860370035a02f602c702980269023a020b01dd01af01810154012600f900cc00b600a0008a005c002e0000)) else (if page < 3 then (0xfe077037817e040fe06f02fc081fc0ee05fbe85e6fa171be8586fa141be84eefa137be84befa12dbe84a6fa11fbe8476fa119be8446040fa07502ec081f40ea06dfe07d03d80eef2141bc84eef2137bc84bef212dbc84a6f2119bc8447f81dc0ae037fe07703380dff81e40ee037b884bee212db88466de15db78546de12bfe06f02780bff81bc0ce02ffe06f033813ff81bc0d602ffe06f035813ff81c40de02ffe071037813ff81c40de067fe07103781aeda169b68567e81b40ca02dfa06d0328137e81c40da02dfa0710368197e81b40d604dfa07103681aed2117b48427c81c40d2029e206903380a6c2141b08447081740b2051c205f02c81470817c0ba051c205f02e8166be151,0x854082607f707c807b2079c07860770075a0744072e0718070206ec06d606c006aa067b064c061e060805f205dc05c605b0059a0584056e0540051204e404ce04b804a2048c047604600432040403d603a8037a034c031e02f002c202ac02960268023a020c01de01b00182016c0156012800fa00e400ce00a00072004400160000) else (if page < 4 then (0x5f82e416e0378083c41820b1f106082c4153e20c105882b7c41620ad054f883041620aff105882bc153820b105782a7c41620af056e082c415e0adb105782ac14f620ad0558237ac1760af055dd82b415608bbb05782b4157e20e905882a6dc15e0a7043db82a414e087b705782a414fc20c10508267841820a104ef0828413a099c10508274133c20c1050827f8414209f04ce0828413e099e1050827c13b820a104f82768413e09d04cf0837c14209fdb05d827c1377609f04d822eec13a09b045dd827c13a09bb704f825c10fae0b704c825edc13e09904be782bc13e08fcf04f823c1175e09f047822f7419a09d046e682b413a08dd90648264113920a904c8226a4132089042e482641120878103f81f40830207f03e8186040fe07d038c081fc0fa079bf85f6fe179bf85c6fe161bf8506fe13bbf84defe12fbf84b6fe129bf847efe11dbf8466fe111,0xa630a340a0409d509a609770948091908ea08bb088c085d082e07ff07d007a107720743071406e506b606870658062905fa05cb059c056d053e050f04e004b104820453042403f503c6039703680339030a02db02ac027d024e021f01f001c1019201630134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0xd1028e68136e407362031af017d680b6ac05752029a7013d280967c03f3a01d9b00dcc80665c02f2a01591008c7803e3401b1600b89004c3801e020f10708306020f90708306020f90788306020f90788387c41de0e9058c041e20ef074f883bc19e0aff1076833415be20ed07282b7e41d20c9054f883a41920a9f10748394153e20e907382a7841b20d1050f0837c1b20a1dd06a833413bc20dd06a8277e41b20c904cf083641aa099e106c835c1330107883841a3e20d10668327841a20cd064f883841a20cff1068833c193e20d106783374419e0cd064f0837c1a20cfcf066832c1179a0c906282179419a0c9062ea83341920c580030417c0bc05c02c00817e0bb05b827efc1760b7057fd02f81780bb05902a8135760ab04d80eefc1760ab01dde82ec13603bf605f02e016e0b2053025adc14e09701bdf82dc14e037,0xa0009eb09d609c109ac09970982096d09580943092e0919090408ef08da08c508b0089b08860871085c08470832080207d207a207720743071306e406b506860657062805f905ca059b056c053d050e04df04b004810451042203f303c4039503660337030802d902aa027b024c01f501c601970141011200e300b4005e002f0000)))) else (if page < 8 then (if page < 6 then (0xf004e01c004601cf304f027003c01cf807982600f0018f807802600f007000c7983c013007000c7802600e607000c79838013006000c7c03301300780260063cc1980980260063801980980300130031c00c804c0180090018f806002600f004000c79830013004000c7803001300700200063381800980270100031980c004c0130080018c8060026009004000c7c02b81300780170063cc15c09801700638015c09803000b8031800ae04c010005c018f805602600f002c00c7982b013002c00c7802b013007001600638015809803000b0031800ac04c0100058018f30540260050018e005402600c002800c6002a01300400140063cc13002300c7c027813007800f0063cc13c09800f00638013c0980300078031f00e004981e00c1e60e0030004fe018009303c0103e0180078020004f0015c040017004f00158040016004fe0150078014004fe013c09303c007b8013c06000f004fe013809303c0073c013807000e004fe013009303c0063cc130018009c04103fe07ffd03efc81e7d40ebe6073f1038f781bfb40dbd2069e5032f081877c0bfba05ddb02dec81675c0afaa055,0xd200ce40ca80c6c0c230be70bab0b6f0b260aea0aa10a580a0f09d3098a094108f808af0866082a07e10798074f071306ca0681063805fc05b3056a053b04f204b6046d0431040203c6038a034e031202d6029a025e022201e601aa017b01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 7 then (0x3e019c0a803c0138051f00cc05401e0098028f806002a00f004001478030015007002000a3801800a803001000519c0c00540138080028f805702a00f002e0146002b815004001700a3e01e6078011fc03c00f0070011f983800c0023f806001e0080023f30600100047e00c00380100047800ac02000b0047f00f304f01e003df00f004f01e00e001ef307802780e001ef004f01cc0e001ef307002780c001ee004f01cc0c001ee006702780c004e00f7c030013c078020007bcc18009e020007bc018009e038010003d9c0c004f013808001ecc060027809804000f64030013c048020007be015c09e03c00b803de60ae04f00b803dc00ae04f018005c01ec0057027808002e00f7c02b013c078016007b8015809e03000b003d800ac04f010005801ef805402780f002800f7002a013c060014007b0015009e02000a003df00f304e01e0039f00f004e01e00e001cf307802700e001cf004e01cc0e001cf807002700f006000e79838013806000e7002700e606000e70033813806002700738019809c03001300399009c0398120039f00c004e01e008001cf3060027008001cf006002700e004000e67030013804e0200073e015c09c03c00b8039e60ae04e00b8039c00ae04e018005c01cc0057027008002e00e7c02b01380780160073c015809c03800b0039c00ac04e018005801cc0056027008002c00e7c02a01380780140073cc15009c01400738015009c03000a0039800a804e010005001c,0x10ee10a5105c10130fca0f810f380eef0ea60e770e3b0e0c0dd00da10d650d290ced0ca40c680c2c0bf00bb40b6b0b220ae60a9d0a540a0b09c20979093d08f408ab0862081907d00787073e06f506b90670063405f805af0573053704ee04a50469042003e4039b0352030902cd0284023b01f201a90160011700ce009200490000) else (0x6402a005e806402bb009dc0275009cb015802eb007802f600f005ec01a00b9c01e007a803400b50048017b51d5fe01e60f003c01c3e01e60e003c0183e01e00e003c01c00c1e60f007001c00c1f00f306701e009df00f006701e00e004ef307803380e004ef807803300f00700267983c01980700267c03801980780300133e01e60c003c0103e01800780398103e01e00c003c01c0081e60f006001c0081e00c003981c0081f00e006001e00c0040f307003000c0040e006001cc0c0040f007003000e00600207c033818007802701038019c0c00300138081f00cc06001e0098040f006603000e004c0207003301800600260103e01900c003c0120081e00c806001c0090040e006403000c00480207c02b80f00730177c03c015c07803800bbe01c00ae03c018005de60e0057018005df00c005701e008002ec005701cc08002ef006002b80e004001770030015c06002000bb381800ae027010005d900c0057012008002ef807982b00f002cf807802b00f00700167c038015807803000b3cc1c00ac03000b3e01800ac03c0100059c00c0056018008002cf805702b00f002e0166002b815804001700b3e01e60a803c00a3e015007803980a3e01e00a803c01c0051e60f005401c0051f00e005401e00c0028f307002a00c0028,0xee30ec40ea50e930e810e6f0e4e0e2e0e0f0df00dd00db10d920d7a0d3e0d020cb90c7d0c410bf80bbc0b730b370aee0ab20a760a2d09f109b5096c093008f408ab0862081907d00787073e06f506ac0663062705de05950559051004d4048b044203f903b00374032b02e202a6025d021401cb01820146010a00c10085003c0000))) else (if page < 9 then (0x9d04c82572c13608bab047822e3c11a08ba7047821e9411a0858d0448217e81d40abf40ea065fa07903af7039f5039eb02580af781ac057bc0d604bda06b015ef03681af3811c04fbc0ce027de069033e502280976819404bb40d2065e6023e606bd6067ca023e6065be05b00ddd02d806ef81740b77c0ae017be05902bdd02a8056e81640ab6c027cc0b75c0276c0af54027cc0ab6c0ab5c0abf407a03bf203901bf203700cf2037014c101c80dfa8057a8096500af501cf2015ca02d012da025002e5014809690128016d0148096b011ce023940475403a015e805400b54032015,0x71006ee06cc06aa0688066606440622060105e005bf05ab0597057605550534051304f204d104b0048f046e044d042c0418040403f003dc03c803a70386036503440323030202e102cd02b902a50291027d026902550241022001ff01df01bf019e018a01760163014f013c011b00fb00da00ba009a008700740061004000210000) else (if page < 10 then (0x6342fcdfa2e9df82e8da62bfd54043021000c004bf02000fe07a03b013c07d7009f04e826412c088f30640123cc13c09c04d822be41e60e806c02e2fc08003f81f40dc05e01f00efcc1dc0de068033c1940c80275f00fe07d03d01e40b803cbe04700fe07d03080ec04001d00d5f80fe07d03d01c40bc03e017f702ec1600af053023a7407a01f00f007602a00d4001e20ec074034015fc20c105f02dc160037c1008803c012005bb051027c1360860425e01f00ec04001f00e805802800c80830415c078038018005d1e02f00f804001f00d005ac008003081780b80500105c82dc08002800c4b80dc03e01800bc054026bf01fc0f407603881b80c203ebf05e00fe07a03c81d80e806102e80f80717e03f81e80ec06e02f00fb041500a104f8180050018bf02000fe07a03b017807d7004001c40d806802800c2d007003481980c80480147c030011408604201e0081bc0be050027c134096c105d8104077440920450218109f60f3f7079fa83cfb41ca0a5f50748397c81d40e6072028bcc1d7e60e7f3072fa83641abe40da06b0350125e6093f306df9835fcc1ab7a0bb04ede82ec15b820bd05dfc82e416f720b704cdc82dc153820b905bfa02f01700b20520252b41520a5d504e82567412a085,0xe830e6b0e530e3b0e230de40d8d0d440d220ce60caa0c460be30b8c0b1b0ab70a6e0a1709cd0984094808ff0890083907e2078b074f06f80694060905b2055c050504ae0457040103b80389034d03380323030e02ec02ca028e02790264024f022d01f101dc01c701b2019d017b01590137011500f300d100af0066004400220000) else (0x10007f03d01d80dc03e01e00ec05401aa803a01a007803801900c00520260120052d807003681a80c804c0165e010007d03c817c0ae037f305e02e0148094f1076039c1a00cf05802a77019a0bc04e826810be60bc05c02a413a0859d01fc0fa03e01e00ec05e02d00f8077901a80cc06402d01580a80220097203501980c8022009002800c004b781c80d4066032008ada07203501980c8022e405a02b015004401200500180096d03901680ac0540095a40e405a02b01500255903901680ac05400946c0e405a02b01500256d01100480140060025a404401200500180095f01100480140060025e40e803c01c00c8048014be81d007803801900900292d03a00f00700320120052fe07401e00e006402400a47c0e803c01c00c80480148c81d007803801900900294103a00f007003201200523a07401e00e006402400a6362fc82b805d7e8ba20ac0165fa2e882a0051978c6a0c00205d22d3828813c02200f5d22d48288045740b4e0a201170237683800c1b68d5e0d606a01580a9ac0d0e0ce0275a82bf8260031cb0e2e0e603371637683900c9ac0d0e0cc02657e2aa8248025da8e7e0f207801c80e1d58e820f003875639683a80d55501140840050013441974190048ed60f803c76a3a083c80e5d5c1e4072e202eb8803ae202db88036e046dbd60689d5c687d1065fd0c65dcbc637cb8635c6c5fb,0xfcd0f500ec60e6f0e180ddc0d860d3d0cf40c760c070b980b4e0b040a950a4b0a0109b7096d092308d9088f083807e1078a073306dc0685062e05d705a505730541050f04c30491045f042d03e103af037d034b031902e702b502690237020501c60194016f013d0118010200ec00d600c000a80090007800600048003000180000))))) else (if page < 16 then (if page < 13 then (if page < 12 then (0x5d00798260031c0c1e6023f307801c00d40660327982f016e0a404e8267b584001e60c906081e35783cc0fe05f02a007fcc17c0bb0568268117ac41e7b80bc050027413408cf307802ec13c040018f0307983c00e17c07e02000fa06c030816c07803baa8085005001a800c005d820008203e01d80e0023fc0f3067027b880f3070837013a099be03f01f00f3078033010007f03c017007803bf107083781b80d80504f02600bc04901f00ec06e02000f80740337e07f02000fe07a02b80f806e01fbe046013008003e81e80aa03c01c0080032016e004001f40f406102a814007802000cc001fc0f405701f00dc04001f00d70307981fc0e206f0325f8079830417009401600a2fc03cc15802cbf00f305400a3cc1980ac03e81c40dbf20f307083041331e04f017807c03b010007c03a00ef907983841b00c1d5e0f303f817c0a804fba00f304f007b8183cc0fe06f03200bfe013008003c81d80e805801c008003201600a7030be03f01e608003f81f40e206602e00f00770007c83cc1e00c10544001f20f307802e0151c08d5e0f3e2030417ff00da06b035015c0780176e02f014009d04d021788033f307001a80cc0640305e02b00f804001e40ec07403001580a803800c5f810007f03d01c40ce03e01bf5638181a80cc0649601c40ca03c01800b405536037819c07c03801b80c802dc80b4056011006402a012005001b901800ba05a02b015009801c0097a03600f807603001680a804801abf82000fa07a03600f006002d0154a02300a804c00e00600290130080032016008f1026c07f03380f807002f00b71010007f03e81c407c03001780b70413a09a04c8232fc03801580600166ec357f0033417c0b80570278138060020007fc41820be05e02e01400409c04001f40e805b01d808003a014fc04001f40f407403600f807803b015006a000fe07a03b01b807c03801b80c804c016,0x15af157d1558150f14c6147a142e13e513cd1384133b13091298126611f511c6117c10e4109b10110fa00f080e8b0e1b0dcf0d760d440d120cc90c8d0c1c0be00b940b620b160a7f09e5099b0951092c090908b3086a0854080b0773070f06d00679061505a6053704c8045703bf035b02ea02ae026f025701da01840114008a0000) else (0x9700f806e03001780a8022007e2024c0837e07f02000fe07a03380f806e02fbf03f810007f03b01b40d603e01dcb815c03e01d80c005e026008802f8812e03580f806002f014807c023e20ee05f02ec15e0ad05300bbf816e08003f81ac08203e01d80dc06002fbc02000fa07903380e006e029be04a015008003e81e80ca03c01c00c0052026be02000fa07302e00f25803c01d80c005a024008802e3c03e01b808003e01a008801efc0fe04001fc0fa07603700f80777c09602ec10007d03880f0076030016806e5807d03580f007603001680923009802c015c06e02901000640232805400e0060029013004400b7804001f40f205701c00dc0337808c03e016e08003c81600700370128080033e20e505b82bc1537c08e03f017609c04001f40b803c01d809404001dbe03f010007f03e81d00d803c01df883ac1760b005682923c09e03f815c07c037010007c035820be05c02c013e09d0206c02e014009904b0253c81c20df06a033c125e40f1077839015e0a2b003800fa07103081600a002000ef101677804001f40f207603400e3c81c20df06a027c125800ae04001b808203e01e00e006002f013003bc419e0be05782a814c09fcf051027c12408f042710126081e204001e20c105c02b4081c405701d806002f014808003e016008cb807c03701800bc0540290075601e807c03b01800b405402000f80740230007883b81d80d0054ed835783581a9d00dda06a0330193811ac7b01760b0056828812408c0435d0079827003969813801cb4c09800c7883b416e0af054f903c41da0b805802b41520a60517102fc13607f02000fe07a033810402dc40bf03f80fe07d02c815c083dc0be05802bc15408eee05f02bc1540a604771026c05f02b810404dc0c2f80fe07982000fa07103780eef00f804001f40f206102b80e006f7c07e02000fa074030816c07803bf307001800b405602a5f023809c04001f40b603c01d808003b2e01f00dc06002f015003800f5500140060024600c204901c0064028011,0x171c16b81695162415b3154214d1146e13e4138012e8129e123a11d6116510da107610050fa10f3d0ea50e690dc40d530d0a0c990c430bfa0bb10b680af70ae10a8a0a4109aa0954090b08e80891081307af072506db06a9066a065205ef05bd05980573053704c7044903e5039c035303090296022501b4016b00ed008900570000)) else (if page < 14 then (0x1c20be04f826812c08ef406e03601aa0c404a6e02f014009d04d02537017809d04d02501190007083781b80d80684600b002000c80580110107f03f01f00e00604041fc0fc07c03c01810107f03f01f00f00707402e01600a90520223b01b80d006683101194a035013809804b0055f010007d03d01b00b92803400c00520260047e03801ba0da06a03337817c09f04d025811ddc0be05802bc1540a68003c41dc0ec0740343c41dc0ec0740340161fc0df06d035819c09e9601b006002d0150032000e106e03601a00a0e806c03401920c40446c02e013209604a0222000e106f03601a00a08003c41d80e806802c2000f107703b01a00b08003c41dc0e806802c3601700a004c8250111c00a104f0270130090de05f028013e0960475f028013e09a04b023b7817c0a004f826811dd80bc05802b414808cf907983c41b00b7d80608274132088b905b81e0080018cbc6350a0030010003e01e00e0061c404001fc0f406e02f010404110048014005a02000880380111e04f017807602000f805801d55003e0110078013880c004981f404001fe2030012607d02f00823e09c04001f40b603b0100077880930100066fe0bb04e02000fa05501d808003b18030815c06e02000c8022fc08003f81e80c205701f00df8183c80477e04001fc0ec06102d80f8077f20e106082f81780b804f8102000fa07a02a80ec04001f00ece01fc0fa05b01f00ec04001f00e8058029c404e824fe41c20c105f02ec17009d020710126079e203841820b0020740381de010007903a01c40ce037bf03f810007f03e81d80d603e01d80bec00e004001f40c2057010007402fc409604a006002f01680a402200f9602b00fa06501e00c005a02a,0x13991350130712be1275122b11e11197114d110310ba107110270fdd0f930f4a0f010eb80e6e0e250ddc0d920d480cff0cb60c6c0c220bd80b8e0b450afc0ab30a6a0a2109d8099c0960092408b1084d07e90785074606fc06b2064e061e05ad055604f204cd0469040603a3031902f6029302700233021b01c4014600d500640000) else (if page < 15 then (0x7e03e01ea0e406a71019e04f97047816e0ae03700dc06002f010007c03400efe07001fc0fa06e03081780b805001d80dc041f808003e81e80e806102e01600a003c0104041d80dc06082ec15a09d04600ec059d00d805c02dc1600a904c822006e028a081fc0fa07a03c818407c03c01bc780bc03e01b808003e01a00cc780fe04f01f008003e01a008fd03d01c40c205e02680f00411802480e004001900b0052f008003c81d00ae03800bde010007903b01740aa0388c01840ae03701000640296004001840b80570280082300370100064028011003df010007d03a016c07601d9701b807c03001780980171c02e00f004001d00a002ef807d03d01d00e2061016c700fa061010007402800c8003841820be05d82640816e03801bc0d406602700babc06002f81680ac04e00f5400e00600288138098048ac01e00b205602a01200317e04001fc0f407603700fafc08003f81e80d206701f5f010007d03d01d00b803cbe01f40f407403601700792e03700f806002f013003a10048014006001200600258010006102f01600a0020b002000c205e02e01600416004001840b805802800825006801c00a404c0240044a00d003801800a404c0249601b007803001680a80492803400e006002901200225003801800a404c0240044b00d803c01800b404800c8f017807c02000f805801d1e02f00f804001f00d003a5c06e01f00bc0540260075c010007103701a00a0030b802000e206e03601400612e01f00c005e02a013003a5c06e01f00c005e02a00744006002000880380180088e017007802000e80680191002800c004001100700323005801c00800320140044600b0038010006402c0148c00e004001900b00500111c02e00f004001d00d00523805c01e008003a0140064400a00300100044018008ee06082ec15e0ad0474580ac01e00c005c00de20c905c02b41520888003e41ec0f406482e3841820be05682a4081b00c105b827c132088,0x165f16231600156814d1144713c9134c12db1277121311b1115a110310ac10550ffe0fa70f500ef90ea20e4b0df40d9d0d460cef0c980c410bea0b930b3c0ae50a8e0a3709e00989093208db0884082d07d6077f072806d1067a062305cc0575051e04c70470041903c2036b031402bd0266020f01b8016f012500dc009200490000) else (0x7001fc0fa07a03081600ae03e01b808003b1802c00dc04001d00c805bf816e09e03f81f40c203b01b808003e01de820f207802b80e002e8c02600be05701c00dc04001900a4001e20ec068033c1600afaa811e01f00dc03e01a00c8044009960ae05602ae3c07f02d80ec04001f00b5f010007d03d019407802dbe03f010007d03d015403b1804c016006e01f00e806788101079838417009d04cc700fa05501d808003e01d8e01f40aa03c0100074035280340194070030014809a800c004001040760370184a006e03001680a404c008be02000fa07403881ac077e60be05e02dc1520990454b007803001680a8022005b7054828013a09904380623803c0100074034011002de00fe07d03c812407003788012406002000880380195f03200b005002501100127607a02f01700b604a00d5fc0f405e02e016c09401abe81e80bc05c02d81280357d03a01700b005502200523207402e01600aa04400a4740f405e02e016c09401a8f81e80bc05c02d81280355d04a015003801800a8012c007f03e818409e01d008c700fa05b01d808003a014be02000fa074030813405b7e03f81f40ec05e02080ee000f107703a01a00adf107703b01d00e10587402e01600a9052021f8810006082f01700a0be01fc0fa07902e00ef8419a0bc04e82641190007c83cc1c00b804c5f00fe07d0388194077d80cd06082b415209dee05f02bc1540a90477982f816e0a904f821e800bb040010407602080030417609f04c8103841820bb05782a40810006082ec15e0a902060827c13209604a02230414206000f00700311a02d007803801b0054a80d402e01600ac015e20e705b82b41530007c83cc1920c1f907983c41820a9f106682b415209de605702a014e086ea05702b015608ae405602a014a084,0x146b13e1138a130012b4124311ec1179114a10f3109c10450fee0f970f400ee90e920e3b0de40d8d0d370ce00c8a0c330bdc0b850b2e0ad70a800a2909d2097b092408cd0876081f07c80771071a06d00687063e05f405aa0561051704cd0484043b03f203a8035e031502cb0282023901ef01a50169012c00f000b40078003c0000)))) else (if page < 19 then (if page < 17 then (0x710147c08d5e07903081680b31e030816c07c03b010007c01d7c04001f40e206b02e00ef7605f01f808003e81e80e806102b00ee000fa06102d814007c03b010007c02d18030815406e02000f8067811abc0f205a02c80663c05e01f00ec04001f00e805a000e106f03601a00c004f0260121c407f027810007f03d015c04001f0074780fe06101f008003e01a0075f010007f03e81b00b803be203041700b005001038810006082741337f04001fc0fa07903b01540760388003f81f40f20760388194076038d5c0e10688138099c407c83841820990205f810007f039817807db00b704f8274133c4078838418209f0207101e20e106082bc0815c03e01d80c005e0260100074032011005c7007803b0100074032011005c7007803b0100074028011005f1023c07f02d808003e019e20304170081018f102f011807c02000f20610100064011bb00b405602a74007001a80cc0640306ec06d03581a9b601e607902f81640337ec15c02ec6e0c00206ae0660132fc02b00597e0150028d5c0ce0276db07001836d83680b5970180040c680ae0176860640122fd02b015002c0146d907003680c005ad600ce0660138099c407e02000fe07d03c81b00b0038e205fc07c03001780b40520118003f81e80c205702300f806e019f9078830417c0bc05c02bc0810007f03d01840ae05001f00dc040019e046af08c01840b403701000640117c04001fc0fa06102a80f0077c409404600b00300148080032008e200c005e029010007c03200bbc02000fe07d03c8160070037e204a023005802080a4032011e204001c20c104e81030010005802080f006e01f00c80523c06102b80f806e02000f806a3005802a80dc04001f00cf0235781680ac054bc02000fe07903a0160070037,0x143b142513d91375131e129e122111ca117e111a10a9102b0fc70f700f260ee90e780e080dc90d7f0d350cf90caf0c650bdb0b770b130abc0a7f0a0109cf09830951090508e008bb08960871084c0827080207dd07b80793076e072f06f006b1064005dc056c0509048c041903b5034402e0027c021801ce015e00fa00a300640000) else (if page < 18 then (0x35783681ac0d403f81840be054f305e02e015a099042f4037681fc0de064027da011007803801b0050018009d00dda55409601f40cc03b01800b404801100355408f82a007603801800b4052026008eb10e205f82f80fc04001fc0fa066030f101fc08003f81e80ce03001780b78817e09703f810007f03e81ac06002f0157102fa12801f00c005e02d0148047ab07102500c806002b814409204001f40f406a033012008003e01800bc052011e202000fe07d035817806002f0134001fc0fa06102a814009203b0106af07001800b405602a55409402a0070030014809804801100570235787102fc12808c02a010007f03080c005202000c8047c81e20e806702ec1700b705782a41440920484001fc0fa06102f01540a003b010554088014009e03001680a4040011aa81c409604600b003c01800b404001900880230015c0ac0540100062011cd05d828013e09d04a7903b81a80d006783341920af04f824809d1001800bc05a020008802c0117c0b704f82741340990477903c41d00cd05d82e016e0ad05482881257e8ba20f106683241760b80510248058028e046af039f6a381f903c419a0bb05b82bc15a0a20494780bc04f01f008003e016008f102820fe05702000fe04f01f00c005e011f1074039419a0bb05c02b41520a20497903c41c80cf06682ec15a0a90517603841a00cd06502b413b7e02000f1074034019a0c005c02b814407f039018009c04101800bc04402000900465011805b82a00ee03801b80c005202000c8046bc14409f049023c109c0c1c807203501980c974015c0980170062020f207883a019a0be05d82dc15e0ad051024a8205d02a80f007003201276a03901a80cc06402d01580a96004001fc0c20570248080023c40bf047810007f030816c07c02000fd8010006102e0154092020008f0207981680ac054b002000c205e02b8124040011e046af08c01840b40370148080032011d6205a02b0152d303b81bc0d0067833417c0bb051027c12407d030817409d7e01e20e806682ec1700a204900b00517c09602000fa06b01e00ec06002dbe04a01f808003f81f40e4070035019809804901e00ec07003701800bc052011ee06f03701a00cf06682f81760a204f827412404ee203000fe07a03081680a004101800bc05a0220100078038012008d7028813c09203f81840be0540176b103f81840be054ba00a204f024803de20ec06482ec1700ad0548288125c08d5e07f02f815009fe20c905b82bc1520a4be03f010007f03e81d009a03b8e01f409a03c0100074028011,0x1d161cb01c671c1b1bb91b1f1a9f1a1f19ae192318b217b0173f16cf16831603154214ab143b13c8132e12d8128f120511a1114b10c11034100f0ff70f870f230e980e1b0dab0d550c460bae0b650b190ada0a4209eb0985092108a3083f0800079c071c06ea062905a905380438039402bb024b020c01cd015d011100c800640000) else (0x70235785801c008003e81680a802000e805f8817e08f02000fe05b01f008003f74814409e04e00780397004001f40e206e02680c002355025011c038819c07803b01b80c005202000e8046fc0fe04001fc0fa06e03001680a804e01f00ec06e01e0096c032417009904b0217f81f80f207803841a80cf066830013a0990496f02ec16e09f04d026411dbb42f80f2078038010007d03d01c00d406601e0077811abc2f80e004001fc0fa05a02b00eefc11e05b82000fe07a02780f806e02000f8047b51abc0fa071036819b901800be05a02b015009c01e00970833c1760af04f8277a01abc2fc07f03e81900a804f02080ef811abc2c008003f81f40c205e02800800331802c00e0040019009f003681a80c804c016007001a00a00274003901680ac054009002800c0048f01fc09e03e01b808003e019008dfa2d383c01500a203800a388080030812408201900b0047b5169c14405a02b015376071023008002d012408202000c8047b501680ac054011c700fa05b01d808003a019e203f018008003e815408202000ed540e2047807c02000f8064022009e7c6ede2030015007502080c005202000c8046f808003e81e80d206501e4600aa04901c0080032011ec05d82c015a0aa054f1028207702080a4040019008fc83cc1e20c904cfc83cc1e20e1064f101e60dc05c028013a09900e57e07982f81760ad050027c13a086e203f01e40c005702a014409c04901fc0fa0610200070023f808003e81b00c205e02d8140076020be01fc0fa06c0308134077f40f406c02680f004a02000e8047d017007c03b016808003a00c005fa02e00f807803b017808003a00c005f6a35781a80cc064e203c81e20e805c02bc1520a20490243c41ca0bb05782b7c41920b805682a41331c03e813407803b010007c03a011f207083601760b805b828813e0990497101e40f105782b414408caa811002800c005e0290100044014004e2050410007d02680f004001d008f101e20cf05782b411d1c03e813407802000e8064023c4077033c1600af055027ee8028813809200e6b10e205f82f80fc04001fc0fa06102b015007d7e07f03c41760b705782b410007f03e80f8076037013f101e40f107202bc15a0a40517101e20ee05782b414c02ef107602ec15e0ad0526870be03f019808003f81f40e805f02b015007803b,0x1aa71a1a19a9195d18f918521793174a16b3165d15b61536149e145213e3139a131a128d124311c7115410e3108a10260fda0f5a0f1b0ec40e530de00dc80d4a0cf30c9c0c530bef0bb30b770b130aa009e10964090d089e082f07b3077406f606ba067106000583052c04ac043b03f1038d033602f7025d01ab014700f000a70000))) else (if page < 20 then (0x74035787101f80a803f81f40d406102b00c005e02901000640233008003f81e80c205701f00dc05202000c8046aa07100f403e01e00bc04001f00c8044013c403f815c04c02000c8050011c407e03c01700b005782b4153c08d5e1c407001fc0fa06102d015805202000c80478807f03e81840b602a010007ff010007d03d0154078038019009003bc407f03f01e40e005602a014409c03f81f409c03001780b405002000c80475883800c1c408c80c005a024010007403200caa81c403d00f807802d010007c032011004d540148044014009e203f015c09e04001fc0fa070026012406002f014808003e01900a00465003701800bc05a02900c8047f81f80f90600288023f20f307403841718d03880fc07802e00e2031008eaf0b883f81f80f303f81f40e203b01bdc0100071037019c092030008f030b803cc0fe07d038819809203b01800478187102f817007f03e41e60e104001f40e206603200c3c01800ac05401c0080031008f101fc0c0056028813c09c04902000fe07d02000b0040011e202000fe07d036018406002d01000740230007f03d01840bc057028012407c0370107101e40cd05c02c015a0a9051026412555038813b06c02e013203e01e00c004001f00e8047601920b805b8280132087aaa0c0054028812404001455506002b814409202000bb880fe07e03c81e00e106002e014409804902000fe07d038013408002000c8047880f006001fc0fa07603801bc0b6040018808003e019aa817f02f00f807002000f806402c01100470235781fc0be05400ff0235787100fe07d03b815004001d00c8023811abc38808003f81f40bc0540100074032008e046af0e205fc0fa0540100074032008e046af03f81840be054aa81c408f046007c02000f8064028011e203f81c007f03e81c40c205c028013c041740aa81c408f03f814409e04902000fe07a02b8080032011e004001f40f4071030815407802000c8047800fe07d03d01840ae03e01b808003a019e046af0e203f01c007f03e818409202000c8047880f2070833014409f04e824812155022005002680c004001f00c804401155038803c00f8074032011004eb10e204781fc09e04001fc0f4054010007c01dfc0fc078038419e0c004e81c009804000f63406682ec05c02c0147f02000fe07a02b80f8070037019009803e016e201fc0f405b01e00a804001f00cd5507903c01800a204901c0081fc0fa071032814009203b0187d03d016c07c03c01d80a804001d00cd5400c8044014009aa811805b827c12e08401c0080032014008801aaa07101f808003e81e80aa02000e8064023d00dda07d036819805b55025011e08802dc13c071032814007c03801b80c005202000f8046f808003f81f40e807103580f2e80288130018c680ec05d80b8058028,0x1fcf1f011e6a1ddd1d791d151c6e1c0a1b8d1a9a1a751a0419771938185217ee17a5176917031683161f159214de147b13bc133112a712291182112c10d3107a0f7a0ec80e3b0def0d620cc80c480bfc0b7c0af10a3009a6091c088208110791072b0691060705bb052404b3044d03eb036f03300296020901bd00e2007e004c0000) else (if page < 21 then (0xe203c81e20cf06082bc1520920487102fc0f207883801820a904001fc0fa07903000e0058020008f101e40f106082b415209c04902438817e07c03c81c00c1058027813a09804001fc0f407903a018007002e0160083880f2078833c17c0b005782b4125c40bf038015009e04e02000fe07d030017c050020e203e01c00ae04e026010007d03d01e40ec06002f813807002e0100078032011e203c81e20ee06082bc15a09f0497101f00e0056027013008003e81e80f2076030017c09c038016008003c019008f102fc0f807003041500a104c02000fe07d03c818007002801000475785f81f00e004c02000fe07a03c81d00c003e01c00dc04001f00cf102fe0f804f02000fe07a03c81d00e006d03201800a804c01e00e005802000f8074031c407903c01820b1057027812408003f81f40e0030014007b8817f03f81d80e006903201800ba0540260120070028010007c038019e106d82ec14009d04cf903841ba0d805c02dc14009d04c824b1a071015c0ac04f027012407a01f00c0040011e203c80fe07d0388180040011ed41c40bf047810007f03d01c80d4066032015004001fc681c40be04b82580c105882000fa07103580f8060029e046af0e205f82f808003f81f40dc06c03076a06082c40fe07d03881bc0db8d01820b101700b3880a804001fc0fa07703600e00600290100064023c4076038419a0c10568274059fc0fc07c03c01820be05e02e015a0a90207101fc0fc07c03c81e00c105c027c13a090e203c81c209f04e8243f81f80f807803041760af0548103880f907901fc0fa020008dd2051027013001c00c67830417c0b705782a8153c407f03f01e40e0057028813809804901fc0fa07102800b804001cd600ce051027812407f030817fc819e0be05e02ec16e0b005782b414409d0495d00e203f814409e04e02480fe07d0308083f81f40f407103080f806e02f010007c032011fe07d03881940a003b01800a6e9028813c09800f0062aa071023c03e01e008003e01d00c8044011c407f02000fe07d037015c04001900a0023f010007d03d015407802000e805001955038808103f817806002f016808003e019008f100fe07d03081780aa03c01c0090041c407e02000fe07d03a015406202d010006402c008aa81c407f027810007f03d01840ae030016808003e011e203f813c08003f81e80c2057010007c032011e805d00e203f81500a204f026012407f03e81c80c205a01800b404001f00c8047a017443880fc05402600fe07d03080c005a02000c8046aa07101f808003f81f40e805501800b404001f00c80471a02b814409e04e02480f403e01d80c005a020008f101f80f207803801500a204e02600fe07d038018406002d0100047a01bb43880fe07e02000fe07d01800bc05b0007d03d019407803001680aa020f906f033c17c0bc05d82e016e0b2054828814009f04e824806fc407903c01c00a8051027013007f03e81c00c203001680a404001d008d540e2026010007f03d015c06002d0100074032011fc04001f40f406502a80f007003201680678809c04001fc0c205b0100074032008e046af0e2038013c08003f81f40c205a02b00c404001f008f1010007f03e81840b6038010007c032008e203f01e40f007002a014409c04c01fc0fa07003080a0040011e806ed2aa07102fa0a804001fc0fa03001780a4023c407f03f01e40f0054028813c09803f81f40e006101800bc040011,0x26fc268b25bf254e244e23dd2338223821c720c71fee1f131df91d3a1c541c0b1b8e1af41a9019dc1928189b183517f6175116ed166315d8158e151e14c7147b1425134c12e6124f11c2112c10ca107e0ff10f660ee90e4f0dd10d2c0c780be00ade0a2a097608cf07f607690706062d054704a00416039802d7024c018000d90000) else (0x8801bc06002f013808002200c00471027412808c044010007a03801bc0cc06002f81740b005702a013809804101f00f00600270110080032015008f6a0e205f828209204001fc0fa07603901c00c005d02a013006002000f8048023da838808003f81f40e006f03381800be05d02a013809804101c00c0040011e205f82f80f204001fc0fa07603a01980c806002a00e0060020008f101f00f206002400fe07803a01bc0da06a030017c0b405402000f0070020e046af0e203c81c20de04f8264125c407901fc0fa07903000c0040011d5e1c409d04d825c0f203d01c80e006f03681a80c005f02d015809c03e01e00e006002d0128070030011e407003681a80cc06402600b0045b68d5e0e106c82640ac054b701c00de06602700ec05a02be203e01e40f0060027010007d03d01e40ec0700200080032011bf01c4054027012407d01800b4040019008eb00e203c41d00c005c024809804001600a3e01800a804f02000fe07903a01540800370100064023c406002a013c09204001fc0f405f02a010005002000c80478817f06002a013c07f03c81c00d206403001740a804c024010005002000e0066fc0f8078830015209e04e82000fe07a03c81d009804001f00dc05802000cf102fc0f2078830015209e04e81fc0fa079032018008002f0160080032011ae01800be05d02a0130039c408003c81e20be05782a7880f206081fc0fa0600180080023c407883b01c00dc06082740c004c01600638817f07883801820a804e81fc0ec07003681a40c806002e81580a804c02400e005802000c8047880e006082b815009e04e01fc0fa06001800b4040011e203c81e20e006082a41300920480180058018e203c81e20c105682a41300920487102fe0f207883801820a904802000fe07d03c81c00c00380160080033c407903c41dc0c105782a4124090,0x152814b7134f124d1158107f0f8c0f190ea80d580ce90c900c2c0b600ad30a46099508d607d606e305f00599054204d104460312026001c8015700710000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1374 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8417 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank) i else 0x100000000000000000000000000000000000000008000000000000001808100021100
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8418 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8418 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8418 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8418 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8418 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8418 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8418 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8418 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8418 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8418 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8418 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8418 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8418 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8418 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8418 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8418 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8418 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8418 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8418 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8418 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8418 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 30, refAt (1344+i.val)<8418 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1374) : refAt i<8418 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_11 : i<704
  · by_cases he0_5 : i<320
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
        · by_cases he3_4 : i<256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
        · have h := seedPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · by_cases he6_7 : i<448
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
      · by_cases he8_9 : i<576
        · have h := seedPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · by_cases he9_10 : i<640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
  · by_cases he11_16 : i<1024
    · by_cases he11_13 : i<832
      · by_cases he11_12 : i<768
        · have h := seedPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
        · have h := seedPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
      · by_cases he13_14 : i<896
        · have h := seedPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
        · by_cases he14_15 : i<960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
    · by_cases he16_19 : i<1216
      · by_cases he16_17 : i<1088
        · have h := seedPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
        · by_cases he17_18 : i<1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
      · by_cases he19_20 : i<1280
        · have h := seedPg19 ⟨i-1216,by omega⟩
          rw [show 1216+(i-1216)=i by omega] at h
          exact h
        · by_cases he20_21 : i<1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8418, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1374) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8418, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1374
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4782848011e151e0047828a8011e02b6004782888011e016a0047843f8011e0982004781458011e008e013d8210804f6084a013d8416804f60572013d81e3804f60a7e013d8174804f60a0e013d827f804f60a16013d827d804f61376013d85578222a008f05150023c056c008f05110023c02d4008f04c10023c0a2c008f07490023c0a54008f04f50023c2914008f0aad0023c1474008f08c70023c2a3c008f0a5d0023c097c008f02a10023c10a4008f05170023c144c008f01390023c011c027b041f009ec1074027b0469009ec11bc027b051b009ec04f403e700b700f9c19f403e700bb00f9c030c03e700c700f9c032403e701f301a3c185c068f05d901a3c1844068f044101a3c1c54068f026f01a3c09f4068f067101a3c225c068f031701a3c162c068f094501a3c14dc068f052701a3c0d1c07d3021101f4c2abc07d302d501f4c19cc05b90347828a80d1e0a220347805a80d1e05420347828b80d1e0a26034781a380fa61212033e818bc21fc062f0517018bc144c062f050b018bc20cc062f0507018bc140c062f04ff018bc20ac062f04fb018bc20dc062f020f018bc078c062f0613018bc06d41115027d822d809f60812027d843f809f60a2e027d828a809f60a26027d8421809f6124a027d82b4809f60a16027d83a8809f60a0e027d8041809f60a06027d826f809f609fe027d8133809f609f6027d8445809f61306027d8108809f6039e027d80db812e203e7051500f9c144403e700b500f9c10a403e700b700f9c032403e700c700f9c030c03e700c100f9c02fc03e700bd00f9c19f403e7015b00f9c1d2403e7029500f9c13d403e704c100f9c147403e708c700f9c0a8403e705ab00f9c145c03e7051300f9c09f403e7045900f9c116c03e7059f00f9c19ec03e7073500f9c0fe403e703e900f9c259403e7044700f9c1ee403e704df00f9c09cc03e703eb00f9c162c03e7094500f9c14dc03e7052700f9c0fdc03e7021100f9c292403e7031700f9c0c1c03e701db00f9c07cc0dbd03f7828b80fde0a2603f7819c80fde068e03f7810780fde03b603f780f981b7a07e7051701f9c144c07e704ff01f9c20ac07e7083501f9c083c07e701db01f9c07cc0dbd03eb843f80fae0a2e03eb828980fae0a1603eb841980fae0a0e03eb828180fae09fe03eb841580fae09f603eb841a80fae041e03eb83d080fae036a088a81f4c231c07d3051501f4c144407d300b501f4c145c07d3051301f4c03ec07d309bb01f4c013407d3084501f4c142c07d304df01f4c251407d3050701f4c09cc07d3052701f4c140c07d304ff01f4c20ac07d3083501f4c083c07d301f301f4c076c0dbd027d833e809f60a2a027d8288809f6016a027d80ad809f609ea027d8260809f60e92027d8150809f60852027d81f4809f604fa03eb833c80fae08ca03eb837380fae09be03eb822180fae07f60964813ec146c04fb0515013ec056c04fb0511013ec02d404fb0429013ec21fc04fb0843013ec249404fb08ab013ec142c04fb0443013ec111c04fb07b9013ec141c04fb0867013ec137c04fb0503013ec102c04fb04ff013ec15a404fb0567013ec13ec04fb0aa5013ec15ec04fb090d013ec222c04fb027d04d240fa60cfa03e9828a80fa60a2203e9805a80fa602b603e9827a80fa6098203e983a480fa6118e03e9815080fa6085203e9843f80fa60a2e03e9828980fa601f603e9852d80fa6137603e984a880fa6108a03e9833880fa6112e03e9823280fa60a1603e9841980fa6128a03e9826f80fa60a0e03e9829380fa6007603e9828180fa60c4203e9827f80fa6105603e9824a80fa6106e03e9810780fa603de0a3a809ec2914027b0aad009ec1474027b025f009ec2a3c027b0515009ec056c027b0511009ec02d4027b04c1009ec04e4027b0047009ec11a4027b051b009ec11bc027b041d009ec107c027b028b009ec1d24027b08c7009ec189c027b050d009ec1424027b0a5d009ec0a84027b087f009ec16ac027b0517009ec144c027b03cd009ec20b4027b02b9009ec0adc027b0369009ec0f1c027b053f009ec141c027b04ff009ec142c027b04fb009ec26ec027b0539009ec0d4c027b04f9009ec2924027b0aaf009ec14a4027b090d009ec0ba4027b013b009ec200c027b0441009ec283c027b07f7009ec0e4c027b00a7009ec0294027b059f009ec2424027b0925009ec1a1c074d013b843f804ee0572013b828e804ee118e013b8313804ee0a1a013b8284804ee0a7e013b827f804ee09f6013b8486804ee105a013b8283804ee0a16013b82c5804ee0a2a013b8288804ee016a013b80ad804ee09ea013b81df804ee0e92013b814a804ee0982013b8150804ee0852013b8221804ee0c0e013b84c8804ee10ce013b8030804ee04e6013b8230804ee0c52013b822c804ee08b6013b833d804ee0e6a013b81d3804ee06f6013b80f98243a0273028b009cc1474027308c7009cc189c0273050d009cc142402730515009cc1444027300b5009cc10a40273087f009cc145c02730165009cc05cc02730163009cc1e74027306b5009cc20b4027302b9009cc0f1c027304ff009cc141c027304fb009cc142c027309bb009cc0d4c02730a49009cc2abc0273090d009cc0ba40273094b009cc0ff4027307f704014011e0a2a004782888011e016a004780ad8011e09ea004782608011e0e92004785228011e155a0047828e8011e151e0047852e8011e04be004781508011e08520047814f8011e0b56004783298011e1106004783a28011e0cf2004782218011e15620047805b8011e0cfa0047805c8011e0176004780608011e018e004780648011e156a004785598011e0892004782258011e0fda0047822a8011e0a92004781fb8011e156e004784b28011e0c2e004783088011e15720047809e8011e008a00478023804e609be01398041804e60ea20139809d804e6027203e983c780fa607e603e983e780fa60e9a0718809ec0984027b0a93009ec04f407d307bd01f4c1d4407d303e901f5c0fac1575) (ReplayFast.packedGroup 3 0x51b007fc144401ff0513007fc027401ff0149007fc051c01ff00a1007fc231c01ff0a5d007fc097c01ff0515007fc056c01ff00b5007fc10a401ff0517007fc03fc027b017f009ec04e4027b00fb009ec26ec027b0845009ec142c027b0833009ec2514027b0507009ec149c027b0503009ec20b4027b04ff009ec02dc027b00bf009ec030c027b013d01a3c083c068f01f301a3c11bc068f0a5b01a3c225c068f083701a3c07bc14ed01f38285807ce0a0e01f38281807ce09fe01f3828a807ce085201f3814f807ce10fe01f3828b807ce0a2601f38329807ce110601f384c4807ce107201f38462820da027b082b009ec007c0c79004785228011e155a0047828e8011e118e004783138011e0a1a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13d81e6804f6105a013d8283804f60a16013d82c5804f61006013d84be804f60086013d8031804f60166013d80b3804f609be013d8232804f60c52013d83f6804f608de013d84a0804f60fc2013d81c9804f61106013d83ae804f606f6013d81dd804f60f0e031e807fc2a3c01ff06ab007fc291401ff0aad007fc147401ff0047007fc11ac01ff) (ReplayFast.packedGroup 0 0x13d828e804f6118e013d828a804f602b6013d8288804f6016a013d8214804f6053e))))
def a0 : List (Nat × Nat) := [(35,0xe205f81e408003f81f40ec06002a00c0040011), (127,0x1c40bf03c810007f03e81800be054018008003e011), (156,0xe205f41f00f2060024010007f03e81e00c005f02a00e0060020), (157,0xe801c40bf05f01f00f1060027c13808003f81f40f0076032016c0800380180090040019), (158,0x3a007102fc0f806002000fe07d03c01c00de06602b0150080038018009804001f), (249,0xe806ed35707102f80f207882bc12408003f81f40e8066), (318,0x1da8e801c409d037812407a03901c00de06a032018009c03e01e009c03c018), (395,0x6ae0e203b814c09202700b805801e), (505,0x18d03880f107702a805c028)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f701c9402de0a2a00b78416802de0a0e00b78285802de0a3a00b78463802de100600b78021802de0a1e00b780ad802de0a2200b7805a802de085200b78289802de08be00b78232802de0e8600b7826f802de132e00b78073802de016600b78174802de0d6e00b7818f802de0fde00b78553802de08fe00b780ea802de04c6064a8023c2914008f0aad0023c1474008f08c70023c2a3c008f0a5d0023c1454008f015b0023c1444008f00b50023c10a4008f05130023c011c016f046b005bc0284016f0147005bc0524016f009d005bc03fc016f0139005bc1aa4016f04eb005bc0a54016f02b1005bc02dc025f00c90097c05cc025f03070097c107c025f046f0097c04bc061f08030187c2494061f045f0187c1194061f06e70187c111409bd012f80b9804be0186012f805e804be148a012f8556804be0a3a012f828d804be14ba012f812f804be0a2a012f8288804be016a012f8150804be0852012f843f804be0a2e012f8289804be0a16012f8283804be0a06012f827f804be09f6012f8445804be0422012f81f4804be0f72012f8486804be1492012f81f0804be1086012f8338804be112e012f809780c3e1056030f82c680c3e1066030f80f7829da060f01730183c0324060f00c10183c1474060f051b0183c231c060f06270183c097c060f05150183c056c060f05110183c02d4060f04290183c0a7c060f087f0183c145c060f07450183c194c060f08830183c0a4c060f045f0183c0fac060f058b0183c200c060f09250183c2514060f05370183c2624060f075d0183c1114060f09410183c1f84060f05270183c137c060f02730183c0fdc060f04ff0183c140c060f05070183c14ac060f03390183c2924060f030f0183c0c1c067f01f7049e40ce60a3a0339846380ce60c4e0339828680ce60a120339828280ce60a020339827e80ce6067e033984bd80ce60f0e033881fbc20dc07ef083501fbc07dc127903eb814f80fae0a2a03eb80b980fae110603eb806080fae0a3a03eb828d80fae04be03eb80ad80fae085203eb843f80fae0a1603eb841c80fae0a0e03eb828180fae09fe03eb827d80fae111603eb81a380fae0eba03eb848680fae149203eb81f080fae108603eb83f680fae128203eb83f080fae106e03eb83c3820d2068f050b01a3c141c068f050301a3c13fc068f029f01a3c1454068f017301a3c220c068f083901a3c10a4068f065301a3c0a4c068f00c101a3c146c068f015b01a3c1444068f00b501a3c0a84068f087f01a3c145c068f084501a3c22ac068f094501a3c2624068f028f01a3c2504068f07e101a3c149c068f083701a3c20d4068f098101a3c07cc068f08bd01a3c2304106502b1854780ac60d5202b1852280ac6155a02b1828e80ac6118e02b1831380ac60a1a02b1828480ac614ba02b1812f80ac60a2a02b180ad80ac60a2202b1805a80ac6085202b1843f80ac6079a02b1841680ac6056e02b181b480ac6078e02b1829f80ac606a602b1828380ac609fe02b1852480ac60a1602b1827d80ac6121a02b1840180ac60a7202b1807380ac609f202b1829480ac602fe02b184db80ac6132202b1800380ac6131e02b1813980ac607e602b180068249a02ff082d00bfc141c02ff050b00bfc147402ff08c700bfc143c02ff087f00bfc145c02ff051300bfc0ba402ff06b700bfc2a9c12350139807f804e6148a01398556804e60a3a01398023804e608d60139828d804e60a2201398289804e6013a013980a4804e6028e01398050804e6118e01398547804e614ba0139812f804e60a2a013980ad804e6016a01398214804e60516013980bf804e6027202b181a380ac6016e02b1806480ac6056203eb820f80fae08de03eb81f580fde100603f7852b80fde124a03f7822380fde08c204de81f5c032407d700bd01f5c19f407d70a4501f5c2ab407d7051d01f5c146c07d7025f01f5c145407d7015b01f5c144407d700b501f5c10a407d7087f01f5c142c07d7050701f5c140c07d704ff01f5c13ec07d7088b01f5c0fa407d7044301f5c111c07d707b901f5c219c07d704df01f5c243407d7046101f5c2924108503e9828580fa60a0e03e9828180fa609fe03e9827d80fa6018603e9833e80fa6148a03e9855680fa60a3a03e9846380fa614ba03e9812f80fa60a2a03e9828880fa6016a03e9815080fa6085203e9843f80fa60a2e03e9828980fa6108a03e9845580fa6128a03e9829b80fa60ce203e9844b80fa60a4e03e9852480fa6105603e9841b80fa6121a03e9846280fa6122a08388158c03040563067d0158c14740563051b0158c231c056305150158c056c056305110158c02d4056302a10158c10a40563029f0158c21fc056305170158c144c056306530158c220c056307450158c110c056308030158c21140563050b0158c20e4056309450158c2624056305070158c149c056305030158c07cc056304ff0158c20ac056308370158c19c4056308c10158c18a4056309750158c20cc0563028f0158c2504056307e10158c22f405610347828e80d1e118e0347831380d1e0a1a0347828480d1e0a2a034780ad80d1e0a220347805a80d1e08520347843f80d1e105a0347815c80d1e078e0347829f80d1e06a60347828380d1e09fe0347852480d1e0a160347827d80d1e121a034782c580d1e155e0347840180d1e14ae034783ae80d1e05d20347823780d1e132203478230818a201ff0a45007fc2ab401ff051d007fc011c01ff046b007fc146c01ff0511007fc144c01ff009d007fc052401ff0147007fc028401ff00a3007fc231c01ff0a8f007fc297401ff0515007fc056c01ff00b5007fc10a401ff0517007fc09ac01ff00ff01a3c13ac068f013d01a3c02dc068f00bf01a3c030c068f096901a3c25f4068f06af01a3c1344068f080301a3c2534068f084501a3c0974068f001901a3c007c068f001b01a3c0fec068f00af01a3c142c068f083301a3c2514068f056501a3c141c068f052701a3c1f5c068f050301a3c13fc068f082b01a3c244c106d) (ReplayFast.packedGroup 3 0x31f0158c06b40f5101398149804e608a60139822a804e60e6a03f68097c1454025f05110097c02d4025f07290097c1db4025f025d0097c007c025f03bf0097c244c074d0121828a8048602b60121828880486016a01218090804be082a012f82cc804be04e6012f8033804be00ca012f81f9804be04e2012f8471804be11ea012f803e804be0cce08f6807fc145401ff0043007fc0a5401ff082d007fc141c01ff050b007fc162c01ff051d007fc231c01ff0627007fc143401ff0509007fc14fc01ff015b007fc144401ff00b5007fc10a401ff0513007fc09bc01ff009f007fc1fbc01ff007b007fc02cc01ff04df007fc09cc01ff0083007fc0fcc01ff03a7007fc104401ff0055007fc241401ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x58b005bc189c016f050d005bc1424016f053f005bc13fc016f015b005bc1444016f00b5005bc10a4016f05ab005bc145c016f00b70072c249401cb00ff0072c048401cb03930072c124c01cb012f0072c018c01cb00ab0072c02cc01cb00a50072c137c01cb002d0072c09cc01cb02e90072c04e401cb07430072c0394056300e70158c0eec0563) (ReplayFast.packedGroup 1 0x16f0515005bc20b4016f0507005bc142c016f051d005bc231c016f0803005bc010c016f0295005bc26ec016f))))
def a1 : List (Nat × Nat) := [(35,0x7102fc0f204001fc0fa06002a00c0040011), (91,0x1d00aa81c40be03e01e20e106001fc0fa07803b01d00de06602b0150080038018008003e011), (151,0x38811e07c03c41800ad03f81e00bc040010007c034011), (156,0x17e02500f105d82a80da06501c00c0058026), (191,0xe203e01e40e1060027c12407802b0150080018), (419,0x76a35707102820f204902000fe07d03a01c80e006a03301680ac05401c00c004c011), (507,0x17e01e20ec05d82a8058028)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x698038801a607ee006981c9801a604e20069802b801a60cba00698481801a60c060069842880e9a00ab0a45002ac0ba400ab03fd002ac147400ab08c7002ac20b400ab0507002ac142c00ab0887002ac0efc00ab02b7002ac0da400ab087f002ac189c00ab050d002ac142400ab053f002ac13fc00ab04fb002ac14e400ab04f9002ac14a400ab03cf002ac146c00ab0515002ac144400ab00b5002ac10a400ab05ab002ac015400d308030034c110400d307f70034c012c00d300770034c029c00d309110034c029400d303bb0034c01ec00d303930034c004c00d3006904f5401ee10fe007b828b801ee0a26007b8288801ee118a007b81d3801ee00a6007b81bd801ee0916007b845e801ee047a08cc8034c162c00d309890034c105400d300130034c249400d30069036b4015607fa00558416801560a0e00558285801560b160055828e801560a2a005580ad801560a220055805a801560852005582d5801560886005584a5801561322005580258015600f2005583af8015600820055820e8015608de0055847b80156124a005581c98015600da005581d380156036a09128020c0594008305470020c1d0c008304550020c11841249001185228004603460011815b800460c6e001181b48004610fe0011828e80046118e00118313800460a1a00118284800460a7e0011827f8004609f60011829c8004609f20011829480046105a00118283800460a160011828a8004602b60011828880046016a00118214800460b56001184dd80046098a0011800880106006600418055801060b3e0041828a801060a220041805a801060b5600418019801060852004185228010603460041815b801060c6e004181b48010610fe0041828e80106118e00418313801060a1a00418284801060a7e0041827f8010609f60041829c8010609f200418294801060156004180528010604de0041814a80106105a00418283801060a16004182c580106079e0041828d801060546004180ad801060c860041828b801060a260041805b80106083e0041820e801060536004180ae8010608de0041847d80106124a004181df8010608ca0041809880106044a004181d38010601fe00418107801061522004181c9801060c5e004181bd801060e660041804180106063e0041802a8010600ee0041803d8010600fa00418020802b6092a00ad84d8802b60bce00ad84f3802b605d200ad835b802b60e6200ad823f802b6052200ad8243802b60dba00ad825681e02015705170055c1454015700ab0056c02b4024308c30090c13440243072b0090c0efc024300af0090c09740243001f0090c1ab4024303a70090c1f5c0243091301c9402de0a2200b78019802de052a00b78522802de10fe00b78289802de04de00b7805b8048607260121807f8048604ee0121809b804860c66012181df8048606f601218112804860916012180fb804860c36062c807fc2414074d00b78416802de0a0e00b78285802de148a00b7828e802de056e00b781b4802de10fe00b78463802de0c4e00b78286802de0a1200b7829f802de09fe00b7827d802de0a7200b7827c802de0a5200b7805b803fe124a00ff8147803fe0a2200ff8019803fe0b1600ff81e7803fe0a3600ff828a803fe016a00ff8214803fe053e00ff8321803fe0b5600ff828b803fe0a2600ff813a803fe082a00ff8041803fe04ce00ff8057803fe007600ff8020803fe0d0200ff818f803fe00f600ff82a8803fe092a00ff8395803fe04c200ff800f803fe07da00ff8356803fe074e00ff82f3803fe07fe00ff8107803fe152200ff83c0803fe05d200ff835b803fe090e00ff80ea803fe0efe00ff8250803fe14c206fa8041c2624010702950041c09ac010705150041c056c010705110041c02d40107064f0041c16640107007b0041c09cc01070083007fc23dc01ff005501f9402de04de00b7814a802de148a00b7828a802de02b600b78288802de016a00b78214802de0b5600b7828b802de0a2600b7822f802de08ca00b78098802de074e00b78107802de152200b78482802de06f600b781c9802de0c5e00b7802a802de081a00b782cc802de0e6600b7818f802de04ce00b78020802de02d600b782a8802de092a00b78301802de0e8600b78130802de07fe00b78144802de05d200b780ea81bea00230a450008c1474002308c70008c068c0023082d0008c141c0023050b0008c26ec002302b70008c18dc002303690008c21fc002306270008c1434002305090008c14fc002304ff0008c13ec002305390008c13e4002305290008c0a8c002305150008c056c002305110008c02d4002304290008c145c002305130008c200c002300430008c02dc0023041d0008c057c0023015d0008c11bc002300e50008c2494002304590008c116c002301350008c0e9c0023020f0008c2a440023037b0008c1cd4002300630008c01f4002307290008c04bc002306ad0008c0e4c0023001103964039608ca00e58231803960f9604de805bc2914016f02b7005bc0da4016f087f005bc1474016f08c7005bc189c016f050d005bc1424016f053f005bc13fc016f04fb005bc14e4016f04f9005bc14a4016f03cf005bc146c016f0515005bc10a4016f0517005bc144c016f00b70072c116401cb01330072c116c01cb01350072c0efc01cb03a70072c083c01cb0a910072c039401ff0393007fc07bc14ed00e581bd803960a2a00e58416803960a0e00e58285803960a3a00e5846380396100600e5802180396137600e58287803960a2200e5805a803960b5600e582898039611ea00e58206803960fde00e5839480396109600e582be8039604c600e583568039605d200e5835b8039604c200e5820180396154e00e583258039603aa031e805bc1454016f082d005bc141c016f050b005bc1474016f08c7005bc200c016f0043005bc26ec016f058b005bc1444016f00b5005bc10a4016f00b70072c059c01cb016b0072c1ca401cb012f0072c1ab401cb03930072c004401cb09890072c104c0e59) (ReplayFast.packedGroup 3 0x8380ae8020e00fa008381c98020e010600ab8052802ae04c600ab8055802b6074e00ad80da8244a015703930055c144c015705170055c08440157051d0055c231c015706270055c1434015705090055c14fc015704ff0055c21fc015707410055c1d6c0157025d0055c263c015705e70055c1b840157072f0055c135c0157037b0055c0fdc015701dd0055c122c015701f7030d4020e04de0083802c8020e0c7603a6803ec004c0e5900698288801a607fa00698025801a60ebe00698139801a602ca00698030801a60a3a00698463801a60c4e00698286801a60a120069829f801a609fe0069828a801a602b60069805a801a60852006982d5801a60a2e006982a3801a60e8600698136801a60526))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x61831b8018606d20061843f801860a3a00618463801860c4e00618286801860a120061829f8018609fe0061827d801860a720061827c801860a520061828a8018602b60061828880186016a00618214801860b5600618221801861296006184c880186009600618030801e600f2008380448020e0152008381398020e0ebe008380348020e083a) (ReplayFast.packedGroup 1 0x18607fa006180be80186051600618289801860a2e0061810880186148a006180d180186056e))))
def a2 : List (Nat × Nat) := [(8,0x1c40bf03c81e20e106002040fe07d03c01d80a8038018008003e011), (32,0x76a35784740fa07a03a01980b803c01c00c8056014), (42,0xe203c81e20c004f826012407f03e81e00ec06602f8150080038018008003a011), (48,0xe203c81e20cf060027c10207f03e81e00ec06702f816c0700300100074032011), (52,0x2aa071023a0f807883000fe07d03c01d00ce05c02000e006002b0100074032011), (61,0xe203e01e40f106783341800ad04901e0080027), (62,0x9601b0078030016809003a011), (114,0xf406f03581780b805b01f00f007601a), (127,0x3880f807883b81800ad05301e008002e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5070027c142c009f01870027c097c009f05150027c1444009f00b50027c011c009f031f0027c2924009f088b0027c26ec009f09470027c00b41379004780c28011e0a2a004782148011e136a004784278263a00230a450008c2ab40023051d0008c231c002306270008c1434002305090008c143c00230a8f0008c2974002305150008c056c002305110008c02d4002304290008c21fc002305170008c144c002300470008c068c002306370008c0f340023082d0008c0f3c002302b70008c0da4002303c70008c14fc002305070008c13fc0023050b0008c13ec002305390008c13e4002305290008c0054002300110027c028c009f017b0027c0284009f01470027c0524009f08030027c013c00c3090d0030c039c00c3003f0030c018400c702e90031c1adc00c700830031c2a9c00c7088b0031c272400c707ef0031c1a5400c704df0031c014400c700630054c059c015307bf0054c107c015302730054c24740153071b0054c1d0c015304670054c004c015301390554401860a22006180a48018610060061828a80186007e006180738018602b60061805a801860852006184dc801861296006184c880186131e006181fa81f02009f082d0027c141c009f050b0027c1474009f08c70027c1444009f01490027c200c009f02870027c144c009f00a30027c18dc009f00150027c189c009f050d0027c1424009f053f0027c13fc009f04fb0027c0a8c009f050f0027c097c009f05150027c02d4009f02a10027c21fc009f0a490027c222c009f00430027c1fbc009f00b30027c137c009f02730027c013c00c302e90030c1adc00c30aa70030c11fc00c301d50030c192c00c30a610030c06e400c305dd0030c1b5400c3021d036c4013e00c6004f82898013e0a22004f80508013e02f6004f828e8013e118e004f83138013e0a1a004f82848013e0a7e004f827f8013e10fe004f828b8013e00c2004f81c98013e009e00a98138802a603ee00a98242802a60f1a00a981fb802a60ca200a98121812a2009f00630027c013c015305130054c1444015308b701bd401e6009e007982d5801e60a26007982a6801e60e26007983b4801e604da00798003801e613f6007981da801e606f60079844280e9a00c302b70030c18dc00c303690030c21fc00c3051d0030c231c00c306270030c143400c305090030c14fc00c304ff0030c13ec00c305390030c13e400c305290030c0a8c00c305150030c144400c300b50030c145c00c305130030c27a400c30a2b0030c1f7400c303a70030c0dec00c3020f0548400560a3a00158463800560c4e00158286800560a120015829f8005609fe0015827d80056105a00158283800560a160015828a800560a220015805a8005610fe001582898005604f60015820b80056084a0015821180056013600158174800560106001581bd800561116001584dd8005600aa001584868005609aa0015800a801860026006181dd80186153e006181c98018603c209ca802ac145c00ab0513002ac075400ab07d5002ac298c00ab00550030c08bc00c3022d024f4015603aa0055823f801560a2e0055824a8015610fe00558289801560d8e0055853080156034e0055837d80156037e04b48008c29140023051d0008c231c002306270008c1434002305090008c068c0023053f0008c13fc002306370008c0a8c0023025f0008c14540023015b0008c1444002300b50008c145c002305130008c004400ab0353002ac084400ab0a49002ac015400c304c50030c020c00c30061003cc04cc00f30135003cc0efc00f303a7003cc06d400f30a91003cc244c00f30aa101c940186148a0061804180186052a0061843f801860a3a00618463801860c4e00618286801860a120061829f8018609fe0061827d8018604be0061852480186121a00618289801860a2e0061810880186056e006181b4801860a720061827c801860a5200618416801860a0e00618285801860a2a00618214801860a2200618030801e6006200798054801e604de0079803c802b608de00ad8492802b6026200ad81d3802b601fe00ad8548802b615420392803cc0ff400f30a45003cc0adc00f30369003cc21fc00f3051d003cc231c00f30627003cc143400f30509003cc14fc00f304ff003cc13ec00f30539003cc13e400f30529003cc145400f30429003cc01e4015b00ab0056c02b4072500a98288802a6006200a981fe802a60a2a00a9805a802a60b5600a98052802a613f200a98054802de109e098e8056c0a54015b082d0056c141c015b050b0056c2914015b051d0056c1454015b015b0056c10a4015b026f0056c03fc015b01310056c04dc015b09250056c0efc015b04550056c01ec015b092b01dd402ae07fa00ab82d5802ae0a2a00ab82a3802ae0a9600ab8427802ae131e0712803cc20b400f30507003cc142c00f3058b003cc147400f303cf003cc146c00f30515003cc10a400f305ab003cc262400f30013003cc01e40157055103964020e105a008382838020e0a160083828e8020e118e0083843f8020e0a2e008382898020e05d20083835b8020e155e0083848d8020e045e063e803cc20b400f30507003cc142c00f3051d003cc105400f3040d003cc249400f3037b003cc04c400f30a9101d340186105a00618283801860a160061828e80186118e0061828a8018602b60061828880186016a00618214801860b56006180bf801861006006181fe8018601ce0061801f801861296006184c88018601ca006180208018608de0924802ac21fc00ab0637002ac291400ab051d002ac231c00ab0627002ac143400ab0509002ac068c00ab053f002ac13fc00ab04fb002ac097c00ab0a49002ac243400ab0513002ac145c00ab0211002ac20b400ab0507002ac142c00ab02a3002ac145400ab0511002ac02d400ab05ab002ac0a2c00ab0887002ac2abc00ab03bf002ac0ba400ab03fd002ac015400c30061003cc200c00f30441003cc1fdc00f300a7003cc164c00f300a5003cc0e9c00f30057003cc2a4406f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x15815c80056056e001581b480056078e0015829f800560a0e0015800a8013e09fe004f82858013e09f6004f829c8013e09f2004f82948013e009e006381748018e0d6e006380418018e1116006384dd8018e00c2006384868018e0b8a0063801d8018e0fa606ac8030c145400c305110030c02d400c305170030c125400c3047f0030c075400c30a630030c018400c702830031c193c00c7049f0031c099c00c70233037d4018603aa0061823f801860a1e0061840180186154e006183f78018604c6064a8027c2914009f02b70027c0ae4009f03690027c21fc009f051d0027c231c009f06270027c1434009f05090027c14fc009f04ff0027c13ec009f05390027c13e4009f05290027c20b4009f) (ReplayFast.packedGroup 2 0x8c2a3c002305150008c144400230011000ac064c002b00150027c068c0fbd0015800880056030e001580c280056148a00158556800560a3a00158463800560c4e00158286800560a12001585478005614ba0015828a800560a220015805a8005608520015843f800560a26001581e680056105a))))
def a3 : List (Nat × Nat) := [(8,0x1c407901fc0fa06002a00c0040011), (35,0x1c08d5e5540e205fc0fa0540100074032011), (42,0x1c407903841700a904e8264124018), (48,0x1c08d5e1c408f03c81c20b804f027413209203f815004001f), (60,0x155038811f07c03c418007a03c01d008003e01e00e004001f00c8058028011), (65,0x3880f8079038418009f04901e0080018), (85,0x155038807401e00e004802000e806402c011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5170017c068c005f00b50017c1794005f015b0017c11c4005f01730017c1d14005f08ad0017c101c005f026d0017c0a7c005f06530017c0a4c005f08830017c064c005f00c10017c02fc005f00bb0017c2524005f067d0017c10c4005f042f0017c10b4005f042b0017c0a04005f051d0017c231c005f02a10017c21fc005f06430017c144c005f03e10017c1bcc005f096b0017c0cac005f03d30017c142c005f04950017c141c005f05030017c13fc005f04fb0017c14e4005f002f0024c187c0093048d0024c11fc009304870024c1dfc009304ab0024c0124009709690025c222c009701c7046a401260a1600498283801260a060049827f801261066004981108012609ba0049845c820aa005f051d0017c231c005f042b0017c1454005f01a30017c10b4005f096b0017c142c005f029f0017c11c4005f08830017c0f4c005f05370017c10a4005f06530017c0a4c005f015b0017c1d14005f043b0017c1444005f04210017c02d4005f05130017c0994005f094f0017c175c005f080d0017c20a4005f00a30017c0e0c005f02290017c1d24005f029503164005600220015821880056148a00158556800560a3a00158463800560c4e00158286800560a12001585478005614ba0015812f800560a2a0015828880056016a001582148005610fe001581e6800560572001581b480056078e0015829f8005609fe0015827d800560a720015827c800560a52001580178005608020015800a80126030a004980c180126030e004983af801261362004981a9801261492004984868012601e2004983ac801260e1e004980078180a005f04310017c2914005f02b90017c0da4005f087f0017c1474005f08c70017c189c005f050d0017c1424005f053f0017c13fc005f04fb0017c14e4005f04f90017c14a4005f04710017c0a04005f05150017c056c005f05110017c02d4005f04290017c16ac005f05170017c144c005f02e90017c1adc005f00830017c222c005f001d0017c2434005f00f10017c1a5c005f04050017c1f94005f003b0017c0a8c005f00510017c0224005f00b10017c0594005f076d0017c137c005f07430017c0efc005f02730017c0a4c005f02250017c00bc009305470024c108c0093037b0024c0fdc0093062d0024c091c1435002f8149800be04e6002f828e800be118e002f8313800be0a1a002f8284800be0a7e002f827f800be0a2e002f8289800be0a22002f8136800be00e2002f81c9800be07ee002f8097800be1206002f8207800be02fa002f81d3800be0d5a077a800ec145c003b0513000ec11fc003b01d5000ec298c003b049f000ec06e4003b022d032540056086200158522800560572001581b48005610fe0015828e80056118e00158313800560a1a00158284800560a7e0015827f8005609f60015829c8005609f20015829480056079a00158238800560a2a001580ad800560a220015805a8005608520015828b800560a260015820080056002a001d84868007601e2001d80278007606a6001d81088007600c6001d813380076015e001d801e80076131e001d800e800be04c6002f8017801260dfe004983018012604ba00498007801260e1e0049802481c72003b098f000ec1444003b0425000ec2914003b02b9000ec1454003b015b000ec02d4003b0429000ec21fc003b0517000ec144c003b00ab000ec1c4c003b005f000ec012c003b0087000ec0e4c003b0881000ec1c3c003b03bb000ec003c003b08c5000ec180c003b03a7000ec00740c09006380788018e0802006382888018e084a006382188018e0572006381b48018e10fe0063828e8018e118e006383138018e0a1a006382848018e0a7e0063827f8018e09f60063829c8018e09f2006382948018e105a006382838018e0a16006382388018e0a2a006380ad8018e016a006382148018e0b56006383f18018e01620063826f8018e00d20040802fc145400bf0511002fc004c00bf0413002fc1c3c00bf0929002fc012c00bf075f03014013e0a22004f82128013e005a004f803c800e613420a30800ac1004002b0511000ac1094002b0265000ac10c4002b0a45000ac0ae4002b0369000ac21fc002b051d000ac231c002b0627000ac1434002b0509000ac14fc002b04ff000ac13ec002b0539000ac13e4002b0529000ac0f34002b0471000ac0a04002b025f000ac1454002b015b000ac02d4002b0429000ac16ac002b0517000ac144c002b0a49000ac222c002b002d000ac01e4002b09b1000ac251c002b0957000ac01dc002b0087000ac029c002b054b000ac0efc002b0225000ac1924002b0015001cc0a8c0073086d001cc0a14007300390027c0eec009f004f002fc1dbc00bf06af002fc02bc00bf001f002fc1ab400bf03a7002fc1f5c00bf08c501c94013e0546004f82888013e005a004f82128013e0572004f828a8013e016a004f82d58013e02fa004f80bd8013e009e005f80528017e00f60392801cc058c00730039002fc100400bf0471002fc03bc00bf09a3002fc1d0c00bf00cd03e14013e0a2e004f828a8013e0a26004f82888013e081a004f82098013e06f6004f83f98013e0d5a004f80578013e0e3e004f81d38013e041e0a90800ac2914002b03cd000ac1444002b0515000ac02d4002b087f000ac0ae4002b051d000ac231c002b0627000ac1434002b0509000ac14fc002b04ff000ac13ec002b025f000ac2924002b088b000ac10a4002b015b000ac10c4002b0369000ac14e4002b04f9000ac14a4002b0425000ac00b4002b0401000ac11c4002b0079000ac255c002b03bf000ac0894002b05ab000ac26c4002b054b000ac09b4002b0163000ac021c002b005f000ac10bc002b03e7000ac0a84002b029f000ac145c002b0745000ac194c002b0883000ac2874002b0289000ac0a4c002b03bb000ac0e4c002b0903000ac1e1c002b08bb000ac06b4002b007b000ac0e9c002b037b000ac086c002b06eb000ac1974002b067b000ac19d4002b0811000ac2254002b08eb000ac08640a41) (ReplayFast.packedGroup 3 0x4b84c48012e124a004b816a8012e0ce2004b848180b72003b0513000ec12340039004982d5801260a2200498210801260a2a00498214801260a2e004980d180126016a004982f28012602b6004982388012602e6004983a280126115a0049820380126053e004983298012608aa0049821e80126087600498441801260326004980648012601820049805d8012601720049821880126085a00498215801260a26004981328012610120049849f801260bae0049838b80126101a004983af801260146004980028012609820049827a801260e9e00498080801260f9a004982ab801260e9a004980388012600ea0049838c8012607e204de8017c16ac005f05110017c1084005f05150017c10a4005f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2f10025c13ec009704ff0025c140c009705070025c142c0097004b0027c1134009f01470027c19ec009f07490027c1304009f02dd0027c2aac009f08c5016a4012e10fe004b84c18012e09f6004b827f8012e0a06004b82838012e0a16004b82c58012e0526004b80d18012e0a3a004b828a8012e0a22004b805a8012e0542004b828b8012e0a26) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4550025c19f4009701a30025c1444009704210025c14740097051b0025c14540097015b0025c02d4009702a10025c10a40097087f0025c145c009705130025c260c0097) (ReplayFast.packedGroup 0 0x25c09b40097))))))
def a4 : List (Nat × Nat) := [(10,0x1c407901fc0fa06002000c0040011), (14,0x7101e40e106a0274132092), (23,0x3880f807003000fe07d03c01c00c005502080c0040011), (28,0xaa81c408f00f807802000f8074032011), (36,0xe203000fe07d03801800aa0410180080032011), (37,0x38817e09d04d825c0f807903c413007f03e81e00e407003681800b405602701300820300128070030011), (47,0x5540e201e80b803e01e00b404a02000e8064028011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68f0027c109c009f02a10027c09ac009f05d90027c03ec009f08e50027c142c009f08330027c141c009f05030027c13fc009f004f0028c29f400a3058d0028c29d400a30a770028c023c1055004f828a8013e0a22004f805a8013e02b6004f80ce8013e028a004f83a48013e052a004f82608013e0b62004f82898013e0022004f813c8013e09b6004f83478013e04be004f80468013e0126004f84158013e15020a74800ac1454002b015b000ac0674002b0511000ac0514002b00b5000ac1304002b004b000ac0a84002b05b1000ac144c002b0011000ac09e4002b04db000ac2914002b029f000ac145c002b0491000ac1224002b0213000ac1bbc002b0865000ac09a4002b064d000ac074c002b0793000ac0054009f05d90027c03ec11c9004b81508012e0b62004b82898012e0022004b813c8012e0a22004b826d8012e148a004b814f8012e0a2e004b82488012e0912004b81098012e0dde004b83478012e028a004b82138012e033a004b82368012e14ba004b812f8012e0a2a004b80ad8012e016a004b82148012e10fe004b82d58012e005e004b80c28012e0332004b80cd8012e0c82004b832d8012e0f56004b83298012e1106004b81488012e0096004f8027801461506005180288018e0c0e006381fe8018e11ca006382a78018e0a160063841c8018e00ba006382838018e113200638281813fa00a309ed0028c143400a305090028c141400a3087f0028c145c00a305130028c243400a303230028c0c0c00a3030b0028c13ec00a3008f0028c22bc0a89004f80c88013e0b56004f828a8013e00de004f80398013e09be004f82a78013e07f6004f82228013e07fa004f81938166a0097025f0025c2974009700110025c16c4009705130025c09e4009705110025c136c009704890025c21940097002f0025c109c009701990025c1f440097019d0025c0514009706410025c14540097019b0025c1eac0097029f0025c11b4009708830025c10a40097015b0025c25040097004b0027c194c009f065b0027c0644009f02a10027c2914009f05170027c1244009f02130027c1bbc009f00b50027c09a4009f064d0027c0d5c009f02ad0027c166c009f04450027c137c009f006f0027c2a0c1515004b80c78012e04ca004b82888012e028a004b82138012e0a2a004b805a8012e0b56004b81358012e005a004b83628012e014a004b81348012e00b60a648017c0994005f02a10017c16c4005f05130017c0044005f02790017c1444005f04db0017c2914005f029f0017c145c005f04910017c1224005f02130017c1bbc005f08650017c1a3c005f01450017c109c005f019d0017c097c005f05150017c056c005f00b50017c1d24005f04c10017c13d4005f02950017c00bc009706c50025c09ac0097004b0027c29f4009f0a6f0027c29b4009f0a710027c023c14e5004b81328012e04be004b82d88012e0a26004b80088012e04f2004b82888012e09b6004b83628012e04d6004b828a8012e016a004b80ad8012e033a004b80a28012e0e92004b814a8012e09ea004b82608012e0d1e004b82138012e148a004b80468012e0126004b85398012e15020a6c8017c0994005f05b10017c144c005f00110017c09e4005f05110017c136c005f09ed0017c1434005f05090017c1414005f05010017c0a84005f0a450017c0a7c005f05170017c1244005f04890017c084c005f06ef0017c2194005f068f0017c109c005f019d0017c11b4005f05150017c056c005f00b50017c21fc005f064d0017c0054005f0a6b0017c222c005f002f0025c29f400970a790025c023c0a81002f80ce800be0a22002f80a2800be0a2a002f805a800be02b6002f827a800be0b62002f8289800be0022002f813c800be09b6002f81aa800be0d1e002f8213800be148a002f812f800be011a002f8049800be0686002f853f829b2002b05b1000ac144c002b0011000ac09e4002b0511000ac136c002b0427000ac0674002b046d000ac2914002b0515000ac056c002b050b000ac141c002b0503000ac13fc002b00150017c29f4005f0a790017c023c106900158285800560a0e0015828180056033a0015828880056028a0015828a80056016a001580ad8005609ea00158419800560b62001582898005600220015813c8005609b60015834780056084e001585228005604be00158046800560126001584158005614fe0a6c8008c297400230a450008c097c002305150008c056c002305110008c02d4002302a10008c0a7c002305170008c144c00230a8f0008c2ab400230011000ac0a04002b0471000ac0054005f04210017c068c005f067d0017c2524005f05e50017c02fc005f01730017c064c005f08830017c00bc009700490025c013c009709690025c012c00a303310028c0be400a303db0028c25c407ad004f828e8013e118e004f83138013e0a1a004f82848013e0a0a004f82808013e09fa004f843f8013e009e005184868014612f6005185218014609f60051831f8014609fe00518557801460a06005182858141a009f0a490027c00740585004b852e8012e151e004b80088012e002a004b80248012e148a004b85568012e005e004b82d58012e0a22004b82108012e0a2a004b82148012e0a2e004b80d18012e016a004b82f28012e02b6004b82388012e02e6004b83a28012e115a004b81368012e053e004b83298012e08aa004b81498012e1106004b80c98012e0192004b80638012e018a004b805f8012e1292004b833e8012e0a3a004b82178012e0a36004b82168012e0856004b81408012e118e004b83138012e0a1a004b82848012e0a0a004b82808012e0542004b843f8012e0a26004b84b48012e0096004f800e8013e121a004f827d8013e09fe004f82818013e0a0e004f82858013e0b16004f80268013e0a86004f84818013e0a8a004f83388013e0cf609248026c068c009b05150026c056c009b05110026c02d4009b02a10026c10a4009b00710026c2624009b04df0026c051c009b06190026c01340981) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x513000ac0044002b0279000ac1444002b04db000ac27b4002b050d000ac1424002b0505000ac0a84002b0a45000ac0a7c002b0517000ac1244002b0489000ac084c002b06ef000ac2194002b068f000ac0514002b0427000ac0674002b0515000ac056c002b00b5000ac21fc002b04c1000ac13d4002b00150027c013c00d300630034c29f400d300690038c073400e3088b0038c0d5400e30a750038c0cf400e304fb0038c023c00e30a7702a2401a60a2200698213801a6033a006982d8801a60a2600698008801a604f20069826d801a614fa0069828a801a6016a006980ad801a6028a006983a4801a6052a006984f6801a60a1a00698284801a60a0a00698347801a6148a0069843f801a613060069815f801a614da00698167801a609f600698047801a614e205448031c145400c705110031c02d400c7015b0031c067400c701450031c1d2400c702950031c130400c705b10031c144c00c700110031c09e400c704db0031c1a3c00c7025f0031c023400c700930031c014400c701cd0031c0d0c00c70a81053a4014600220051804980146011a0051828a801460a220051805a8014602b6005180ce80146028a005183a480146052a005182d8801460a260051813c8014609b60051834780146084e005185228014604be0051816c8014615020a6c8027c0674009f05110027c0514009f05150027c02d4009f015b0027c13d4009f04c10027c16c4009f05130027c0044009f02790027c136c009f) (ReplayFast.packedGroup 0 0x2b004b000ac16c4002b))))
def a5 : List (Nat × Nat) := [(8,0xe203c80fe07d03000c0040011), (10,0xe205f81e40c103f81f40f206002a0100040011), (23,0xe205f81e40c103f81f40f20600200080032011), (37,0xe203c818207f03e81e40c00540200080032011), (38,0x74037687102fc13a09b01fc0fa06d02080b404a01f), (40,0x7102fc0f2078830414209803f81f40f20600168080030011), (49,0xe205f81e40f1060828413807f03e81e40c002d0100078030011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b70034c246c00d304b90034c08bc00d3022d0034c070c093d0045828a8011602b6004581a0801160d2e00448031c21fc00c705170031c144c00c706570031c076c00c709230031c1b7c00c7023b0031c079c09510045828a801160a220045805a80116073e004581a080116044a0045802580112009f087f0027c145c009f05130027c0b8c009f02d70027c0894009f061d0027c195c009f01db0027c15d4009f06df0027c079c0951001780498005e011a0017828a8005e0a220017805a8005e02b6001780ce8005e028a001783a48005e052a0017827a8005e0982001783478005e08da0017813c8005e0542001782148005e053e0017843f8005e0a2e001782898005e002e004f81078013e0422004f84e18013e073e004f81b88013e0682004f84f48013e044a004f82ec8013e005a004f807d8013e008a004f851382272002f00170027c024c009f008d0027c09d4009f05150027c056c009f019d0027c1444009f01450027c02d4009f04c10027c0a2c009f07490027c0a54009f04f50027c11b4009f02790027c2914009f025f0027c145c009f05130027c013c00c70a490031c018c00d308d70034c0dd400d301b50034c243c00d304e10034c082c00d3020303704018e105a006382838018e0a2a006382148018e053e00638031801a607fa00698516801a600a200698299801a6044a00448031c145c00c705130031c0c6400c703110031c06d400c701db02704014604ca0051828880146084e00518236801460a2a005181fe801460b0a0051844e801460af2005180a681fda009f05110027c0514009f05150027c02d4009f04c10027c1a3c009f004f0028c2a741535004f82888013e028a004f828a8013e016a004f827a8013e009e0051811580146044a0051854880e7a009f02650027c1454009f05110027c02d4009f01450027c1d24009f02950027c13d4009f04c10027c109c009f00450027c013c00a3002d0028c012c00a304010028c03740b75004f843f8013e0a2e004f82898013e0682004f81a68013e0c3a004f832b8013e03b6004f82ba8013e0dbe004f80f3812a2009702a10025c1764009700fb044e40116105a004582838011610fe0045828b801160a2600458286801160a6600458284801160a7e004581f9801161056004580f3801160c3a0045832b801160aea04a88017c1a3c005f05110017c0514005f019d0017c09e4005f02a10017c0a7c005f087f0017c145c005f05150017c144c005f09ed0017c1bcc005f03c10017c1434005f05090017c14fc005f04ff0017c012c005f002f0022c083c008b01ff0022c0804008b02090022c0e84008b008d0022c023c008b03910022c0ddc008b061b01fb400be005e0045802280e42009705110025c0514009704270025c06740097046d0025c1454009704290025c0a7c009701990025c066c009707d10025c1904009706530025c220c009703b10025c0a44009702930025c0edc0097022903664011607860045828c80116105a00458283801160a16004582c5801160a6e0045813c801160a2a004580ad801160a220045805a8011605420045843f801160a2e004582898011609ea004581de8011614ee004581d0801160d0e0045833d80116011e004582d18011606ee00458147801160f1a00458242801160ca204a88017c0234005f00930017c0e84005f0a9101bb400560a22001580a280056084e001580ce8005600220015813c80056148a0015828a8005602b6001581508005608520015814f800560b560015828b800560a26001582d8800560912001582488005609b6001584328005604260015837780056002a002f8430800be005e004580228012e0096004f853e8013e009e005183c98014600ee005184f8801460fd60051802e8014602f206408027c0674009f05110027c0514009f05150027c02d4009f015b0027c109c009f08610027c13d4009f04c10027c1a3c009f00110027c09e4009f026b0027c1a5c009f0a750027c0c94009f030b0027c023c009f0a7701894012e0a2a004b82888012e016a004b80ad8012e033a004b80a28012e084e004b84308012e0e92004b814a8012e0982004b82d88012e0a26004b80088012e04f2004b826d8012e0d1e004b812f8012e011a004b80498012e00a2004b80318012e039a004b834b8012e14ea004b854080c4a008b05150022c0674008b05110022c0514008b04270022c0054008b08610022c00bc008b02a10022c16c4008b05130022c0044008b02790022c136c008b0a450022c0a7c008b05170022c1244008b04890022c084c008b06ef0022c2194008b068f0022c11b4008b025f0022c056c008b064d0022c074c008b00510022c2a1c008b0a790022c023c14d900158150800560b62001582898005600220015813c800560a220015826d80056148a0015814f800560a2e0015824880056091200158109800560dde00158432800560d1e001580a280056084e001580ce8005608da0015852e8005604be0015828a8005602b60015805a800560852001582d58005600960015800a80116031e004580c8801160332004580cd801160fa200458320801160f56004583298011611060045814880116128200458144801160526004580278011600d200458038801160f260045803a8011600ee0045802d8011600ba00458052801160a9e004583b380116008a007982d3801e609be00798091801e608c2057a803bc130c066d00758543801d614f6007580e680cf200e3068f0038c144400e304270038c21fc00e305170038c144c00e3026b0038c29a400e303230038c0c2c00e308c502c4401a603220069812f801a610fe006982d5801a60a2a00698046801a6012600698037801a600e60069826f801a60a9e00698022801a606260069849180c0a009f05b10027c144c009f02790027c1444009f04db0027c1224009f025f0027c21fc009f05170027c074c009f0a8d0027c0bac009f02ed0027c0234009f00930027c08a4009f02d90027c0b24009f06db0027c091c11bd) (ReplayFast.packedGroup 3 0x17841d8005e0d1e0017813c8005e10fe0017828b8005e0a260017813a8005e011a001780498005e002e0045826680116009e004581078011604220045816b8011606e2004582a280116008a0075802a801d609f6090c8027c0a2c009f083b0027c1404009f02790027c097c009f087f0027c144c009f004f003ac0b1c00eb08d7003ac20d400eb0375003ac150400eb04ff003ac14fc00eb0509003ac143400eb0069003ac222c00eb01cf003ac06dc00eb01b50361401a60a2a006980ad801a60a220069805a801a610fe00698025801a605020069834b801a6003a090c8027c144c009f04cd0027c0a2c009f087f0027c145c009f004f0034c015400d300630034c0c4400d300450034c073c00d3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f50022c1304008b04270022c11b4008b04290022c0a7c008b05ab0022c2a5c008b0a950022c220c008b011f0022c1124008b016f0022c05e4008b08210022c160c008b00a50022c196c008b00dd0022c0fec008b04470022c00b412c90017828a8005e0a220017805a8005e02b6001780ce8005e028a001783a48005e052a0017827a8005e0982) (ReplayFast.packedGroup 1 0x22c0044008b05150022c1444008b00b50022c056c008b019d0022c0514008b07490022c0204008b007f0022c0054008b0a450022c2974008b002f0022c005c008b))))
def a6 : List (Nat × Nat) := [(10,0x3880f206081fc0fa0790300100040011), (11,0x38817e07903c41c20c003f81f40f204001880b4040011), (23,0x1c407c03c81c00c003f81f40f20700300100062011), (34,0xe205f81e40f1054827813a07f03e81e40c00400178080032011), (37,0xd6217e04001fc0f405f02a00f806e01f), (40,0x1ac438809c04001f40f205f02a008003a019), (49,0x7101e40f107702f81700b005782a4124090), (52,0xd625d00e205f81e40e104c824810007f03e817c04001f), (56,0x38817f07c03c81e20e005f02e013808003f81e80f207403801b40c806002a013008003c016008003e018), (59,0x7003041500a103000a003c018)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f8011801be011e006f841a801be09fe006f829f801be0a12006f8286801be00a2006f8163801be099a006f848d801be133e03348028c20d400a304ff0028c14fc00a305090028c143400a305150028c10a400a3019b0028c056c00a3019d0028c144400a301450028c109c00a301990028c190400a309410028c0a7c00a3046d0028c220c00a307ab0028c1f4400a308610028c061400a3065b0028c227400a3094b0028c0c0400a30a49054c40116033a0045828880116028a0045821380116002e004580cc801160c82004581488011608da0045840080116050a0045814f801160a2a004580cd801161106004583e88011610c2004580c380116148a0045852e8011600220045800a80116005e004583478011604f20045812f8011602b60045843f801160a26004581388011609160045849180116008a00518028801be073a006f816b801be035207728028c144c00a3048b0028c09c400a3083b0028c140400a3087f0028c145c00a300230028c023400a30a9f0028c014400df091b0037c260c00df02df0037c232c05c10051828980146091600518138801461076005182808014605420051843f801460a2e005184cf8014606960051844580146119603488022c21fc008b025f0022c0674008b05110022c0514008b04270022c005c008b01990022c1904008b02910022c1a3c008b05130022c122c008b09230022c2914008b0a5d0022c0044008b00150022c00bc008b02790022c11b4008b05150022c10a4008b029f0022c066c008b06530022c0a4c008b07b10022c0a54008b08830022c1eac008b08610022c0644008b01870022c0614008b015b0022c02d4008b05ab0022c196c008b00450028c023400a3006f0028c01cc00a302b50028c0e9400a3057f0028c153c00a304450028c0ff40b350045828980116091600458138801160a2a004580ad801160a220045805a8011608520045828b80116153e0045844e8011612960045842580116088a0045826f8011604e60045849e8011606760045852480c22002f0a45000bc2974002f0011000bc0054002f002f000bc1a3c002f0511000bc0514002f019d000bc09e4002f0515000bc056c002f00b5000bc145c002f0513000bc1304002f04f5000bc0a2c002f00170022c011400a30051003fc01d400ff008f003fc020400ff0211003fc022400ff007f016b402260a260089828b8022604220089843f80226091a008980e780226036e0089848d8022609720089811780226045a008980e18127a010305170040c144c010300690040c083c010305150040c056c010302a10040c21fc010300810044c0a040113007f0044c0074011309d10044c02a401130a770044c1a5c0699007f8171801fe14ee02cc8034c20ec00d305450034c20ac00d302d70034c0d0400d304fb0034c14fc00d30069003fc14340a1100758145801d6107600758280801d610fe0075828b801d60a260075841a801d60a8200758266801d6058e0075827f801d60a7e00758284801d60a1a00758034801d6111600758108801d6039e007580db801d612360075825c801d6045e00758116801d60386049e8028c005c00a3019d0028c144400a301450028c145400a300b50028c056c00a304f50028c130400a3068f0028c109c00a3046d0028c09e400a30a450028c097c00a3029f0028c145c00a305130028c01d400a3008f0028c022400a302110028c292400a300a70028c01fc00a300a90028c0144015700dd0055c1fac015701790400402a6063200a9853b80c22014f068f0053c0a7c014f087f0053c270c014f082b0053c0c44014f053f0053c262c014f00510053c14340a110089828880226028a0089828a80226016a0089827a80226098200898347802260a2e0089828980226153a0089803c80226041e0081828a802060a220081805a8020600fe0081802580206069a0081853b80cea00ff082d003fc141c00ff050d003fc14cc00ff0509003fc29dc00ff053f003fc13fc106d00798415801e606820079829f801e60096007982868142200eb068f003ac067400eb046d003ac291400eb025f003ac145400eb015b003ac0a7c00eb087f003ac20d400eb09c5003ac13fc00eb053f003ac142400eb050d003ac01d400f30a49003cc0c0400f3098b0028401d60d1e00758288801d6153a0a9a8022c0044008b00150022c2914008b0a5d0022c00bc008b00170022c1454008b05110022c02d4008b015b0022c0674008b01450022c1d24008b02950022c1a3c008b02790022c0a84008b087f0022c145c008b05130022c122c008b004f0022c01d4008b020f0022c0844008b038d0022c2744008b0045003cc015405990075800a801d6002200758522801d614ba00758017801d6002e0075813c801d60a2a00758288801d6016a007580ad801d6033a007580a2801d60e920075814a801d6009e0075841b801d609fe0075829f801d60a1200758286801d6107600758280801d60a8600758289801d6091600758260801d6051600758347801d604be0075843f801d60a2e00758031801d6071a00758022801d6130600758034801d61116007580e7801d6036e0075848d801d6097200758117801d6045a007580e18127a008b00150022c0044008b0a450022c2974008b002f0022c005c008b02790022c1454008b05110022c02d4008b015b0022c0674008b01450022c1d24008b02950022c013c008b08370022c13fc008b053f0022c1424008b050d0022c0acc008b068f0022c0d8c008b087f0022c20ec008b05010022c150c008b05390022c13e4008b05290022c1304008b025f0022c0a7c008b0045003ac292400eb0309003ac262c00a1004580088011604f2004585228011614ba0045800a80116005e0045828a801160a220045805a8011602b6004580ce80116028a004583a480116052a0045802780116002e004583478011605420045843f80116008a09d08027c21fc009f05170027c144c009f078d0027c1214009f06510027c12a4009f02430027c08f40f61) (ReplayFast.packedGroup 3 0x461002ec157c00bb044502bf4014605420051843f801460a2e0051828980146106a005181b880146058e005182668014609fe005181238014612360051829f8014606ea0051819a801460a120051801080146133e050c801bc0674006f0511001bc0514006f0427001bc0664006f0641001bc11b4006f0801001bc1454006f015b001bc02d4006f0429001bc16ac006f0051001bc016c006f005d001bc1604006f003702a7401be008a006f8288801be084e006f80ce801be08da006f800b801be0332006f8400801be050a006f828a801be028a006f8430801be030e006f8522801be14ba006f8008801be002a006f8017801be0d1e006f812f801be02b6006f8150801be10fe006f828b801be0a26))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x429000bc0a7c002f05ab000bc005c006f0187001bc0664006f019b001bc2184006f0801001bc1904006f07ab001bc194c006f0883001bc0a14006f0291001bc2504006f0293001bc1ec4006f0295001bc0114006f006f001bc00dc00a30051002ec024c00bb005b002ec160400bb03f9002ec1d9c00bb05a7002ec048c00bb057b002ec113c00bb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa45000bc2974002f0011000bc0054002f002f000bc1a3c002f0511000bc0514002f0427000bc0674002f046d000bc09e4002f025f000bc1454002f015b000bc02d4002f) (ReplayFast.packedGroup 0 0x2f))))))
def a7 : List (Nat × Nat) := [(11,0x3880f207881fc0fa0790300100040011), (39,0xe203c81e20ee07082c015a0a9), (52,0xe205f81e40e106002b813c09204001fc0fa05f02000b8040018), (58,0x7102fc0f2070830015009204001fc0fa05f02000a0040018), (60,0x17e06002b813c08003f81e80be05402000f806e02e), (68,0x7101e40e106f027c132092), (84,0x1c407903c41800be05802bc138092027010005801c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x158446800560a2a001580ad800560852001580d08005600ca0015850a8005601f2001580fd800560a2600158244800560b62001581468005610fe0015800a801160c9a004584868011609f60045827f801160a0600458283801160a1600458295801160a66004584b58011604420045834e801160db6004582b68011611f20045811f8011611a20045800480c82002b050d000ac0044002b00f9000ac0684002b028d000ac21fc002b0515000ac222c002b0a3d000ac13ec002b04ff000ac140c002b0507000ac142c002b052b000ac25ac002b0221000ac1a74002b06db000ac23e4002b023f000ac2344002b0009028f40046148a0011812f800460a2a0011828880046016a0011814f800460a2e001182898004614ba001180088005604f20015800a80116096e004582108011603460045804a8011601220045804b801160bca004580ac8011602e6004580c980116005e004580228011e0732004781c38011e075a00478245827da008b051d0022c231c008b06270022c1434008b05090022c1414008b05010022c19f4008b01a30022c1454008b05170022c12dc008b029f0022c21fc008b05130022c0114008f08350023c209c008f03730023c0e24008f04ff0023c2314008f020f0023c146c008f05030023c0df4008f0a770023c141c008f08830023c0dfc008f050b0023c11bc008f047104b04011605420045814f8011610fe0045828b801160a260045824580116008a004780238013e041e004f832b8013e0c8e00628023c144c008f048b0023c1474008f08c70023c189c008f05150023c1444008f00b50023c0a84008f087f0023c145c008f03af0023c20ac008f038f0023c146c008f05030023c1e34008f04850023c013c008f05070023c1944008f02950023c142c008f04a90023c1994008f0a570023c162c008f028f0023c08f4008f08bf0023c051c008f06290023c04640a550045828b801160a26004583798011607560045810782a42005f05150017c056c005f05110017c02d4005f02a10017c10a4005f029f0017c11b4005f01450017c1f44005f06410017c220c005f06530017c1d1c005f09410017c19e4005f04bd0017c04940af5001580088005604f20015852e80056148a0015843f800560a2e0015828980056002a002f801780116079a004580228011e06f6004780478011e0126004781d38011e0726004781078011e1242004780f18011e1232004783238011e120e0047807f8011e0c2a0047823a8011e03be0047823c812ea008b02b90022c09e4008b025f0022c21fc008b05170022c144c008b048b0022c00dc008b008d0022c0e9c008b020f0022c2a44008b09230022c092400c500378289800de091600378138800de0a3a00378463800de0c4e00378286800de0a120037829f800de09fe0037815c800de10fe0037828b800de072600378249800de0f1a00378242800de0ca200378254800de04860037811e800de07ee0037835e800de0f5e00378376800de03ca00378239812d2005f02790017c21fc005f05170017c144c005f05110017c16c4005f04890017c1244005f04db0017c2194005f02130017c0f84005f02bd0017c00bc006f0383001bc023c006f0093001bc134c006f0397001bc2484006f01e3001bc2464006f0647001bc241c006f0905001bc1854006f0475001bc077c006f0479025a400be0b62002f8289800be04f2002f8288800be09b6002f815e800be04be002f800b800be0756002f8046800be072e002f8542800be03a60a7a800bc144c002f0489000bc21fc002f0a81000bc09241245001580088005604f20015852e800560a2a001580ad800560a220015805a8005608520015814f800560b560015823680056033a0015821380056028a0015834780056002a001784168005e0a0e001782858005e002e002f81e4800be06ca002f828c800be0a4a002f8345800be005e003781bc800de13a600378047800de0126003781d1800de006e004580c7801160332004580cd8011610c200458320801160cde004583d5801160ca6004584418011612820045802d801161552004580528011608be00458230801160ece004582bf80116088a0802801bc145c006f01e3001bc144c006f020f001bc124c006f03c9001bc1464006f0525001bc1a2c006f0627001bc20b4006f0507001bc142c006f0515001bc056c006f0511001bc02d4006f087f001bc1d24006f04c1001bc13d4006f0295001bc14cc006f0a3b001bc243c006f031b001bc0d3c006f069704dd400be14ba002f800b800be002a002f81e4800be0a32002f8292800be0d16002f843f800be0d1e002f84ca800be148a002f8150800be053e002f8378800be0022002f8017800de105a00378283800de0a1600378288800de028a00378213800de033a00378236800de04f20037828a800de02b600378214800de0a2600378138800de09160037801b801160332004580cd8011610c2004583e880116100200458320801160f560045844180116076600458142801160522004584a0801160512004581dc80116044e0045836a801160dee004580e280116069e004580228011e05ca004780d481dca008b00470532400de0a2600378245800de14ba0037800b800de002a003781e4800de0a3200378292800de0d1600378522800de002200378017800de105a00378283800de0a1600378347800de0a22003780a2800de033a0037828a800de02b60037805a800de098200378145800de006e004581728011600aa00458557801160636004581a7801160d2e09ba801bc0054006f082d001bc141c006f0a5d001bc005c006f03c9001bc1464006f0525001bc1a2c006f0627001bc0674006f0511001bc0514006f0515001bc02d4006f015b001bc13d4006f0533001bc1304006f0749001bc2914006f0011001bc00bc006f050b001bc1a3c006f0427001bc11b4006f02a1001bc0a7c006f087f001bc0994006f0aa3001bc2704006f099d001bc00b4006f09bf001bc26ec006f0871001bc10040b75) (ReplayFast.packedGroup 3 0x7d70023c19fc008f07090023c1cfc008f00a50023c02140d610015828a8005602b6001580088005603420015828880056028a0015805a80056098200158446800560a1a00158284800560a0a001582808005609fa001580328005601f2001583a480056052a00158150800560d0e0015833d8005609ea0015834d800560d3e001580fd800560a2e00158248800560b6200158289800560912001582c3800560d1e001582368005608520015814f8005610fe001580a58005602a2001580a98005602ae001580bc800560fae0015833f8005609be001583db800560f56001583298005601da0015814980056002a004780228011e0c9a004780e68290a008b0a330022c074c12f5001581fd800560022))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15b0023c10a4008f01a10023c0194008f0a150023c1444008f01450023c02d4008f04c10023c03e4008f02a10023c19ec008f07490023c1a7c008f04270023c11b4008f025f0023c16ac008f04c70023c1f44008f08010023c1904008f04e70023c12f4008f00df0023c041c008f01610023c05ac008f016d0023c05bc008f01150023c044c008f) (ReplayFast.packedGroup 0 0x23c1454008f))))
def a8 : List (Nat × Nat) := [(8,0x7101e407f03e8180040011), (10,0x1c40bf05e41e40f106082a40fe07d03c815008003001780b4040011), (11,0x1c408083c81e20c105782a4124090), (23,0xe205f82f817804001fc0fa07903800e0058028), (27,0x3880f807903c41800b005481e008002c), (34,0x2e903041440a104f0078038018), (35,0x38817e0bc01fc0fa079038018406002f01680a0040011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f8076801fe03f2007f8284801fe0a0a007f8280801fe0a86007f8486801fe0392088a8039c03e400e702770039c1a3c00e705110039c051400e704270039c145400e700b50039c21fc00e705ab0039c058400e701690039c05b400e7016f0039c05e400e708010039c037c00e700d90039c041c00e7089d0039c143400e705090039c141400e705010039c13f400e7006f0039c13ec00e705410039c13fc00e700530039c140c00e7065d0039c029400e706770039c141c00e703f90039c245c00e7050b0039c14a400e709b30039c13e400e7069d0039c14f400e7053b0039c07340a61006f84c1801be039a088a8031c015400c700110031c145400c7015b0031c068400c705110031c051400c700b50031c130400c700f90031c0a8400c706870031c1a6c00c7069f0031c09dc00c700150031c0a5c00c705130031c122400c705b10031c1a3c00c704270031c11b400c7028d0031c10a400c7029f0031c21fc00c705ab0031c205400c7090b0031c1eac00c708830031c194c00c7050d0031c131c00c700ed0031c041400c705090031c052c00c7014f0031c054c00c701550031c013c00c705050031c13ec00c705010031c13fc00c705410031c140c00c700530031c141c00c7065d0031c19b400c700a50031c19dc00c7050b0031c15ec00c703f90031c256c00c7096b0031c1c3400c7069d0031c000c0ab500558008801560a2a005580ad8015603420055828880156028a0055805a8015609820055807c8015609ea0055834f80156002a0055828b801560922005582d8801560a2600558244801560b0e0055814b801560d1e005582138015608da0055821480156053e0055843f80156008e0055840a801561216005583d58015600aa006382868018e098e006380768018e03fa006382848018e029e006382828018e0a020063827e8018e00c6006f8022801be0f36006f80e48290a00c702750031c004400c7028d0031c0a8400c7029f0031c21fc00c705110031c278c00c705410031c27bc00c701c904454011e0a2a004782888011e016a004780b48011e02f2004784768011a00ab0515002ac019400ab015b002ac068400ab0511002ac051400ab00b5002ac130400ab00f9002ac1a7c00ab0513002ac122400ab05b1002ac1a3c00ab0427002ac11b400ab0429002ac0a7c00ab087f002ac205400ab090b002ac1eac00ab050d002ac131c00ab00ed002ac142400ab014f002ac054400ab0153002ac013c00ab0505002ac140400ab0541002ac1a0c0c610015828b800560922001582d8800560a2600158244800560b0e00158347800560a22001580a280056084e00158236800560022001580d080056148a0015812f800560a2a0015821480056053e0015843f8005603f60015810980056002e001580288005600ba0015800a80156011a0055802a8018e0332006380cd8018e10c2006384008018e0c1a006383058018e0f560063844e8018e01be006380768018e0a1a006382848018e0a0a006382808018e0a86006384c18018e03a6090c802ac1a3c00ab0511002ac051400ab0427002ac11b400ab01a1002ac145400ab015b002ac02d400ab02a1002ac21fc00ab069f002ac1a6c00ab04c1002ac19ec00ab00f9002ac015400c701790031c200400c700df0031c036400c7089d0031c143400c705090031c141400c705010031c150c00c709830031c07341115005d8347801760a22005d80a280176084e005d8236801760342005d828a801760852005d814f8017610fe005d802e8018e0332006380cd8018e10c2006384008018e0c1a006383058018e0f560063844e8018e01be006380768018e0a1a006382848018e0a0a006382a28018e09f6006384588018e03a6090c802ec1a3c00bb0511002ec051400bb0427002ec11b400bb01a1002ec145400bb015b002ec02d400bb087f002ec1a7c00bb069b002ec130400bb005d0031c05e400c708010031c037c00c700d90031c223c00c7089d0031c073400c7050d0031c260c00c705090031c13ec00c7050502a2401760a2a005d80ad801760342005d828880176028a005d805a801760982005d807c801760d3e005d8289801760912005d82d8801760d1e005d821480176053e005d843f80176102a005d8485801760f56005d82868017601da005d828480176009e005d8282801760a8a04fa800ac097c002b068f000ac145c002b0491000ac16c4002b0513000ac1224002b0587000ac0144002b0271000ac0a5c002b0511000ac0514002b0427000ac11b4002b0011000ac0684002b0a45000ac1454002b015b000ac10a4002b029f000ac21fc002b0015002ec060400bb018b002ec063400bb0191002ec066400bb019b002ec218400bb07d1002ec200400bb0641002ec183400bb060b002ec1eac00bb089d002ec037c00bb0941002ec03b400bb050d002ec142400bb0505002ec140400bb005b002ec150c00bb0983002ec074c1219005b828a8016e0a22005b805a8016e0542005b84788016e00ca005b825e8016e0fae005b833f8016e09be005b80898016e07f6005b839f8016e0ac2005b84688016e08a20558800ac097c002b068f000ac145c002b0491000ac16c4002b0513000ac1224002b0587000ac0144002b01fb000ac1444002b0145000ac109c002b046d000ac0044002b01a1000ac1454002b015b000ac02d4002b02a1000ac21fc002b04c1000ac19ec002b0015002dc03e400b70055002dc05e400b70801002dc037c00b700d9002dc223400b7050d002dc142400b70505002dc140400b70543002dc222c00b701cd04c1401560a2a005580ad8015603420055828880156028a0055805a8015609820055807c801560a2600558244801560b620055834780156053e0055843f8015611e6005583d5801560a1a00558076801560a1200558027801560a0a005582808150a00a30a850028c074c14f5004f84458013e0c9a090c800ac09c4002b0297000ac0044002b01a1000ac1454002b0429000ac011c002b0179000ac20540029) (ReplayFast.packedGroup 3 0x1090001c2504000700ed0001c040c0007050d0001c1424000705050001c14040007005b0001c018c000705410001c014c0007065d0001c23a4000700a50001c19dc0007057b0001c0fe40007095b0001c158c0007070d0001c11440007000302ad4018e121a006380e98260a00b70191002dc063400b7018b002dc060400b70515002dc144400b700b5002dc207c00b50055800a801560a2e00558248801560b6200558289801560912005582c3801560d1e0055828880156028a00558236801560022005580d0801560a2a005580ad80156016a0055821480156053e0055843f801560d3e0055834d8015609820055807c8015600aa006380398018e102a006384858018e0f5600638031801fe0a1a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1450001c109c0007046d0001c0044000701a10001c2914000705150001c056c000700b50001c10a40007029f0001c21fc000705ab0001c09dc000700550001c0604000701890001c06340007018f0001c06640007019b0001c2184000707d10001c2004000706410001c18340007060b0001c1eac000708830001c194c0007089d0001c037c0007) (ReplayFast.packedGroup 1 0x700150001c145c000704910001c16c4000705130001c1224000705870001c0a5c0007068f0001c14440007))))
def a9 : List (Nat × Nat) := [(1,0xe203c81e20c103f81f40f204001800bc040011), (10,0x7101e40f106082a40fe07d03c8100040011), (35,0x1c40bf05f40fe07d03c81c00c203001780b4040011), (39,0xba00c105f02e01600a2049010003c01c), (40,0x1c407903c41820ad0548284124090), (46,0xe203e01820b005702840fe07d03c818408002e), (49,0x17401820a20508248038018), (55,0x17401820a2050824803c018), (57,0x38817d07903041500a104001fc0f2074030817c0b405601800bc040011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25f002ec21fc00bb0a47002ec293400bb083d002ec20ac00bb04fd002ec140c00bb0507002ec142c00bb0047002ec05e400bb0801002ec037c00bb087d002ec01bc00bb0045002ec1a2c00bb0543002ec273c00bb011d03fc4011e1056004782818011e0a0e004782858011e0a2e004782488011e0a26004782448011e0542004781468011e053e004783778011e0f5a004783478011e03420047828a8011e08520047843f8011e102a004783d58011e12d6004784478011e01da004780828011e0d16004785258011e039a0047851f81fe2002b0011000ac1454002b015b000ac0684002b0511000ac0514002b00b5000ac1304002b00f9000ac1d24002b069b000ac1a7c002b0517000ac1244002b0513000ac1224002b05b1000ac0a84002b028d000ac2914002b029f000ac000c002b06ef000ac084c002b0279000ac1eb4002b0427000ac11b4002b025f000ac10a4002b087f000ac04b4002b067b000ac1a1c002b00150023c01cc008f08150023c21dc008f090b0023c1eac008f096d0023c1434008f04c70023c040c008f05090023c0534008f014f0023c1414008f05010023c13f4008f00450023c0994008f00550023c2804008f0a4b0502400560a2a0015828880056016a001580a280056054200158008800560342001583438005602b60015833d800560e92001580968005604ee001582608005601f20015834d800560d3e0015828b80056092200158289800560912001582d880056051a0015852280056053e00158001800560dde001581098005604f2001583d6800560d1e001582138005608da0015812f8005604e2001585268005614ce0015852580056039a001580058005602f2001580238005610020015806f80b42001701a10005c0a340017015b0005c10a40017029f0005c2054001708770005c25b4001702a90005c0bfc0017032d0005c0c34001707ed02b64000e0a2e000382488000e0a26000382448000e0b62000383478000e0a22000380a28000e084e000382368000e0022000380d08000e148a0003828a8000e08520003814f8000e10fe000382c38000e002a000380018002e04f2000b8005801760332005d80cd8017610c2005d8400801760c1a005d8305801760f56005d844180176113a005d806f8017601da005d82868017600c6005d82848017609f6005d82828017609fe005d8280801760a06005d82a0801760a0e005d8047801760126005d82958017600ba007f84628150a001700030005c09e4001700150005c145c001704910005c16c4001705130005c1224001705870005c1a3c001705110005c0514001704270005c11b4001700110005c068400170a450005c14540017015b0005c02d40017087f0005c1a7c0017069b0005c1304001704f50005c03e40017007f0005c023c001700930005c002c0103005d0040c0204010b01630042c05e4010b08010042c211c010b00d90042c01bc010b089d0042c13ec010b050d0042c13fc010b05090042c140c010b05050042c141c010b05010042c14cc010b0a7702a1402060a2a008180ad8020603420081828880206028a0081805a8020609820081807c8020609ea0081834f802060a2600818244802060b62008183478020608da0081821480206053e0081843f802060a2e0081840a802061216008183d5802061106008182868020601da0081828480206009e00818282802060a02008182a180206118a0081853b8208a00ff0515003fc056c00ff01a1003fc144400ff0145003fc02d400ff04c1003fc03e400ff069b003fc1a7c00ff068f003fc109c00ff046d003fc21fc00ff007f0040c05e4010308010040c037c010300d90040c01bc0103089d0040c15040103050d0040c1404010305090282401fe0a2a007f80ad801fe0342007f8288801fe028a007f805a801fe0982007f807c801fe0d3e007f8289801fe0912007f82d8801fe0d1e007f8214801fe053e007f843f801fe102a007f8485801fe0f56007f8286801fe01da007f8284801fe009e007f8282801fe0a0205408001c145c000704910001c16c4000705130001c1224000705870001c1a3c000705110001c0514000704270001c11b4000700110001c068400070a450001c1454000704290001c0a7c0007087f0001c000c00ff007f0040c0604010301990040c066c010308610040c1f44010308010040c19040103060d0040c182c010307ab0040c220c010306530040c2274010302850040c037c010302910040c0a24010300ed0040c0a4c0103050d0040c018c010305090040c13ec010305050040c13fc010305010040c1514010305030040c13f4010301f50040c141c0103051f0040c01140103052b0040c08a4010306db0040c191c010302470040c085c010305330040c1b4c010306eb0040c0084010302570040c096c0e39007f8001801fe002a007f828b801fe0922007f82d8801fe0a26007f8244801fe0b0e007f8347801fe0a22007f80a2801fe084e007f8236801fe0022007f80d0801fe0a2a007f80ad801fe016a007f843f801fe0d3e007f834d801fe0e92007f8260801fe09ea007f814a801fe01f2007f803f8020602f2008183e8802061002008183208020601be0081806c8020605220081803780206113a0081827d802060a1a0081827f802060a1200818281802060a0a00818283802060a3e00818280802060a8a008182998020604460081827e8020603ea0081853b80206008a0081836d802060a86008181498273a00ff0515003fc056c00ff01a1003fc144400ff0145003fc02d400ff04c1003fc03e400ff069f003fc145c00ff0491003fc16c400ff0513003fc122400ff0587003fc1a3c00ff0427003fc11b400ff0429003fc0a7c00ff087f003fc205400ff090b003fc1eac00ff050d003fc131c00ff00ed003fc040c00ff0509003fc053400ff014f003fc141400ff0501003fc13f400ff005b003fc0154008b0045003fc073400ff01c905214016e0a02005b841a8016e0a82005b82a28016e03ea004e802ac001c1025) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x7ad000ac1a3c002b0511000ac0514002b0427000ac11b4002b01a1000ac1454002b015b000ac02d4002b087f000ac1a7c002b069b000ac1304002b00f9000ac0054008f005d0023c011c00e708010039c190400e700df0039c036400e7006f0039c227400e704fb0039c143400e704ff0039c142400e705030039c141400e705070039c140400e705450039c142c00e704fd0039c150400e701ed0039c26cc00e700450039c044400e705430039c1a2c00e702690039c284400e705250039c073400e7035b028c4011e00220047828a8011e02b6004780d08011e0a22004780a28011e016a004782608011e01f20047834d8011e0d3e0047813c8011e0a2e004782488011e0a26004782448011e0542004781468011e148a0047814f8011e0dde004783d68011e0d1e004782368011e04be004782148011e10fe004780a68011e029e004780bc8011e102a004784858011e0f56004783298011e008e00738286801ce01da00738081801ce03da00738284801ce0a0a00738280801ce09fa00738022801ce04ca0073802a801ce104e007382a0801ce023a0073850c801ce0392088a802ec005400bb0011002ec145400bb015b002ec068400bb0511002ec051400bb00b5002ec130400bb00f9002ec1a6c00bb069f002ec145c00bb0491002ec144c00bb0489002ec16c400bb02a1002ec0a3400bb0a45002ec0a7c00bb0003002ec1bbc00bb0213002ec09e400bb07ad002ec1a3c00bb0427002ec11b400bb) (ReplayFast.packedGroup 1 0x2b0517000ac1244002b0513000ac1224002b05b1000ac0a84002b0011000ac0a34002b0a45000ac0a7c002b0003000ac1bbc002b0213000ac09e4002b))))
def a10 : List (Nat × Nat) := [(1,0x3880f207883040fe07d03c8100040011), (5,0x5f01e40f005602700fe07d03a01c00d406603081680ac03b), (10,0x38817e07903040fe07d03c8100040011), (34,0x17481820a20508078038018), (42,0x1c409404600b00300148080032011), (45,0x636078830417c0b8054028812404001700a003c01c)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4910011c16c4004705130011c1224004705870011c14540047015b0011c1444004700b50011c06840047069f0011c231c004706270011c1434004705090011c1414004705010011c13f4004702a10011c21fc0047067b0011c0054004709250011c296c004708ab0011c142c0047069b0011c1ee4004705070011c028c004700450011c140c004707130011c13fc004700070011c13ec004708350011c07ec009d0015828a800560a220015805a80056054200158289800560d0e001580988005600da001580508005611de0015801181c9a000700110001c06840007028d0001c2914000705150001c056c000704290001c0a7c0007087f0001c145c000705130001c14440007046d0001c109c000701450001c1a3c00070003000ac20b4002b0507000ac142c002b0015002ec017400ff0187003fc063400ff0199003fc066c00ff0861003fc200400ff0641003fc183400ff060b003fc1eac00ff0653003fc25ac00ff089d003fc0a1400ff00df003fc03b400ff0103003fc0a4c00ff068b003fc143400ff0509003fc14fc00ff04ff003fc13ec00ff0983003fc243400ff048d003fc215c00ff088b003fc01cc00ff09dd003fc1d5c00ff0111003fc011c1301007381e4801ce0a320524802ec000c00bb082d002ec141c00bb068f002ec144400bb0145002ec109c00bb046d002ec004400bb01a1002ec145400bb015b002ec02d400bb0429002ec21fc00bb0517002ec144c00bb069f002ec1a6c00bb04c1002ec13d400bb028b002ec03e400bb005d0039c131c00e707d10039c200400e704e70039c0a1400e700df0039c036400e701650039c227400e7050d0039c14cc00e705090039c147c00e7053f0039c13fc00e704fb0039c222c00e709830039c123400e708570039c06dc00e7090d0039c25cc00e706390039c25bc00e702670039c135c00e707110039c069400e702610368401760022005d828a8017602b6005d80d0801760a22005d80a280176016a005d82608017601f2005d8145801760e92005d814a8017609ea005d834d801760d3e005d800180176105a005d8283801760a16005d83478017608da005d8146801760852005d814f8017610fe005d828b801760a26005d80a68017602f2005d840a801761216005d83d58017612d6005d8480801760a1a005d8299801760512005d8076801760206005d834e801760a12005d829f8017609fe005d827d801760a72005d8486801761116005d824a801760422005d80de801761136005d82b980176043e005d831c801760a3e005d8467801760dc2005d830f8017604c6005d800481bd2002b0003000ac20b4002b0507000ac2914002b0011000ac0a34002b02a1000ac0a7c002b06f3000ac1a3c002b0511000ac0514002b0427000ac11b4002b01a1000ac1454002b0429000ac21fc002b0513000ac005400bb0187002ec063400bb0199002ec066c00bb0861002ec1f4400bb0801002ec190400bb060d002ec182c00bb07ab002ec220c00bb0653002ec227400bb0285002ec037c00bb0291002ec03b400bb0103002ec14ac00bb0293002ec143400bb0509002ec147c00bb053f002ec08a400bb04ff002ec1b3400bb04dd002ec13ec00bb0279002ec20ac00bb0983002ec243400bb0047002ec215c11150015800180056105a00158283800560a1600158522800560022001581468005605420015814f800560de600158347800560a22001580a280056084e001582368005603420015828a8005602b60015805a8005610fe00158289800560d3e0015834d800560e92001582608005609ea0015814a8005601f20015800a8017602f2005d83e8801761002005d832080176050a005d806f8017601b2005d843e801760522005d844e801760d3a005d8286801760a66005d8284801760a3e005d829f801760446005d827f801760dba005d83d9801760d92005d827d80176106e005d8149801761116005d829c801761306005d842b8017604f2005d84e781882002b0515000ac056c002b01a1000ac1444002b0145000ac02d4002b04c1000ac03e4002b028b000ac1d24002b0295000ac13d4002b069f000ac20b4002b0507000ac1a3c002b046d000ac10a4002b029f000ac21fc002b0517000ac144c002b0815000ac242c002b07ab000ac005400bb0901002ec143400bb0533002ec0a2400bb00ed002ec083c00bb0221002ec142400bb053f002ec13fc00bb04fb002ec243400bb08930445400560a2a001580ad8005603420015828880056028a0015805a8005609820015807c800560516001583a480056052a0015827a800560d3e00158416800560a0e001583478005608da0015821480056053e0015843f800560a2e0015828980056102a00158485800560f560015800a801761202005d8286801760a66005d81448017601da005d8498801760442005d8284801760a7e005d827f8017609f6005d84458017604220892800ac1454002b015b000ac1444002b00b5000ac0684002b069f000ac10a4002b029f000ac2054002b090b000ac194c002b0901000ac14cc002b0293000ac08840c59000383478000e0a22000380a28000e084e000382368000e0022000380d08000e051a000385228000e05420003828a8000e08520003814f8000e10fe0003828b8000e0a26000382d88000e0912000382488000e000600158377800560f5a001581098005604f20015800a80176030e005d80c580176031a005d80cc801760336005d8430801761002005d8306801760c16005d83d5801760ca6005d844e8017601be005d8076801760206005d82868017600c6005d82848017609f6005d82828017609fe005d8280801760a06005d827e801760a0e005d8022801760a16005d84b5801760d16005d8023801760a8a005d80f6801760f2e005d82a1801760a82005d808e80176112e005d8337801760a4a005d8005801760a32005d80e980bd2008f05150023c1444008f00b50023c145c008f05130023c007c008f08690023c1cac008f00af0023c027c0e41) (ReplayFast.packedGroup 3 0xa390036c216400db04eb0036c04c400db08ab0036c1fb400db046f0036c20dc00db08830036c1d1400db06530036c18d400db08390036c0a2400db02930036c06b40ee9005d828a8017602b6005d8008801760342005d8288801760542005d805a801760cf6005d846380176051a005d834f8017612d6005d8285801760a0e005d82818017609fe005d827d8017610fe005d821480176102a005d84a880176108a005d812f801760a26005d8037801761116005d813280176084a005d80e4801760c42005d8076801760cd6005d83a28017610ce005d828d8017608de005d84c4801760c52005d841b801760d0e005d800a80176150a005d8043801760116005d841a80176011e08b68011c145c0047))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3002ec147400bb08c7002ec145400bb0011002ec068400bb028d002ec056c00bb0511002ec02d400bb069f002ec25ac00bb050b002ec141c00bb0503002ec13fc00bb04fb002ec10a400bb0815002ec145c00bb0491002ec16c400bb0513002ec122400bb0587002ec0a8400bb029f002ec21fc00bb067b002ec017400db026b0036c03e400db) (ReplayFast.packedGroup 0 0x2ec291400bb))))
def a11 : List (Nat × Nat) := [(1,0xe203c80fe07d03c8100040011), (10,0x1c40bf04b810007f03e81ac05e011), (17,0xed41c40bf04b823c11c08c03c418209203f81f40e406403081500800380178080028011), (35,0x71025c11e03f81840bc030017808003e011), (46,0x38817e0be03c81e20c104901fc0fa05a02000bc040011), (57,0xe820f207803000e0040)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5110046c02d4011b01670046c229c011b042d0046c05c4011b016d0046c05a4011b01630046c0594011b007f0046c056c011b069f0046c231c011b04290046c0054011b008d0056c252c015b003f0056c1d2c015b04df0056c1f1c015b00e10056c01ac0dd1008d8289802360912008d8313802360a1a008d8284802360a0a008d82808023609fa008d8008802360342008d812f8023610fe008d828b80236008a008d80428023609f6008d827f802360a06008d8283802360a3e008d8285802360a56008d82c5802360116008d82a1802361196008d802880236011e08e08045c0a840117029f0045c0234142d002385228008e0022002380018008e0a2e002382488008e0b62002382898008e0912002382c38008e00fe0023802e8008e02ea002380b38008e02c60023828a8008e02b6002382888008e016a002380d08008e0d3e0023828e8008e118e002383138008e0a1a002382848008e0a0a002382808008e08520023814f8008e0046008b8045802b6015600ad83dd802b6014e00ad827d802b609fe00ad82a2802b60a0600ad80fa802b60a0e00ad8285802b60a6600ad8401802b614ee00ad8202802b6145a00ad80098150a014f00ed0053c058c014f01650053c1454014f04290053c21fc014f05110053c01bc014f00a70056c0ff4015b084f0056c11a4015b04710056c1d54015b07110056c1d7c015b094d0056c003c015b03fb02b2402ae0a2e00ab8248802ae0b6200ab8289802ae091200ab82c3802ae0c4e00ab8286802ae0a1200ab8282802ae0a0200ab827e802ae04be00ab843f802ae0a2200ab8022802ae010a00ab827d802ae09fe00ab82a2802ae0a0600ab80fa802ae0a0e00ab8109802ae0a1600ab800b802ae113e005a8045c14540117015b0045c1444011700b50045c0044011701a10045c1a7c011708c70045c189c0117050d0045c1424011705050045c14040117025f0045c0a84011704290045c21fc011705170045c144c0117026b0045c03e4011707fb0045c2164011704c10045c13ac0117051b0045c028c0117009d0045c0a540117072b0045c13440117025d0045c0fec0117001b0045c018c011704fb0045c13fc011705450045c140c01170a810045c1c2c011705070045c1504011705430045c142c0117040d0045c28a41005001b800d8022e0032008b84398022e129a008b84ac8022e0b3a008b826c81c4a00470a450011c0044004700030011c145c004704910011c16c4004705130011c1224004705870011c01fc0047005d0011c05b4004701750011c059c004701630011c0594004705150011c056c004705110011c02d4004701a10011c1a7c0047051d0011c0a840047087f0011c19ec004700150011c02040047008b0011c02ac0047006f0011c029c004704250011c0ff4004704690011c11bc004704710011402ae01da00ab8463802ae0c4e00ab8286802ae0a1200ab8282802ae0a0200ab828a802ae085200ab814f802ae10fe00ab82d5802ae0a2e00ab8288802ae09f600ab827f802ae0a0600ab8283802ae0a1600ab8401802ae124a00ab8452802ae080a00ab8516802ae0a3e00ab8440802ae002600ab8295802ae119600ab8211802ae082209f08053c03b4014f01630053c0594014f05150053c10a4014f087f0053c16ac014f05110053c01bc014f04250053c0ff4014f084f0053c154c014f075f0053c1d54014f07110053c101c014f000f0053c0fec014f05390053c180c014f04f902944022e118e008b83138022e0a1a008b82848022e0a0a008b82808022e09fa008b812f8022e0a2a008b82148022e053e008b843f8022e0b56008b82888022e008a008b81328022e084a008b80428022e09f6008b827f8022e0a06008b82838022e0a16008b84018022e113e008b84928022e0a82008b85068022e150a05428042c2434010b01c90445402060a2a0081828880206016a008182898020601f20081800f8020609820081805181caa00ff02a1003fc145400ff0513003fc144400ff06a5003fc1a4c00ff02a7003fc0aac00ff01cd003fc1fec055d005d828b801760922005d82d8801760a26005d8244801760b0e005d8522801760006005d828e801760022005d80d08017604be005d828a801760a22005d805a801760852005d814f8017610fe005d802e801fe01e6007f82f4801fe0d36007f8305801fe09d6007f822f801fe0146007f80a3801fe013a007f8237801fe052a007f8492801fe0a16007f8283801fe0a06007f827f801fe09f6007f803f802061056008180fa8020615020081841a802060102008580378021611160085802780216000e008580e48282a010301a10040c0a840103087f0040c1454010305130040c14440103026b0040c1fec010300630040c001c140d007f827d801fe0526007f814b801fe0342007f828a801fe02b6007f8288801fe016a007f8214801fe10fe007f828b801fe00da007f8037801fe1116007f80e4801fe121a007f84c8801fe1416007f8139801fe00ca007f800380fda00db04370036c068400db05150036c144400db00b50036c27cc00db08750036c102c00db00650036c03441551005d8008801760a2a005d80d0801760852005d840a801760a2e005d8248801760b62005d8289801760912005d82c38017602b6005d828880176016a005d834f80176148a005d8001801760a3a005d846380176051a005d812f8017610fe005d84b580176108a005d8285801760a0e005d82818017609fe005d827d8017600ba006d8415801b603ea006d8109801b6002e006d841a801b60846006d8036801fe10b2007f8260801fe09d6007f828d801fe028e007f80f9801fe08de007f8314801fe11f6007f822f801fe1066007f8373801fe14ee007f8076801fe106e007f8031801fe01260a508036c142c00db05070036c140c00db04ff0036c20d400db01f50036c13ec00db05b10036c004400db087f0036c03dc00db00f90036c20cc00db006f0036c222c00db0a770036c072400db08370036c024c1541) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf30046c229c011b04eb0046c1cec011b04cf0046c0a54011b00cb0046c033c011b00d10046c0234015b00ad0058c252c0163003f0058c1d2c016304df0058c1f1c016300e50058c0384016303f50374402b60a2e00ad8248802b60b6200ad8289802b6091200ad82c3802b60c4e00ad8286802b60a1200ad8282802b60a0200ad827e802b604be00ad843f802b6008a00ad8042802b609f600ad827f802b60a8a00ad8281802b603ea00ad8540802b60a0e00ad802d802b60a1600ad8299802b611c200ad853b802b6012605428046c0044011b00e30046c05d4011b01a10046c03cc011b04cf0046c0344011b00cf0046c1cec011b00cb0046c2914011b051d0046c10dc011b051b0046c1454011b) (ReplayFast.packedGroup 2 0x11c14540047015b0011c1444004700b50011c0044004701a10011c1a7c004705170011c1244004705130011c1224004705b10011c2914004700030011c1474004708c70011c10a4004705870011c01fc0047005d0011c0594004701630011c059c004701690011c05d4004701710011c008c011b042d0046c038c011b))))
def a12 : List (Nat × Nat) := [(13,0x76a3a0046018207203081680ac03801b808003e01900b004802200f), (17,0x38817e07903c418207f03e8100040011), (54,0x7100fe07d03801b40d406603201840b602f010007c02c011), (63,0x3880f8060828412607f03e81e00c2020), (64,0x7102fc11e04001fc0f4061017808003e011), (66,0x17401820a2050824803c01c), (69,0x740376871010007f03e80bc05a011), (83,0x1da8ba01c40be830414209203e81840b4056010007803a011), (85,0x1c0838811807903c4182092030816808002e0100078038011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x258009800960046002580378009609f6002582a180096123205448010c0044004305150010c0684004304290010c2054004308c70010c189c0043050d0010c1424004305050010c14040043025f0010c056c004305110010c02d40043029f0010c21fc004305170010c0084004b02690012c03b4004b06550012c1394004b066b0012c1d14004b03fb0012c02bc004b003d0012c146c004b04190012c107c004b07550012c003c004b00130012c008c004b006f0012c150c004b00510012c1504004b008f0012c014c004b06310012c00940e5d002381468008e1352002383af82562004305130010c1224004308c70010c189c0043050d0010c1424004305050010c1404004304fd0010c0044004301a10010c0a340043029f0010c21fc004305170010c1444004300450010c0214004304fb0010c13fc004305030010c141c0043050b0010c162c004309b30010c23240043095f0010c269c0043089f0010c146c004300d10010c147c0043008b0010c232c0a55001785228005e0022001780018005e0a2e001782488005e0b62001782898005e0912001782c38005e00fe0017828a8005e0342001782148005e0036001780cd8005e102a001780c78005e030e0017828e8005e118e001783138005e0a1a001782848005e0a0a001782808005e04be001780ad8005e0a220017805a8005e05420017843f8005e0b56001781358005e01f2001783fd8005e00460017812e8005e003e001780108005e00ba001780318005e09f60017827f8005e0a8a001782818005e03ea001782838005e0426001782858005e0a660017800b801b61006006d8123801b60a82006d80a4801b60066006d8270801b60846006d81378029200bb00f9002ec09ac00bb0187002ec145400bb0511002ec02d400bb02a1002ec21fc00bb0425002ec288c00bb002d002ec1dbc00bb0951002ec0fec00bb04f9002ec14a400bb094704de4008e04d60023828a8008e0a220023805a8008e05420023843f8008e0e56002384358008e005a002384a88008e0c42002380e98187a00370517000dc124400370513000dc1224003705b1000dc291400370003000dc147400370011000dc06840037028d000dc097c00370515000dc1444003700b5000dc0a840037029f000dc008c003706ef000dc1eb400370213000dc01fc0037005d000dc059400370167000dc05d40037001b0036c038c00db00f30036c229c00db04cf0036c035c00db035f0036c292c00db01cd0036c0cc400db094b017c4006e02ce001b80b18006e04f2001b828b8006e0922001b82898006e0912001b81508006e0022001b81468006e148a001b814f8006e0dde001b83d68006e0a2a001b80ad8006e0a22001b805a8006e0342001b834f8006e118e001b83138006e0a1a001b82848006e0a0a001b82808006e09fa001b82148006e10fe001b82d58006e011a001b800d801b600da00a7827d8029e09fe00a782a28029e0a0600a780f88029e03da00a782838029e0a8200a782a18029e0a1600a782118029e113e00a782068029e100600a784f88011200370515000dc056c00370511000dc02d400370011000dc06840037069f000dc231c00370627000dc143400370509000dc141400370501000dc0a8400370429000dc21fc00370513000dc09ac003700f9000dc1fec00370859000dc13040037051b000dc028c0037009d000dc1cac003704d1000dc0fec0037001b0053c018c014f04fb0053c13fc014f05450053c140c014f01f10053c07b4014f05070053c1504014f05430053c142c014f040d0053c28a41005008d80bb8023602ce008d828b802360922008d8289802360912008d8150802360022008d814680236148a008d814f802360dde008d83d6802360a2a008d80ad802360a22008d805a802360342008d834f80236118e008d833d802360102008d80368023609f6008d827f802360a06008d8283802360a16008d82c5802361192008d84a2802360a4e008d806b8023612ce008d809681c8a00db087f0036c029c0109005d813c80176148a005d8008801760a2e005d8248801760a26005d8244801760542005d814680176053e005d8377801760f5a005d803f801760a3a005d80d0801760a2a005d828880176016a005d82148017610fe005d802e801b60872006d821b801b601c6006d8079801b60bd2006d834d801b60c16006d8275801b614aa006d822f801b60146006d8050801b6028e006d8237801b606da006d82b4801b6124a006d8285801b60a0e006d8281801b609fe006d827d801b60a72006d827c801b60a52006d80368023614a6008d8415802360ea2008d80f880236019e008d841a80236099e008d80858236a00db05170036c124400db05130036c122400db02a10036c004400db028d0036c291400db029f0036c1bbc00db07ad0036c068400db025f0036c145400db05110036c02d400db087f0036c09dc00db006d0046c01bc011b088b0046c0214011b0a4b0046c282c011b085104c74017604f2005d828b801760922005d8289801760912005d8150801760022005d814680176148a005d814f801760dde005d83d6801760a2a005d80ad801760a22005d805a801760342005d834f80176118e005d812f8017610fe005d84b5801760a16005d8283801760a06005d827f8017609f6005d802e8023614a6008d84158023603e2008d8046802b600de00ad8445802b614960aa08046c0044011b01a10046c1454011b05110046c02d4011b02a10046c21fc011b05130046c09ac011b00f90046c1fec011b0a390046c2164011b00630046c074c011b051b051040176118e005d828a801760342005d81468017602b6005d828880176016a005d834f8017612d6005d8285801760a0e005d82818017609fe005d827d801760852005d840a80176108a005d84a2801760542005d843f801760cf6005d802e8023601f2008d80428023601da008d8335802360e8a008d8433802360a36008d82938023608de008d808b818a200bb0859002ec138c0a4d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x630010c13ec004304ff0010c1514004305030010c07c4004301ed0010c141c004305410010c150c0043050b0010c108c004307ed0010c225c004308030010c2494004300330010c015c1331001780088005e0a2a001780d08005e08520017800d8005e03360017840a8005e032a001780c68005e0312001780c18005e030a0017828b8005e0922001782898005e0912001782d88005e148a001780018005e0a3a001784638005e0c4e001782868005e0a12001782828005e0a02001780ad8005e0a220017805a8005e10fe001782c38005e00fe0017800b800860042002580558009601da00258272800960cd6002583a28009607f60025801e800960a360025820f800960eaa0025812d80096001e) (ReplayFast.packedGroup 2 0x10c09e4004305150010c0684004304290010c066c004308150010c06340043018b0010c061c004308c70010c189c0043050d0010c1424004305050010c14040043015b0010c1444004300b50010c0a840043087f0010c16ac004305130010c09ac004300f90010c1fec0043005d0010c011c0043))))
def a13 : List (Nat × Nat) := [(11,0x3880f207883040fe07d02d0100040011), (13,0x1c40bf03c818207f03e8100040011), (16,0xed41c40bf83041620a104901fc0fa06102d008003e011), (17,0x1d0023007f03e81e80e406102d015007c03701000740320140090044014004)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3cf0012c146c004b02a10012c0a7c004b06f30012c21fc004b00250019c0e9c00670a910019c0dec0067089f0019c0ba4006700230019c0c7c006704050019c1d540067025b0019c004c0067091901c94009608e2002580748009602da0025815b800960572002581b48009610fe0025828e80096118e00258313800960a1a00258284800960a7e0025827f8009609f60025829c8009609f20025829480096105a00258283800960a16002582c58009603420025828a8009602b60025828880096016a002581508009608520025833d80096002a00258045800960c52002581c98009600420025817480096123e002581bd80096011e0a028011c06dc004708570011c06ac09e5002182d5800860a22002182128008601b600218200800860f8a0021822b8154a00370003000dc291400370017000dc0adc003702b9000dc0da40037087f000dc1474003708c7000dc189c0037050d000dc14240037053f000dc13fc003704fb000dc14e4003704f9000dc14a40037082d000dc141c0037050b000dc162c003703cf000dc146c00370011000dc068400370515000dc056c00370511000dc02d4003702a1000dc10a40037029f000dc145c00370513000dc09ac003700f9000dc28e400370495000dc00840037001b0011c0f34004700d70011c1dac004708dd0011c0eec004708030011c1764004708190011c174c004701950011c0ba4004706b70011c099c004704cf0011c11fc004709dd0011c0a2400470a250011c1be4004701ad01c94008601f2002180d0800860a2a002180ad800860a220021805a8008608520021814f800860032002184f98008612fa002182608008609d6002182328008602ce002180a3800860c52002182378182a00370011000dc03e40037026b000dc000c00370a45000dc005c003702b7000dc0ae400370369000dc21fc0037051d000dc231c00370627000dc143400370509000dc14fc003704ff000dc13ec00370539000dc13e400370529000dc20b400370507000dc142c0037028d000dc0a840037029f000dc1bcc003701a1000dc14540037015b000dc1444003700b5000dc10a400370517000dc144c0037001b0010c061c0043018b0010c066c0043096b0010c201c004300330010c21ac004300af0010c230c0043025d0010c007c004306ad0010c0efc004303a70010c083c00430a910010c244c0043037b0010c0e4c0043009303eb4006e0022001b807c8006e04d6001b80018006e148a001b800b8006e056e001b815c8006e06d2001b843f8006e0a3a001b84638006e0c4e001b82868006e0a12001b829f8006e09fe001b827d8006e0a72001b827c8006e0a52001b84168006e0a0e001b82858006e0342001b81468006e0a2a001b80ad8006e0a22001b805a8006e0852001b82898006e0d3e001b82608006e12d6001b84018006e1412001b80518006e013a001b80b38006e02ea001b80b68006e01d2001b84528006e1452001b83958006e008e001b81da8006e04da001b83568006e074e001b84428006e081e037a800bc000c002f0011000bc0684002f0a45000bc097c002f02a1000bc1454002f0429000bc0a7c002f0513000bc1224002f001b000bc0614002f0195000bc066c002f00170010c038c004300f30010c182c004304cf0010c107c004300d70010c1ee4004300190010c00840047035f0011c292c0661002180088008600060021800d80086002e0021800c800860a2a002180c280086053e00218214800860336002180d0800860c160021820f800860f720021807180086032a0021807980086099e0021806880086019e0021839d8008601960021820e80086083200218522800860a3a0021821b800860a36002180c4800860a2e00218248800860a2600218244800860b6200218463800860c4e00218286800860a1200218282800860a020021827e8008604be0021843f800860b0e0021803f80086008a002180428008604ca0021827d8008609fe00218281800860a0e0021828f800860a6600218295800860042002382a28008e14fe002384628008e00b6002382a18008e01260a1e8010c13ec004304ff0010c140c004305070010c142c0043058b0010c21fc004305170010c14440043008b0010c232c0043008f0010c014c0043000703974006601c6001980ca8006603420019807980066099e0019806880066019e0019839d800660196001980cd80066053e0019828a800660852001982f48006608660019840a80066030e001980ad800660a220019805a8006610960019843d8006613e600198021800660e960019800c8008608c2002183e48008601c206e8800bc0044002f0515000bc0684002f0429000bc006c002f019b000bc2054002f0195000bc060c002f0185000bc145c002f0491000bc144c002f0489000bc16c4002f0a45000bc000c002f051d000bc231c002f0627000bc1434002f0509000bc1414002f0501000bc0a34002f015b000bc1444002f00b5000bc0a84002f029f000bc21fc002f00170010c1bbc004307ad0010c084c0043007f0010c09e4004300210011c0094004700ed0011c13940047066b0011c1d14004703fb0011c00f40047051b0011c107c004707550011c003c004700130011c008c00af006f002bc13ec00af0543002bc293400af0057002ec07b40a89005780c28015e0a2a005782148015e02b6005780cd8015e0342005780768015e0e8a0057820f8015e0eaa005780078015e0832005782728015e007a0057828b8015e015e005781fd8015e0cd60057840a8015e032a005780c78015e031a005781468015e0a220057805a8015e10fe005782d58015e0cfe005784ac8015e0c06005780a48015e0d0a005783b08015e0a52005780528015e01ae0057827c8015e00a609548012c231c004b06270012c1434004b05090012c1414004b05010012c13f4004b01a10012c0114004b00850012c13ec004b04ff0012c140c004b05070012c142c004b058b0012c26cc004b08c90012c257c004b09450012c035c0a4d) (ReplayFast.packedGroup 3 0x8170015c227c0057081d0015c00c4005700a50015c106c005702570015c00040057002b0019c0dec0067045d0019c23dc0067070701c940096002e00258416800960a0e0025828580096148a00258001800960a3a00258463800960022002580d080096051a0025828a8009602b60025828880096016a00258289800960d3e00258012800ce09160033835b800ce13ea037a8012c000c004b0a450012c005c004b00110012c0684004b051d0012c231c004b05150012c0a34004b082d0012c141c004b050b0012c056c004b05110012c02d4004b069f0012c25ac004b01750012c200c004b00e90012c2294004b03b50012c058c004b01650012c144c004b05170012c006c004b03530012c0844004b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1950015c0a340057096b0015c2284005703b50015c1444005701490015c063c0057018b0015c060c005702b70015c0ae4005703690015c21fc005706270015c1434005705090015c14fc005704ff0015c13ec005705390015c13e4005705290015c162c005703cf0015c146c0057015b0015c02d4005705ab0015c1094005707630015c257c0057) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x30015c2914005700170015c00440057051d0015c231c0057082d0015c141c0057050b0015c1454005701a10015c10a4005700250015c066c005708150015c26cc0057) (ReplayFast.packedGroup 0 0x57))))))
def a14 : List (Nat × Nat) := [(11,0xe203c818207f03e8100040011), (12,0x38817f03f81f40f006102d808003e011), (13,0xe203c80fe07d020008003e011), (16,0x1c40be81d00ca06102e0154078019), (17,0x1920b805b827c13a099), (18,0x38817e07903c40fe07d02d0100040011), (21,0x7101e40f105c01fc0fa05a0200080032011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b82378006e0526001b83008006e1052001b81118006e002e001b84158006e1522001b83fa8006e106a001b813c8250a002f0515000bc1444002f00b5000bc0a84002f0513000bc0244002f0671000bc19ec1155000d8289800360a2e000d843f800360006000d833e800360a2a000d80ad800360a22000d805a800360022000d80d0800360f3a000d80c9800360d3e000d80b980036051a000d8522800360852000d83b8800360a3a000d84638003612d6000d8285800360a0e000d82818003609fe000d827d8003601f2000d8445800360422000d840a80036129a000d8060800360176000d815080036053e000d825b800360de6000d82108003601da000d8075800360206000d808280036121a000d841c80036101a000d84ae80036106a000d8548800360f0e000d841580036106e000d804882242000700110001c06840007028d0001c2914000702a10001c0a7c000705150001c1444000700030006c1474001b00170006c20b4001b05070006c142c001b001b0006c0d4c001b000d0012c0f34004b00d70012c00cc004b0025001ec038c007b00f3001ec24bc007b0779001ec04a412cd003380d0800ce0a2a003380ad800ce0a220033805a800ce0a260033807a800ce0d3e0033840c800ce139a003380ca800ce05d20033835b800ce076a00338267800ce00460033807680c7a004b00110012c2914004b00170012c000c004b000d0012c0f34004b00d70012c006c004b03530012c20b4004b05070012c142c004b02b90012c1474004b08c70012c0684004b028d0012c1454004b015b0012c0a84004b04290012c21fc004b05170012c144c004b096b0012c200c004b01650012c05d4004b00e90012c2294004b09ab0012c2374004b07390012c26bc004b03b50012c0ba4004b06b70012c0a2c004b02850012c0efc004b01b70012c008c004b09730012c0c7c004b06390012c1f8c004b026704b740036148a000d800880036051a000d815080036053e000d800b800360de6000d8001800360342000d828a800360852000d8289800360a22000d80128003601c6000d807980036001a0033813d800ce09160033835b800ce06f600338019800f6000e003d80c1800f60312003d80ca800f60336003d8267800f60bd2003d8305800f604fe003d8149800f6083e003d820e800f60e26003d804f800f60e5e003d839b800f604f2003d814881b32001b00110006c0094001b00f30006c038c001b00170006c000c001b0a450006c006c001b03530006c0ae4001b01a10006c1454001b04290006c0a7c001b05130006c0034007b0185001ec0624007b0195001ec066c007b073b001ec133c007b05e9001ec182c007b0285001ec032c007b027f001ec033c007b00d1001ec0a4c007b0419001ec107c007b041d001ec0a6c007b03b5001ec0efc007b03bb001ec1ee4007b031f001ec008c007b02e9001ec00f4008f03a70023c091c008f08d30023c120c008f02150023c08d40df9003d8416800f60a0e003d8285800f60b16003d828e800f6079e003d828d800f60572003d843f800f60a2e003d8045800f60726003d803d800f61112003d81bd800f6011e003d800381cba001b00110006c0094001b00f30006c038c001b04330006c10b4001b00170006c000c001b0a450006c006c001b03530006c20b4001b05070006c142c001b058b0006c1474001b03cf0006c146c001b01a10006c1454001b015b0006c1444001b00b50006c10a4001b05130006c1a6c001b04eb0006c051c001b002b0006c0594001b01750006c1cec001b04cf0006c033c001b00d10006c00cc001b00cb0006c1d2c001b02e90006c0ed4001b00e10006c008c001b031f0006c00fc001b071b0006c0394001b07c70006c00340dd100338522800ce002e00338001800ce002200338012800ce01e600338071800ce03420033828a800ce0a3a003381e7800ce0a3600338416800ce0a0e00338285800ce0b1600338288800ce016a00338275800ce0d36003380a3800ce0056003380ba800ce099e00338068800ce0776003380b4800ce02c600338289800ce013a00338050800ce01460033828b800ce0036003381a9800ce042200338146800ce05420033814f800ce0de60033815c800ce10fe00338132800ce0066003d81d3800f61522003d8462800f606f6003d82ca800f6012603928019c2914006700170019c000c006700110019c0094006700f30019c038c006701a10019c14540067051d0019c0f3c0067051b0019c20b4006705070019c142c0067058b0019c1444006700b50019c13ac0067069b0019c051c0067002b0019c05d4006704cf0019c0344006703bb0019c033c006703bf0019c05b4006704330019c0a7c0067087f0019c145c006700150019c022c006706290019c0e4c0067028f0019c22f40067037b0019c023c13fd002b8214800ae053e002b82f4800ae0c16002b822f800ae08de06288012c005c004b082d0012c141c004b050b0012c2914004b00030012c1474004b08c70012c0044004b01a10012c0a34004b05150012c056c004b05110012c02d4004b05130012c00940057019b0015c25ac0057002b0019c12340067048b0019c1adc006709fd01bd400ae002e002b8001800ae148a002b8019800ae063e002b8008800ae0a3a002b8463800ae105a002b8283800ae0a16002b828a800ae0342002b8214800ae004a002b80cd800ae102a002b84d9800ae032a002b8146800ae12d6002b8450800ae076a002b800d800ae06a6002b8289800ae0056003d801180ba2006705110019c2914006700030019c1474006708c70019c1454006700110019c06840067028d0019c005c0067082d0019c141c0067050b0019c00940067019b0019c25ac006701490019c10a4006708150019c06540067018f0019c0614006702b90019c056c006700b50019c16ac006700ed0019c1eec0067097f0019c1d84006707450019c0efc006700d10019c10640067041f0019c0eec006700a50019c1d540067007b0019c004c0725) (ReplayFast.packedGroup 3 0x258245800961246082a800dc144400370193000dc1454003707b5000dc051c00370513000dc0284003700b5000dc21640037067d000dc10840037015b000dc0a8400370091000dc19c400370017000dc11bc068d000d828a8003602b6000d828880036016a000d8008800360342000d828b800360006000d83ce800360326000d834f8003602e6000d814680036148a000d8214800360ee2000d828e80036118e000d84b5800360a16000d8283800360a06000d827f8003609f6000d840a800360176000d815080036053e000d825b800360de6000d833e800360842000d843f800360a26000d807b8003601f2000d8419800361116000d810880036001a001b83358006e0e8a001b84338006e083e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd828b800360006000d83ce800360326000d834f8003602e6000d814680036148a000d8214800360ee2000d828e80036118e000d84b5800360a16000d8283800360a06000d827f80036052e000d840a800360cfa000d812f8003610fe000d828980036001a002583da8009601460025849d8009612a60025841a8009610520025811f800960036) (ReplayFast.packedGroup 0 0xd828a8003602b6000d828880036016a000d8008800360342))))
def a15 : List (Nat × Nat) := [(1,0x7101e407f03e8100040011), (6,0x1c407903c40fe07d02d0080032011), (11,0xed41c40bf02000fe07a03901900b405602a010405e011), (13,0x3b51ab838814107902000fe07d03801780b405602a010405e011), (21,0xe806ed0be02000fa06f03301840b603b)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1181508004608520011814f800460b560011813b800460cf600118001800460c1200118238800460bae00118200800460ca600118043800460a960011800a8004608aa05a88006c140c001b04ff0006c13ec001b05170006c20b4001b04910006c16c4001b05130006c1224001b05870006c1274001b029f0006c21fc001b026b0006c2154001b00850006c1fac0c110003828b8000e105a000382488000e0b62000382898000e0912000382c38000e0a06000383468000e03ae0003813c8000e03f20a5e8000c14540003015b0000c1444000300b50000c10a40003029f0000c145c000305130000c2914000300110000c0684000300030000c1e74000300bd0000c02ec000300bf0000c030c0003010d0000c05cc000301930000c1dc40003000d0000c000400370439000dc10dc003700e3000dc03cc003705e9000dc182c0037097d000dc1a6c003704cf000dc1cec003706b3000dc117c0037041f000dc10740037046f000dc051c003700d7000dc033c003700d1000dc0a14003707b9000dc0db400370331000dc0d7c00370857000dc2aa400370569000dc0be400370095000dc19a400370aa5000dc1d7c003707d702b540006001a00018522800060a2a000180ad800060a220001800880006016a000182148000603420001828b800060006000183ce800060ee20001828e80006118e000180c9800060d3e000180b980006102a0001833e80006051a0001843f800060a26000184b580006108a000184a8800060a1600018283800060a060001827f8000609f6000180028000601da0001831080006002e000181458000601f2000180008006e1116001b84c18006e0422001b80db80092002f0845000bc2514002f0515000bc145c002f079d000bc064c002f0173000bc056c002f0511000bc02d4002f0859000bc1ed4002f06b3000bc149c002f0147000bc049c002f07a50455400060022000180d0800060a2a0001828b800060006000183ce8000602e6000180c980006148a000180ad800060a220001805a800060852000183b8800060a3a00018006800060d3e0001840a80006108a0001800280006051a000184638000612d600018285800060a0e000182818000609fe0001827d8000610fe000184a8800060186000180608000601760001833e8000601ee0001807c80006002e000184198000611160001841580006036a00008002c2514000b05150002c056c000b05110002c02d4000b04290002c19ac000b07450002c219c000b051b0002c149c000b046f0002c045c000b05a50314400060a260001828b80006042200018145800060a1600018283800060a060001827c800060cfa000182888000608420001828a800060852000181448000601da0001807580006020600018310800061072000184068000612ba0001824a80006037a000182b980006133600018294800060dc20001804a8000611b2000180dd80006000200058002813da002f0a45000bc1454002f015b000bc1444002f0011000bc02d4002f0429000bc0684002f0517000bc000c002f079d000bc1dc4002f051d000bc064c002f069f000bc05cc002f0815000bc006c002f066b000bc1d14002f046f000b4006e0006001b80488006e0a26001b828b8006e10fe001b833e8006e0a2a001b80ad8006e0a22001b805a8006e0022001b80d08006e0f3a001b80c98006e0d3e001b80b98006e051a001b85228006e0852001b83b88006e0a3a001b84638006e12d6001b82858006e0a0e001b82818006e09fe001b827d8006e01f2001b84458006e0422001b807b8006e1066001b81458006e102a001b84a88006e129a001b805d8006e0842001b825b8006e0512001b80768006e01d6001b80818006e020a001b83108006e1072001b84ae8006e1122001b824a8006e037a001b82b98006e106e001b831c8006e035a001b83708006e0df2001b81318006e04c207148006c2914001b05150006c056c001b05110006c0044001b00b50006c10a4001b01a10006c145c001b00030006c1e74001b07710006c1474001b01930006c05cc001b010d0006c0304001b028d0006c0a84001b029f0006c12dc001b06f30006c1084001b05130006c0034003700e3000dc03cc003705e9000dc182c0037069b000dc133c003706b3000dc0a4c0037045f000dc10740037046f000dc028400370147000dc09fc00370295000dc1b2c00370925000dc18b4003706dd000dc09e40037050b000dc0a4400370507000dc1cd400370503000dc13fc1069000d814b80036148a000d828a8003602b6000d8288800360022000d805a800360852000d80d0800360a2e000d8001800360f3a000d83b8800360a3a000d8463800360326000d834f8003602e6000d840a800360186000d806080036017a000d8146800360542000d814f80036096e000d8379800360cfa000d82108003610fe000d82898003612d6000d8422800360a16000d8283800360a06000d827f8003609f6000d80068006e1306001b800d800ce105600338107800ce15220033841a800ce012e00338019800f610b2003d83da800f60d66003d828d800f60142003d80a3800f60cda003d80f9800f61156003d820e800f608be003d8330800f6125a003d841b800f6118a08388019c145c006705130019c083c0067050b0019c141c006705030019c13fc006704fb0019c21fc006705150019c0a2c006700f70019c03e4006708330019c222c006701b50019c06dc0067096f0019c0094006702670019c13941219001b828a8006e02b6001b82888006e016a001b80088006e0342001b828b8006e0006001b83ce8006e0326001b834f8006e02e6001b81468006e148a001b82148006e0ee2001b828e8006e118e001b84b58006e0a16001b82838006e0a06001b827f8006e09f6001b840a8006e017e001b833e8006e10fe001b82898006e0102001b800d800ce111600338145800ce0422003380db800ce004a00338486800ce01da00338335800ce0e8a003382378005a004b01bd0012c071c0971) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd82d8800360912000d8248800360b0e000d827d80036001a001182ec80046087e0011822080046010a001182df800460ffa0011842a80046029a0011829b80046101e00118463800460a3a0011812781e9a001b05030006c13fc001b04fb0006c145c001b082d0006c1244001b05130006c1224001b05b10006c1444001b04250006c0994001b00010006c126c001b05150006c056c001b000d0008c16fc0023002d0008c00440037082b000dc206c00370853000dc0f8c00370825000dc18240037046d000dc05140037083f000dc10040b7500118288800460002001182818004609fe0011827d800460a2a001180ad80046001a001182df80046005a001182128004604ca0011824e80046016a) (ReplayFast.packedGroup 2 0x2305150008c1444002300b50008c16ac002301450008c1d94002307490008c15540023045502de400360a22000d82128003604ca000d8000800360936000d824b800360932000d842080036093a000d828a8003602b6000d805a800360542000d843f800360a2e000d8289800360a06000d84168003609fe))))
def a16 : List (Nat × Nat) := [(0,0x3880f203f81f4040011), (1,0x32e07101e20e1057027812407a02000f8040011), (2,0x1da8dda1c40bf05f01e40f004001fc0fa05c), (6,0x197038817e0be03c410007f03e81800be05a0200080032011), (8,0x38187102fc0f304001fc0f407903a01b40ba05501e00e005e014), (11,0x76a0e203c81e008003f81f40bc05a02b0150082020), (18,0x37817c0bb04f8274132096)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x499002dc210400b703df002dc14dc00b707a502e8400f60a16003d8283800f60a06003d827f800f609f6003d828b800f6105a003d8248800f60a26003d8244800f60b62003d8006800f60516003d8288800f6084a003d8000800f6093a003d828a800f602b6003d805a800f60852003d814f800f610fe003d82d5800f6007a005b80b18016e02ce005b80bb8016e00ae005b82188016e08e2005b82008016e0aa6005b83af8016e04da005b82038016e0aee005b829c8016e09f2005b82948016e1362005b84c58016e0b7e005b80428016e121a005b80de8016e0902005b84c6812e200af0513002bc122400af0507002bc140c00af0515002bc056c00af0511002bc02d400af029f002bc228c00af0609002bc231c00af05eb002bc169400af09dd002bc275c00af0829002bc014c00af051d002bc09440bed0053828a8014e02b6005382888014e016a005380a28014e10be005382e881d22007b050b001ec141c007b0503001ec13fc007b04fb001ec145c007b082d001ec1244007b0513001ec1224007b05b1001ec0034007b028b001ec0004007b04b3001ec129c007b049d001ec1454007b015b001ec10a4007b029f001ec21fc007b0643001ec00cc007b0471001ec1fac007b0883001ec1d14007b0653001ec2434007b0839001ec0a24007b043b001ec0a4c007b003d0029c072400a7064d0029c06f400a706bf0029c16b400a7020d0029c17bc00a704790029c22d400a701e903c1400f60802003d8238800f60862003d8281800f609fe003d827d800f6105a003d8288800f6084a003d8000800f6093a003d828a800f60852003d814f800f610fe003d82d5800f60a2e003d82f6800f60b7e003d8402800f6029a003d82a5800f6101e003d8203800f60a72003d827c800f60a52003d850e800f6106e003d80d6800f60f46003d8527800f60eea003d82db80f8a006705030019c13fc006704fb0019c145c0067082d0019c1244006705130019c1224006705b10019c0994006705150019c056c006705110019c02d4006702a10019c0a7c006708a30019c1824006708c70019c17ac0067060f0019c1e94006705a50019c2774006706650019c05140067051d0019c170c006706910019c2754006706990019c0a14006706230019c04fc006707e902df400360002000d824d80036105e000d824c80036092e000d828a8003602b6000d815080036053e000d843f800360a22000d8006800ce02f20033801e800ce0a0e00338285800ce0b6600338315800ce118e003382fe800ce104a00338023800ce0bea0033829a800ce0af2003380198014e0a3a0053842a82782008f01790023c058c008f05110023c1094008f05150023c10a4008f05ab0023c144c008f04710023c1004008f093f0023c154c008f04f10023c24dc008f051d0023c03740cb1003d8006800f602ce003d80b1800f60002003d824e800f60a2a003d80ad800f60a22003d805a800f60542003d843f800f60a2e003d8289800f60a06003d8416800f609fe003d82d8800f60912003d8248800f60b0e003d827d800f60036003d82ec800f6087e003d8220800f60ffa0084800dc140c003704ff000dc13ec00370517000dc20b400370491000dc16c400370513000dc122400370587000dc00040037049d000dc14540037015b000dc1444003700b5000dc0a7c0037087f000dc006c007b026b001ec2154007b0085001ec0aec007b036b001ec1824007b0539001ec262c007b04f902944006e0a06001b827f8006e09f6001b824e8006e10fe001b82df8006e0006001b815d8006e06d6001b83048006e0a72001b82008006e09f2001b8294826c20007082d0001c214c0005000d8145800360a22000d82128003604ca000d8000800360936000d8417800360be2000d8286800360a12000d824c80036093a000d824b800360a2a000d80ad80036016a000d815080036053e000d843f800360a2e000d828980036001a001b82838006e0a16001b82d98006e0c56001b84638006e0bfa001b84128006e0036003d82e0800f60bea003d829a800f60a66003d821a800f60292003d821f800f60882003d8112800f612ea003d814a800f60066003d842a800f60422003d84f0800f60a7e003d828e800f609fe003d8236800f60f56003d827d800f61106003d82dd800f60512003d829c800f60a56003d81fe800f6112606208019c10d4006702650019c17c40067050d0019c1424006705050019c1404006704fd0019c12740067087f0019c145c006705130019c16fc006703510019c14f4006705b10019c1224006704910019c161c0067068d0019c13e4006701d70019c09e4006701f90019c14a4006706210019c283c0a85001b80008006e0a16001b82d98006e0be2001b82598006e094e001b824e8006e0a2a001b80ad8006e0852001b814f8006e10fe001b83218006e0a2e001b82898006e08e2001b83f58006e1106001b83a28006e0ca6001b82958006e0512001b80088006e10aa001b81088006e063a001b824a8006e0396001b80de8006e0d7e001b82d68006e0bde001b81068006e08f2001b845a8006e035a07828008c11c4002308c70008c0004002302a10008c1454002304290008c0a7c0023087f0008c00440037001b0019c1474006709e10019c0934006708530019c202c0629001b821d8006e0802001b82888006e084a001b81328006e0be2001b82868006e0a12001b82828006e0a02001b82d58006e0a26001b814e8006e028a001b83b28006e0b76001b80a68006e0aaa001b80168006e127e001b838b8006e04da001b82df8006e068a001b82788006e000e001b844281502002304010008c11c4002308c70008c0a5c002305110008c1094002300010008c17c40023050d0008c1424002305050008c1404002304fd0008c14540023015b0008c0a84002304290008c0a7c0023087f0008c09dc00230011000dc1474003709e1000dc093400370789000dc24dc0037068d000dc202c00370305000dc13c400370279000dc279412f5) (ReplayFast.packedGroup 3 0x6d8486801b6010a006d82e5801b6037a006d82b8801b60c7206be802ec0a5400bb0517002ec142c00bb0507002ec20b400bb0491002ec144c00bb0489002ec16c400bb049b002ec125c00bb0499002ec210400bb04a7002ec127400bb04a5002ec128c00bb0515002ec056c00bb0511002ec02d400bb005b002ec1a6400bb005d0036c147400db03e50036c0f9c00db07a50036c169400db01270036c148c00db052f0296401761066005d8285801760a0e005d82818017609fe005d827d801760a22005d82128017604ca005d814f8017610fe005d828b801760a2a005d8236801760f56005d8441801760b76005d8144801761072005d842e8017607fa005d84498243200b7049b002dc125c00b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d828a800f602b6003d8288800f6016a003d8150800f610fe003d828b800f60a26003d8285800f60a0e003d8281800f6105a003d827f800f60b62003d8244800f60922003d827d800f6007a005d821580176086a005d80a4801760bb2005d821f801760882005d807e8017612ea005d82df801761066005d802e801b602c6006d83fe801b60cbe) (ReplayFast.packedGroup 0 0xf6001a003d8145800f604ca003d8000800f6093a))))
def a17 : List (Nat × Nat) := [(1,0x19703880f1070827812407a02000f8040011), (6,0x1c40bf03c410007f03e81800be05a0200080032011), (8,0xe061c40bf03c41c209e04001fc0fa06d02e81540980400100070032011), (13,0x197038811e08c03c410007f03e81800b40560200080032011), (25,0x32e07102fc17c07983c010007f03e81800b405602a0100032011), (30,0x6ae0e205f810007f03e81800be05a0200080032011), (35,0x3b587102fa0f3078838410007d02a8080032011), (41,0xe061c40bf03cc10007f03e81e40e2038), (43,0x34307102fc17007983c018208003f81f40c005a02b0150070011), (45,0x17c07983c01c007f03e81bc0c003b)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4910016c161c005b068d0016c2154005b08530016c202c005b06350016c08e4005b024b0016c08dc005b05e30016c1df4005b04e90016c1fc4005b020d0016c11f409dd000d815180036093a000d828b800360a26000d82f58003607be000d81e58003607ca000d82d9800361016000d82d8800360912000d8248800360b6e000d8285800360d32000d8424800360e06000d83cc800360a0e000d82818297a001300010004c126c001304990004c125c001302a10004c1454001304290004c0a7c0013087f0004c144c001305110004c0034001301970004c06640013019b0004c0024005b002d0019c16cc0067062b0019c231c006705eb0019c20940067060f0019c1e94006700110019c1474006709e10019c123c006702510019c277c0067068d0019c1e2c006702910019c09e4006704f10019c03540e49002d8004800b6001a002d80cd800b60332002d80cb800b6031e002d80c3800b60306002d80c2800b60a22002d8212800b60002002d8258800b6093a002d828a800b602b6002d805a800b60542002d8214800b610fe002d8321800b60b56002d828b800b60a26002d8285800b60a0e002d8281800b6105a002d827f800b60b62002d8244800b60922002d827d800b6005a0033800d800ce086a003380a4800ce00620033832d800ce014a00338137800ce081200338102800ce0a720033827c800ce0a52003384d6800ce007a00338346800ce0d32003380e8800ce04f2003381f2800ce0066004781fe8011e109e004784c781c4a006705130019c06ec006705170019c1244006705b10019c060c006704b30019c1454006704290019c190c006706230019c00cc008f01bd0023c24cc008f05c90023c0834008f039b0023c09cc0b2d003d8285800f60a0e003d8281800f609fe003d827d800f60a26003d8244800f60002003d8150800f60a2a003d8214800f6053e003d81ef800f600b6003d84ee800f612f2003d841c800f60066003d81fe800f6109e003d84c7828ba0067026b0019c1444006704250019c12740067087f0019c145c006705130019c188c006700850019c2354006702610019c12040067075f04c6400b60a06002d827f800b609f6002d828b800b6105a002d8248800b60a26002d8244800b60b62002d8288800b6084a002d8132800b60966002d8258800b6094e002d824e800b60a2a002d8214800b6053e002d843f800b60c86002d8238800b60bae002d83f5800b60e8a002d8131800b6005a00338311800ce051200338102800ce010a00338027800ce0b7e003380de800ce041a003382f7800ce0d82003380f5800ce08f6003380f481e0a00370513000dc1224003702a1000dc145400370429000dc0a7c00370511000dc228c00370609000dc231c003705eb000dc183c003707a5000dc277400370011000dc147400370251000dc27540037078b000dc276409e10011814c80046094600118236800460d12001184c2822ca0013000d0004c066c001301990004c060c001305110004c1094001300010004c126c0013082f0004c1264001304970004c14540013015b0004c144c001300110004c141c0013050b0004c16cc0013062b0004c231c001308250004c006c001305350004c00c40013065b0004c1474001306bb0004c24dc001302850004c13c400130009037a4006e0a22001b82128006e04ca001b828a8006e0852001b82898006e08e2001b82eb8006e127e001b83a28006e0146001b82788006e0eca001b849b814720023000d0008c0664002301870008c060c002305110008c1094002302650008c0004002305150008c056c002300b50008c000c0023065b000d400360a22000d8212800360002000d824d80036105e000d824c80036092e000d828a8003602b6000d805a800360542000d814f8003610fe000d828980036001a001182758004609820011805180046028a001180a480046002200338019800f60a16003d82d9800f60c56003d829a800f6118e003d82f5800f6104a003d8200800f60a3a003d8307800f613c2003d82e1800f602c6003d814281c52006700110019c1444006705150019c056c006700b50019c0034006704c10019c0524006701470019c0514006705130019c028c006704eb0019c1094006700010019c1274006704290019c0a7c0067087f0019c16ac006705170019c141c006705030019c20b4006704ff0019c16c4006704890019c1244006704fb0019c00cc007b0431001ec11c4007b0401001ec00f4008f01630023c059c008f05530023c1c4c008f026d0023c101c008f00070023c15dc008f05390023c172c008f04f90023c14a4008f09b10023c262c008f098f0023c16fc008f090d0023c0964008f079f0023c12040969003d8200800f608e2003d8289800f60912003d82d8800f60a22003d8212800f604ca003d824e800f60a2a003d80ad800f60852003d814f800f610fe003d82d5800f60a2e003d802d800f60bae003d83f5800f60ca6003d8346800f60a96003d8486800f608be003d822a800f60d22003d82fd800f60a3a0a548019c141c0067082d0019c1444006704250019c00cc007b0177002b400460a220011828a8004602b60011805a80046001a00118260800460292001180a28004604ca00118000800460936001184178004609320011824b8004605420011821480046053e0011843f80046000600118283800460a16001182d9800460c560011829a80046118e001184128004608e200118023800460a3a00118441800460e8a00118329800460fd6001184f08004610aa00108001c1274000705130001c20b4000704890001c000c007b03e3001ec093c0f4d000384168000e10aa00028006c1444001b04250006c0004001b049b0006c1264001b04970006c1454001b015b0006c02d4001b02a10006c0a7c001b087f0006c0034007b003d002ec16cc00bb062b002ec231c00bb05eb002ec209400bb05a5002ec014c00bb09db002ec147400bb09e1002ec094400bb068d002ec1e2c00bb0279002ec275c09e1) (ReplayFast.packedGroup 3 0x4df001ac09cc006b020d001ac00f4006b01c1001ac180c006b07d9001ac00d4008f038b0023c108c0149003d8035800f600ce0a528019c09e40067019b0019c06340067018b0019c1454006704290019c145c006700af0019c198c006704cb0529400b6094e002d8252800b60252002d8093800b60a46052e8004c0004001304b30004c126c001304990004c125c001305150004c056c001305110004c02d4001302a10004c0a7c0013087f0004c190c001305170004c144c001302650004c0024005b02a30016c067c005b019d0016c0034005b00030016c141c005b050b0016c16cc005b062b0016c231c005b08250016c1474005b09e10016c123c005b06bb0016c24dc005b09df0016c16c4005b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d001ac10d4006b049d001ac13fc006b04fb001ac21fc006b036f001ac14e4006b04f9001ac14a4006b0511001ac0524006b0191001ac063c006b0185001ac145c006b0491001ac144c006b0489001ac16c4006b04b3001ac12c4006b015b001ac02d4006b0429001ac190c006b05ab001ac06dc006b0205001ac09bc006b0033001ac1f4c006b) (ReplayFast.packedGroup 1 0x6b0001001ac1474006b03e7001ac126c006b0497001ac1264006b0841001ac128c006b0515001ac066c006b07a5001ac14b4006b))))
def a18 : List (Nat × Nat) := [(1,0x32e07101e60f104c01e80f006002000f8040011), (4,0x1c403f81f40c005a0200080032011), (6,0xe203cc1e008103d01e00e006002000f8040011), (8,0x38185f02f00f304001fc0fa0790388190078037), (13,0x31a07102f81780b803cc1e00c104001fc0fa06002d01580a8011), (22,0xeac71707981fc0e206f), (25,0x31a07102fe0c105882000fa07103700f804c01b), (26,0x6340e205fc1f00c1058827c13208003f81f40f007102b808003a011), (30,0xc680c105880ec05600b)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1001ac126c006b0499001ac125c006b0515001ac056c006b0511001ac02d4006b0517001ac144c006b05b1001ac1224006b0491001ac161c006b0065001ac2094006b02f3001ac18ac006b01d3001ac0734006b00350035c0ca400d703590035c1a5c0c110065828b801960922006582d8801960a2600658244801960b0e006582f8801960a1a00658284801960a0a006582808019609fa0065843f801960a2a006581298019610aa00658429801960d1a006580ec8019603ae0065831a8019605820065816d8019604f2006585218019605a600658032818ba0077001b001dc002400770001001dc126c0077082f001dc17c40077050d001dc1424007704b1001dc126400770497001dc145400770511001dc02d4007702a1001dc0a7c0077087f001dc190c007705ab001dc145c00770513001dc061c0077018f001dc06640077019b001dc00ec00d703c50035c0b9c00d703670035c278400d7082d0035c14fc00d7048d0035c0f4400d705070035c13fc00d7046d0035c109c00d701450035c1eac00d7050b0035c13ec00d707650035c0a2400d705390035c14d400d705e10035c188400d705790035c1d9c00d7086f0035c029400d705bf0035c09bc00d702110035c06dc0409003b80c8800ee0a2a003b80ad800ee0a22003b805a800ee0a2e003b8289800ee0b62003b8244800ee0922003b82c3800ee00ba003b8179800ee03a6003b80e6800ee0652003b81ac800ee0d46003b801d801ae0ba60608802ec144c00bb0489002ec16c400bb05f1002ec143400bb0509002ec141400bb0501002ec13f400bb0515002ec144400bb00b5002ec10a400bb087f002ec145c00bb0253002ec215400bb0853002ec1d4c00bb080b002ec18d400bb02c1002ec0b6c00bb0a43002ec15bc05a5001b80008006e0a2a001b80ad8006e0a22001b805a8006e0036005d80cf80176033a000c800dc002400370001000dc126c00370499000dc125c00370515000dc056c00370511000dc02d4003702a1000dc0a7c0037087f000dc006c00bb05b3002ec18ac00bb08c7002ec17ac00bb0825002ec276c00bb0057002ec014c00bb05a5002ec0a7400bb09e1002ec094400bb068d002ec17dc00bb0279002ec275c09e1005784638015e05420057828a8015e08520057814f8015e10fe005782898015e0a22005780cc8015e0336005783078015e0f4a005780088015e0d6e0057828e8015e13c2005781288015e13be005783468015e0bee005781488015e04f2005782788015e01aa0724800dc002400370001000dc126c00370497000dc126400370841000dc12c400370515000dc056c00370511000dc02d40037029f000dc145c00370513000dc142c00370507000dc140c0037082d000dc13fc00370489000dc1244003704fb000dc17fc0037001b002bc00d400af0057002ec0f7c00bb0537002ec182400bb05a5002ec277400bb0053002ec11c400bb005d0035c05dc00d701690035c275c00d708290035c08c400d704ed0035c0a4400d702410035c0e0400d704230035c019c00d703590035c1a5c00d706230035c17e400d706b90035c09b400d7025703984019e0a26006782448019e0b62006783218019e036e006783808019e040a0067812b8019e04de06e4802ec10a400bb07a5002ec26140b510057827d8015e0a2e005782488015e0a26005782448015e0b62005780008015e09620057824e8015e0a2a005780ad8015e08520057814f8015e10fe005783218015e0b8e005780ec8015e0ea6005783f38015e121a005780298015e1146005783f58015e080a005785168015e01e20057834b8015e02ca005780098015e0e22005782df8015e0b9a005781338015e036e0057847e8015e0be6005781028015e0d820057823b812d200a705110029c231c00a705eb0029c147400a704270029400d60a1600358283800d60a060035827f800d609f6003582ff800d60a2e00358248800d60a2600358244800d60b6200358258800d6093a00358252800d60a2a00358288800d6016a00358150800d610fe00358321800d60292003582ec800d609820035827a800d600de003582df800d6051600358419800d6036e00358361800d6040a0035823b800d6036a003580d9800d60fb20784800dc000400370009000dc140c003704ff000dc13ec003705ff000dc144c0037082d000dc12240037049d000dc14540037015b000dc10a40037029f000dc21fc00370197000dc06640037019b000dc00d40037001b002bc11c400af07eb002bc1d1400af0063002bc188c00af0289049a400d60336003580c5800d6030e0035827f800d609f60035828b800d6092200358289800d60912003582d8800d6000200358259800d6093a0035828a800d602b600358288800d6016a00358150800d608520035814f800d610fe00358321800d6086a0035801a8015e06d6005781ef8015e00b60057829c8015e13ba0057827c8015e0a52005780238015e06b2005783278015e10d6005781338015e0cc60057800f8015e041a005781ca8015e03c603a88023c1454008f019b0023c1e94008f01910023c0634008f018b0023c0624008f01850023c145c008f04910023c144c008f04890023c16c4008f00010023c12cc008f04b10023c056c008f05110023c02d4008f04290023c190c008f01cd0023c06dc008f08650023c0814008f026f0023c00cc008f04df0023c09cc008f020d0023c0704008f01bd0023c1f64008f03290023c0e04008f0a590023c25dc0b5100358288800d60292003580cc800d6031e003580c3800d609fe0035827d800d60a2600358244800d60b6200358000800d609620035824e800d60a2a0035805a800d610fe00358321800d60b560035828b800d60b8e00358346800d60ea6003583f3800d6121a0035801a8011e08da004782138011e0af2004783b38011e014a004784378011e04de004782df8011e036e0204801ac061c006b0001001ac1454006b0511001ac02d4006b03e5001ac00d4008f03610023c00ec0c9d) (ReplayFast.packedGroup 3 0x7b827a801ee0516007b8299801ee044a007b8035801ee0a6a007b8036801ee06a2007b834b801ee0c46007b80ea801ee0bc2007b83f3801ee0512007b8367801ee09ce007b8142801ee02f208008036c144c00db048d0036c12c400db04a50036c190c00db05170036c145400db02110036c073c00db01b70036c1b0c00db02050036c12e400db04770036c06d400db01b30036c081c00db07d903c2401ae0a2a006b80ad801ae0a22006b805a801ae028a006b8260801ae084e006b8289801ae091a006b8258801ae0542006b8321801ae0b56006b828b801ae0bb2006b82bc801ae0882006b82df801ae02aa006b8052801ae0422006b80db801ae04de0204801ac00ec006b001b001ac0024006b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x358417800d60be200358286800d60a120035824c800d6092e0035828a800d602b600358288800d6016a00358150800d608520035814f800d610fe00358289800d600760035801a801ee078a007b8173801ee13c2007b8416801ee0a7e007b8246801ee07a2007b8283801ee09fe007b8236801ee084e007b80a2801ee0a16007b827d801ee0982) (ReplayFast.packedGroup 0 0x35800d800d6001200358000800d60936))))
def a19 : List (Nat × Nat) := [(13,0x1c407801fc0fa06002d0100040011), (26,0x1c404001fc0fa06002d0100040011), (35,0xc685540e205fc1c00c104f826410007f03e81c40dc06002000c0040011), (41,0x7030e205f81f00f307802000fe07d), (43,0x7030e205fc2e00f307082000fe07d0388100030011), (46,0x38813a07983c41c20c103f81f4080018), (50,0x7101e60f107083040f404001f0080030011), (51,0x38812807b036018209f04c81a0060029), (53,0xba01c40bf03cc13208003f81f40f2057), (54,0x7101e60e106f033c13e099)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x513001ac1224006b0015001ac161c006b0009001ac0684006b0001001ac126c006b082f001ac17c4006b050d001ac1424006b0505001ac1404006b04fd001ac1264006b0497001ac1454006b015b001ac0a84006b0429001ac21fc006b0511001ac0664006b019b001ac2054006b0035003fc260c00ff04fb003fc13fc00ff0503003fc141c00ff050b003fc16cc00ff0535003fc231c00ff007b003fc290c00ff0045003fc072400ff086b003fc007c00ff02db003fc206c00ff02fb003fc109c0c19007b8146801ee0a2a007b80ad801ee0a22007b805a801ee0852007b8289801ee01da007b83ff801ee09ce007b8142801ee0d76051c801ac1454006b01a1001ac10a4006b019b001ac2054006b0199001ac0654006b0001001ac1264006b049d001ac125c006b02a1001ac21fc006b0511001ac074c006b01cd001ac28e4006b04fb001ac13fc006b0503001ac141c006b050b001ac16cc006b0535001ac231c006b08a9001ac13c4006b0939001ac1474006b04270306400560a2600158244800560012001580d08005600020015824d80056105e0015824c80056092e0015828a8005602b60015828880056016a001581508005608520015814f8005610fe0015801a800560d3e0015800a801ee1306007b817b801ee09f6007b806b801ee09fe007b8281801ee0a0e007b8285801ee0b66007b829a801ee13b6007b8029801ee01d2007b8238801ee11ce007b83bb801ee09e2007b8142801ee09da007b8148801ee0482007b8165801ee0132007b851a801ee0ba20724800ac1454002b015b000ac1444002b00b5000ac0024002b01a1000ac1a7c002b0513000ac1224002b0001000ac126c002b082f000ac1264002b0497000ac0a84002b0429000ac0a7c002b0517000ac005400f705ed003dc01ec00ff007f0043c13ec010f04ff0043c140c010f05070043c142c010f05b30043c14d4010f05eb0043c03a4010f08150043c035c010f09db0043c05d4010f07390043c0a14010f04ed0043c0a44010f07250043c12fc010f011b02e8401fe0a2a007f80ad801fe0a22007f805a801fe0342007f834f801fe0a2e007f8248801fe0a26007f8244801fe051a007f824d801fe093a007f824b801fe0542007f8214801fe053e007f843f801fe1472007f82df801fe04d2007f82fc801fe03a6007f849a801fe01f2007f8136801fe0dc6007f80d7801fe09d6007f8260801fe0b1e007f8051801fe013a007f8133801fe1452007f8268801fe1146007f80b3801fe0c1e05ea803dc068400f7028d003dc127400f702a1003dc0a7c00f7087f003dc1bbc00f70053003dc218c00f705b3003dc28e400f7050b003dc13ec00f70507003dc140c09fd0015828a8005602b60015828880056016a001580048005603420015834f800560a260015824480056051a00158000800560936001584178005609320015814c80056092e001582518005605420015821480056053e0015828b80056039a001583cd8005610ca001583778005604f20015800d8005609e2001580698005611ce0015829a80056114600158285800560bd600158283800561326001582d2800560a06001584eb800561166001580a0800560286001580bb80056112e0015800a8294a006b0513001ac1224006b0009001ac0684006b0001001ac126c006b082f001ac1264006b0497001ac1454006b015b001ac1444006b00b5001ac0a84006b0429001ac21fc006b0195001ac065c006b0199001ac066c006b0815001ac00d400f70983003dc0bdc00f704fb003dc035c00f707a5003dc13fc00f70503003dc141c00f7050b003dc16cc00f708ff003dc14d400f708c7003dc183c00f70011003dc273400f7073d003dc147400f704f1003dc0a1400f704ed003dc0a4400f70241003dc1c9400f700990165400d600120035828a800d6034200358214800d603360035840a800d60332003580cb800d6032a00358289800d6091200358000800d6093600358417800d609320035824b800d605420035828b800d60a220035801a801ee0bda007b803d801fe0a6a007f8451801fe0a16007f8463801fe0bd6007f8283801fe01ae007f8307801fe0f4a007f8281801fe0e4a007f8008801fe09fe007f8148801fe0a3a007f827d801fe09da007f82df801fe050a007f807c81cf200f7019b003dc066400f70197003dc065400f70189003dc144c00f70489003dc068400f70001003dc0a8400f70515003dc22a400f704f1003dc01ec00ff0231003fc13b400ff0291003fc090400ff007f0043c13fc010f05030043c141c010f050b0043c16cc010f05eb0043c035c010f060f0392401fe0a2e007f8248801fe093a007f8150801fe10fe007f8289801fe0a22007f827d801fe0b96007f851c801fe0846007f82fc801fe0d72007f8136801fe04ae0730803dc068400f7028d003dc127400f702a1003dc0a7c00f7087f003dc144400f706ef003dc218c00f70a39003dc13ec00f704ff003dc140c00f70507003dc142c00f705b3003dc231c00f705f7003dc109c0c1900358004800d60a2a003580d0800d60852003580cd800d6102a003580cb800d6032a00358289800d6091200358146800d6000200358150800d6053e0035828b800d6039a003583cd800d610ca00358377800d604f20035800d800d609e200358454800d61146003582f5800d60c1e003584ec8275a00370513000dc122400370643000dc16c4003704b1000dc06dc00370205000dc07340037049d000dc12940037087f000dc145c00370231000dc25cc003704ed000dc271c00370241000dc135c003704b5000dc1e14003701b103604002600020009815080026053e0009843f800260012001b800d800d6006a007b80ce801ee0076007b84f080f4200770513001dc0674007706b7001dc0a8c00770001001dc14540077015b001dc1444007700b5001dc145c007705b1001dc124400770065001dc18d400770849001dc084c007702f3001dc0e54007701fb001dc07d400770863001dc1e6c1511) (ReplayFast.packedGroup 3 0x49d0043c17c4010f050d0043c1424010f05050043c1404010f04fd0043c21fc010f02c50043c14ec010f05310043c14a4010f05150043c10a4010f029f0043c145c010f04050043c28b4010f08810043c2134010f025b0043c003c010f00130043c0bbc010f06030043c0b4c010f02550043c07e4010f02450312401fe0342007f8000801fe0932007f824e801fe092e007f8150801fe0a2a007f8214801fe10fe007f8288801fe03a6007f80e6801fe1472007f827d801fe09fe007f8281801fe0a0e007f8285801fe0b66007f829a801fe118e007f8074801fe102a007f80ba801fe02f2007f8452801fe09e2007f849c801fe0a3a007f8213801fe01b2080e801ac145c006b0491001ac16c4006b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15828b800560a26001582d88005609120015824880056002a003582c3800d6006a0081834f8020600fe008184c18020609f60081827f802060a0600818283802060a16008182d9802060a6a0081846380206102a008180b28020602ce0081804380206008a0081807c802060102008b82608022e05b6008b80a28022e1036051c8043c0a94010f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x15824d80056105e001582f8800560a1a00158284800560a0a001582808005609fa0015824c80056092e0015828a8005602b60015828880056016a001582148005610fe) (ReplayFast.packedGroup 0 0x560012001580d0800560002))))))
def a20 : List (Nat × Nat) := [(4,0xe201fc0fa06002d0100040011), (10,0x1c406081fc0fa05a0200080030011), (13,0x7101f20f3064830413e099), (29,0x7101e20c104081fc0fa0600200080030011), (61,0x1dac38817c07983c40fe07d030815c04001d), (63,0x36d07101e20c105082640fe07d0308158040011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf82888003e016a000f81508003e0852000f814f8003e10fe000f82f58003e00ae000f83078003e1062000f81798003e0a6a000f82858003e0a0e000f82818003e09fe000f84ee8003e09f6000f829c8003e09f2000f82948003e008e000f82f18003e06b2000f807d8003e0fde000f80218003e0136000f80518003e013e000f82bf8003e0e52000f81398003e003e000f83568003e0752000f85208003e0cba03808004c066c001301850004c144c001304890004c16c40013049b0004c125c001304990004c21040013049d0004c1454001304290004c21fc001305170004c16cc001305370004c142c001305070004c140c001304ff0004c13ec001305ff0004c1d4c001307e70004c181c1219000780008001e09360007828a8001e02b6000782148001e0a2e000782898001e0a22000784178001e0012000781468001e0342000780438001e0b62000782448001e09220007800a8001e04ca000782128001e004e000780038003e0b0e000f80458003e001e0029840a800a60baa0029806d800a60802002980b2800a602c6002980bc800a6100a0029838b800a60062002981b0800a60052008d80e4802360eaa03328007c1454001f015b0007c1444001f00b50007c0684001f069f0007c126c001f082f0007c1264001f049d0007c125c001f05350007c228c001f050b0007c231c001f05070007c140c001f04ff0007c13ec001f051d0007c00c4001f017900074022e049e07a68007c0684001f05150007c056c001f05110007c02d4001f087f0007c0514001f07ab0007c1304001f00ed0007c03e40109000782888001e084a000781328001e0a2e000782488001e0a26000782448001e0b62000780d08001e051a000780008001e093a0007828a8001e02b6000782148001e10fe000783218001e0116000783d38001e001e000780748001e102a000784d58001e0baa0007806d8001e0802000780b28001e02c6000780ba8001e019e000784028001e0e760007838b8001e07b2000781ae8001e051600078003802360052008d81c2802360eaa008d81978023603920a128007c1454001f015b0007c1444001f00b50007c0684001f069f0007c1094001f00010007c126c001f082f0007c12cc001f04990007c1274001f02990007c125c001f04290007c0a7c001f087f0007c145c001f05130007c14d4001f08a30007c142c001f05fd0007c17ac001f05070007c035c001f05030007c13fc001f09dd0007c13ec001f05390007c13e4001f008d0007c0594001f01630007c059c001f01610007c05a4001f016b0007c05c4001f000f0047c188c011f008f0048c16fc012300f90048c1dbc01230a370048c13ac0123076b0048c0fec012300af0048c1744012308390048c14a4012305a10048c261c1335008f83218023e0a2e008f828a8023e04d6008f80de8023e041a008f81398023e09be008f81fd8023e0aba008f83c88023e07e2008f81f781c62001f05150007c10a4001f05110007c03b4001f03fd0007c213c001f07110007c1d7c001f070f0007c0fec001f000f02b2402360a2a008d828880236016a008d80ad802360342008d82d280236084a008d814c802360946008d8150802360852008d814f802360a26008d83d2802360c1e008d82dc802361166008d82648023609d6008d808180236022e008d83ed802360146008d839180236083e008d809f81c52011705150045c056c011705110045c02d4011701a10045c1a7c011704250045c0a34011700010045c10a4011700530045c228c011704710045c2054011709ab0045c036c011701790045c200407c9002780008009e0936002784178009e0012002780438009e002a002781328009e0a26002782448009e0342002781468009e0a2a002782148009e0a22002780cc8009e03360027840a8009e011600278013802361146008d8463802360062008d828e80236049e07a68018c1094006301a10018c037c101d002780008009e0936002784178009e0012002780438009e0a2e002782488009e0b62002782898009e09120027800a8009e0116002782c38009e0332002780c38009e0306002782888009e084a002781328009e0342002781468009e0be2002782868009e0a12002782828009e0a020027824e8009e0a2a002780ad8009e016a0027843f8009e01ea0027840c8009e0d42002780188009e13fa0027832d8009e135200278013802360e56008d8042802360a82008d83c48023603f6008d81b0802360c9a03328045c1454011701a10045c10a40117019b0045c2054011701990045c065c011701950045c144c011704890045c0a34011700010045c126c0117082f0045c1264011702990045c125c011704a30045c0a840117029f0045c14440117008b0046c14d4011b08a30046c142c011b08c70046c17ac011b05070046c035c011b07a50046c183c011b05030046c0044011b04ff0046c2774011b051d0046c13ec011b09790046c1c94011b07230046c20e4011b02910046c0a4c011b01170046c0474011b04ed0046c22cc011b05cd0046c0a14011b010f0046c1914011b05cb0046c1e8c0c45008b80c38022e0306008b80d08022e051a008b80008022e0a2a008b80ad8022e0a22008b805a8022e0a2e008b807a8022e1032008b83508022e0062008b83b18022e1352008b806b8022e01a2008b80138022e04c2008b81978022e07aa008b83958022e06ba008b80e482352010f01a10043c1264010f04970043c1454010f015b0043c1444010f00b50043c0a84010f04290043c0a7c010f087f0043c2784010f082d0043c0f44010f05070043c11b4010f04270043c142c010f00810043c1a7c010f05350043c2054010f00d90043c05e410010081828880206028a008182138020603420081824c80206092e0081828a80206033200818430802060c1a0534801ac20b4006b0507001ac142c006b05b3001ac1444006b03d1001ac0514006b0427001ac1454006b0429001ac0f2c006b0053001ac217c006b0199001ac066c0021) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5bf0007c188c001f06990007c06f4001f020d0007c09cc001f04df0007c1114001f04e70007c219c001f05df0007c0f94001f02930007c0474001f0a4f02e64002600020009828a8002602b60009828880026016a000980048003e033e000f80ce8003e0076000c8004c066c001301850004c145c001304910004c144c001304890004c16c4001300070004c0004001305150004c056c001305110004c02d4001304290004c0024001f05870007c0194001f02f30007c074c001f0607019440026000200098003800260012000f82fe8003e0336000f80cb8003e0312000f80c38003e0a26000f82448003e0b62000f82198003e0872000f82168003e0932000f824e8003e092e000f828a8003e02b6) (ReplayFast.packedGroup 2 0x1f05170007c1244001f05130007c1224001f05b10007c126c001f04970007c1264001f08410007c12cc001f05150007c056c001f05110007c02d4001f04290007c0a7c001f06430007c16cc001f05370007c142c001f05070007c140c001f04ff0007c13ec001f))))
def a21 : List (Nat × Nat) := [(3,0x7100fe07d02d0100040011), (4,0x38817f06081fc0fa0600200080030011), (7,0x1c0838817c09d03cc1e00c104001fc0fa06002d810003c01c), (24,0x5e00fe07d03c818406e019), (26,0x1c407c03cc1e00c004001fc0fa040), (64,0xdb46af0e205fc1f00f303f81f40f2061), (69,0x3e41e60f10700304170098)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1382898004e0912001380038004e00020013824d8004e092e0013824c8004e10820013828a8004e02b6001382888004e016a001380138004e02ca001380b38004e02ee001380b48004e12fa00138009800a60a6e00298179800a607be002981ac800a600a6002982d2800a6039a0029800d800a610ca00298278800a604f209d68009c145c002704910009c144c002704890009c16c4002700070009c0004002705f10009c1434002705090009c1414002705010009c13f40027087f0009c004c005304ff0014c140c005305070014c142c005305b30014c014c0053085b0014c1a641465001383468004e04f2001382898004e0912001382d88004e09620013824e8004e0a2a001382148004e10fe001383218004e0a2e0013827d8004e0bfe001382df8004e0ea6001380db8004e0fce001381028004e121a001381378004e01ce001383dc8004e007e0013838d8004e082e0013820d8004e04c200138009800a60b9e002983ca800a604ae072e8013c126c004f04970013c1264004f08410013c1454004f015b0013c1444004f00b50013c10a4004f029f0013c009c005305370014c016c005303df0014c13ac005305a50014c110c0b710027828a8009e02b6002782888009e016a002781508009e053e002783468009e04f200278013800a609f60029827f800a60a0600298283800a60a16002982d9800a60bd600298029800a60b4a002984ed800a60f4a09d48013c144c004f04890013c16c4004f049b0013c125c004f04990013c2104004f04a70013c1274004f04a50013c128c004f05150013c056c004f05110013c02d4004f04290013c21fc004f05170013c17fc004f05c70013c1d4c004f07e70013c2434004f00e70013c1d74004f04e70013c219c004f046f0013c0f94004f051d0013c045c004f052d0013c1694004f03e70013c148c0a5d00098003800260866000982168002600020009828a8002602b60009828880026016a000980c280026030e000980048009e1096002784a58009e003e002780078009e033e002780ce80032003f0517000fc1244003f0513000fc1224003f05b1000fc17c4003f050d000fc1424003f0505000fc1404003f04fd000fc1264003f049d000fc125c003f087f000fc161c003f0085000fc13ec003f04ff000fc140c003f0507000fc142c003f0535000fc20c4003f0855000fc075c12f5000f80cd8003e0332000f80c88003e0316000f828b8003e0922000f82898003e0912000f82d88003e0866000f82168003e0966000f824c8003e092e000f828a8003e02b6000f82888003e016a000f81508003e0852000f814f8003e0c86000f80078007e118e001f82f58007e0f4a001f83078007e0022001f828e8007e002a001f84188007e06b2001f81948007e0a6a001f83268007e037a001f82858007e04f2001f81068007e0a0e001f81398007e0a06001f826f8007e088a001f83318007e0066001f82dc8007e00b20a52800ac1244002b0691000ac1a6405f9) (ReplayFast.packedGroup 4 0x29828b800a6092200298289800a60912002982d8800a6096200298257800a60a2a00298288800a6016a00298014800fe07ca003f8348800fe04a2003f834c800fe0e0a003f8197800fe06ba003f8278800fe01f605da8014c1a34005302790014c144c005304890014c16c4005305f10014c1434005305090014c1414005305010014c1454005305110014c02d4005305170014c00a4007f0251001fc16d4007f0033001fc1c0c007f0799001fc13ec007f0543001fc16440a89003b828a800ee02b6003b8288800ee016a003b80a2800ee0f56003b822181302006705170019c1244006705130019c1224006705b10019c1274006705150019c1444006700b50019c21fc006706910019c1a640067090d0019c16fc006706a704be400a60a2a00298288800a6016a002980ad800a60b4a00298252800a609360029824b800a6093200298420800a60946002983d2800a60a5a00298297800a6094e00298014800ce088600338275800ce098200338016800ce028a0033828e80f9a0053015b0014c10a4005304e70014c21e40053051d0014c0f9c0a45001380008004e0a2a001380ad8004e0a220013805a8004e0026002980cf800a6033a0029801d80032002700090009c145c002704910009c144c002704890009c16c4002700070009c0004002705150009c056c002705110009c02d4002700130014c161c005300650014c0bcc005301d30014c0734005303290014c0d64005306a704be4004e0012))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5030021c137c008704470021c13ac008704e30021c1744008705a10529400fe0a2e003f8248800fe0a26003f8244800fe0b62003f8259800fe0936003f824c800fe092e003f828a800fe02b6003f8288800fe016a003f8214800fe0c86003f800a800fe00a6003f82d9800fe0a16003f8283800fe0a06003f827f800fe09f6003f8311800fe0b7e003f80de800fe041a003f8139800fe09be003f8223800fe09d6003f8260800fe09c6003f8095800fe028a003f82d7800fe12c603dc8014c126c005304970014c1264005308410014c14540053015b0014c1444005300b50014c10a40053029f0014c00a4007f0537001fc0f7c007f005b001fc1694007f04eb001fc110c0b710029801d800a604ca) (ReplayFast.packedGroup 1 0x8705350021c1934008701bd0021c142c008702790021c0834008705070021c09cc0087))))
def a22 : List (Nat × Nat) := [(4,0x1c40bf83040fe07d0300100040011), (7,0x1c40bf83cc1e00c104001fc0fa06002d810003c01c), (9,0x1c406081fc0fa0600200080030011), (10,0x1f20f3070830417c0bb05c010003c01c), (15,0x3880f307883040c005602a010003c01c), (19,0x1c40bf05f01e60f006082000fe07d030016c080018), (20,0x38817e0be03cc1e00c104001fc0fa06002d8100040019), (25,0x5d00e205f81f20f3070830410007f03e816c080020), (29,0xe205f82f808003f81f40f205b), (31,0x7102fc13a07983c01c20c104001fc0fa07102d810003c01c), (33,0x70336d05f827412c07d03cc1ac0d406082f81780bb05c02c813e09d04001fc0fa07a038816c0ac05402000f807803b)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1374 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 11, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1374 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<75) : outRef i%2≠0 → outRef i/2<1374 ∧ newAt (outRef i/2)=i := by
  by_cases he0_1 : i<64
  · have h := routePg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := routePg1 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<75 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<75 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<75 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<75 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<75 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<75 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<75 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<75 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<75 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<75 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<75 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<75 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<75 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<75 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<75 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<75 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<75 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<75 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<75 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<75 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<75 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 30, newAt (1344+i.val)<75 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1374) : newAt i<75 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_11 : i<704
  · by_cases he0_5 : i<320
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
        · by_cases he3_4 : i<256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
        · have h := newPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · by_cases he6_7 : i<448
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
      · by_cases he8_9 : i<576
        · have h := newPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · by_cases he9_10 : i<640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
  · by_cases he11_16 : i<1024
    · by_cases he11_13 : i<832
      · by_cases he11_12 : i<768
        · have h := newPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
        · have h := newPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
      · by_cases he13_14 : i<896
        · have h := newPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
        · by_cases he14_15 : i<960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
    · by_cases he16_19 : i<1216
      · by_cases he16_17 : i<1088
        · have h := newPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
        · by_cases he17_18 : i<1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
      · by_cases he19_20 : i<1280
        · have h := newPg19 ⟨i-1216,by omega⟩
          rw [show 1216+(i-1216)=i by omega] at h
          exact h
        · by_cases he20_21 : i<1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<8418 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 11, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<8418 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<75) : outRef i%2=0 → outRef i/2<8418 ∧ wantedMask i=rootMask (outRef i/2) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H2_R2_H2_R2_H1_R2.H1 := by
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
