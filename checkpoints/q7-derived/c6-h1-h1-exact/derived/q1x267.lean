import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2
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
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x159411050313ac4e8409d0f8c09f4e1c415108807e01f441601e93e44ef138600353d24ead3a00c30095025809704a409c02f538501341af01d407301c810904201a2067819d4e1000a00b015a056402900a00ff03f00fb03e538303780d6033000403500c903140c401ac0660188019 else 0x4ebd3a302a481f02a80ab02b40ac4e2c844021c84f0218846020c845521d45350bd3e84e2800f4e24793196030314e47340c2030714f053b0be0655195030114dd46050fd40e4f513ae1ccc17f0600405061818206041a9107543e50353d34eb53a204bc3e704e81664e2056b15b0113) else (if page < 3 then 0x4e34a6708e031c0c508ed0c5c9a70c588e90c448e80c64a330c608eb0c488ea269831526948e753214a851d546350453d64ec0a34062818e063418c06d484b21341b324381b6212547451894104f553a426a013d2080144050016d242c16f4e30910047490c046c90a2425473510140f else 0x1d854f14e3cbc01cf4a371d047372bac73b1d0ca3b2bb873c28d8aea53ed4db532d4ab51e146651154144f60556240055915d891715c54fa536947751954444ec4408102440d103042e2154427109842c10ac85253654c952a5476519144350493d74e954eb526945550c938e0cb948f)) else (if page < 6 then (if page < 5 then 0x4fc13c74e514f34e4c2920ca03220c903270c9832033c4cf04f6d3b436681cb0728d9b0704c973454d14344cd914f693a8509539234494fd51a14474ecd3a733ec0b40388c6803814244e4408c32314f252414234e4004031a4c6753f14dc5331479519d4464f653b24e987581d64a47 else 0x55a9561553552a546550c53fd4e252c547e51b144b50693dd157557a53d54274e5454a153c54933e8cf7153854833e55695531529546150b53854d052c147d5129419103956054a14fe53814af51ad4494f713a90fad572555954354d952353d14ed52f549e524548b51614365099402) else (if page < 7 then 0x53914d252cd480507082356a15a0564557d55d955a551d53a53dd4ee53054a1525148e517143a50a54064fd13cb4e61597562558554ad500538d47f51b53de4ed477b1ddd57c524d397358874a1d307471d387481d3c749366474b1d3557b53d949250a13963498665199c66a1990669 else 0x3670a4436795b655fd4964e68e9826cc9b63580e6326d15b0566956d559152e547551053994d4520944e50793df24055b555f94954e64e8023d88f523ecd0033f4cff33f95af566558a55b155054b551c543d50253954d352d148151b944d50753b620f1598558d54f54b151b5439501))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x4f84b122c40b0b2c34b0c37dd5b956094f8525d39d2bd0af82bd4af73790af957155b856b15a4560553e53154a550293cf4e70dcb571d5bf56ed59b562d5865479503539d4d552d548351bd41f4f813b736d0a55293ca542948a5037255b7560142a4e6ca4128f8a3f29000013680a42 else 0x545150653a94864f893b94ea8bb82ed0bb22ec4e243894e27575d5d257255c156f559d56355885481505535d4854ee0ba32e80b9e385ce193a6d5d456e958353e549850ad39e37f4b8b2e34b8a2e30b8e38215d157215c056f159c563158754c151f544950453a14d652114705141420) else (if page < 11 then 0xfb02de0b7c2e30b8504d3e20f863fcd03740b0f653d8d021407501b3d80fef3fb4fea3fa00f83ef8fb902dc0b83f30fbf3ee8f583d54f803df4f7c575558450b139f2fccc2e30bcc3030ccc373b20c3130d0c383960ec930e4e593b28f0157615d357295c256f95b4567958e54c9521 else 0x40111e123788e523808e22384fd13f50fd246c8f9d46fcf9c46dcf9a46d0f9946cc8241df47811e0108b44590804519084444507d4561086444d07e444072444c8644191464d1920646191d13315890013ff8ffd3ff052514d452714b85293f18fc53f1c4101048f9343e0f923e450f4)) else (if page < 14 then (if page < 13 then 0x4879211457123a4965163484123944a4b782dd0b702e64b9543c0ad92b88ade2b70b002be8a752970a594271091474909042551fb473508e4731098482d1d0423d1cf47e5093472ca2628a8a2826609a2266499d266899b40bd1e4478090224189032415009402100740191e540151e2 else 0x383d14f453914d4b9cdef44a1120449d121429d0a4428d09e42990a54bd10a24b7d2de4add048362cd853618d893694da441c50704ba4d493528d4d40ed03a4a690394a610384a5900d402d2cf4b392934a9cfa031ecc82320528f45c8c1d30a0c223080c1f307917d3120c4c313917a) else (if page < 15 then 0x496d2604cd525f4cdd36c3bf8efd3be924e4cad3294d9123f490d32248f92444c9135e3b7cebf3b08ec148a12294d853723a792164c052fd4bfce91480d20048092084bbd2014bb4e864d88e7a39d4e7647691d9477d1d7476d1d847791dd393ce4d3870e2045b12f74be516b3840e0b else (if page < 16 then 0x3a70e8f3a10e7439a4e5a38a8e1a37f0dda3728d613470d01327cbcb2eb4b1e29f4a7429189b724708fc21688371e7c75019ac57b1540434100432a073017e049c0e90248f463d112814a092844dd92834a153774a193784e04f3d3ce8f393ce0f373cd93453cacf293ca0f273c9533e else 0x12445081128e410f403cf38e83d238c03cd0ee8cbb2fdc3ab282838b25e037e188c350141c2bd0af02bb0b002ba0ae42b00a882980a24270098425209242bf08bc2060af81d92e1caed57755dc4bc4d8e4a20c5c49e8c2a4954b7a48d4ae43d2cf403cb4f0b3c08eec3b90ede3b40ea7))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x25a895c255094824e0923233c8ad225c879390880838fce3b2028e3120147f532f0bf81f98a0b1f189791ee46f11b9c6d41b086b318f863618b06221884620189461f187860617f85f217805ca16ec5b1189059a146c5101418505140c50913fc4f413a44e1133c4be12c04a81284499 else 0x38e0e4338d4e4038d0e3c38bce2e38b4e3238acd643520d2f337ccd93348cc532e8cb932f4cb632d0caa2fd8bf52fd0bf92fc8bf12f8cbda2f60bcf2cd4b212b58ad32b3cac62aecaba2af8ab72aacaa12a60a8d2824a082818a0c2810a0327ac9e3275c9be25dc97625d497a25d0973) else (if page < 20 then 0x585d6165b656155b616145b5d6135b596185b54825583160b58296d458256d358216d258356d11e0960057fd6d057f96cf57f56ce58056cd158d5f85b315f75b2d5f65b295f95b2441457d15f357c96c857d56c70fb55e8579d6c657a56c5066d5e557996c405515e102ecf0e38f4e39 else 0x59096f759056f659016f558fd6f45bccb1458ed63a58e56f258e16f158dd6f058d96ef58d56ee29d96345bb56335bb16325bad6315ba96305ba562f5ba16e729756e658996e558956e458916e3588d6e258896e1589d6e0241d6df587561c5b7961b5b7561a5b716195b6d61e5b68843)) else (if page < 23 then (if page < 22 then 0x59a571759a1716599d715599971459957135c48d055981711597d710597970f597570e597170d5c30c875c2d65b5c2970959697085c1d70631696555c156545c116535c0d6525c096515c056505c00bbf59396ff59356fe59316fd592d6fc59296fb59256fa5920ba559116435be56f8 else 0x5aa173b5ce96a73a596a15ce56a05ce169f5cdd73639ed7355cd17335cc97315a417305a3d72f5a3972e5a3572d5cb0e225a3172b5a2d72a5a297295a257285c9ce115a117265a0d7255a097245a057235c88df05c857205c7d71e5c756755c716745c6d6735c696725c656715c60dbc) else (if page < 24 then 0x5d5465257f175457ed75357e97525d4575014d95f057bd74f57b974e57b574d57c574c0cc55ec57ad74b57a974a5d242ec578d5e25d215e45d1c0f7577d5e05d1805e57780163d1d6be5d14f095ae97445ae57433ba56b75d096b65d057403b816ad5cfd6ac5cf96ab5cf4ea25aa573c else 0x58f17795de17772b8d7765dd57745dcd77258b977158b577058b176f58ad76e5db4a2d58a976c58a576b58a176a5da5768268d6215d9d6205d9961f5d957645d8c8e658496115d896105d8560f5d8160e5d7c7a1581d75e581975d581575c5d6d75a1cbd6045d656035d616025d5d756))) else (if page < 29 then (if page < 27 then (if page < 26 then 0x5e80ddd59ed67a5e7d6795e7967859dd79c5e6cdcd59c179a59bd79959b979859b57975e58d8d59b179559ad79459a97935e49791353d6645e416635e3d6625e396615e3578c33ad78959657855961784595d7835e0978130a56475e016465dfd6455df977d5df0b7958f977b58f577a else 0x5ad16b35ef4ed15ac57bc5ac17bb5abd7ba3b1d6a55ee56a45ee16a35edd7b63a1d69d5ed569c5ed169b5ecd69a5ec8e6b5a657b15a617b05a5d6965eb97ad39756955a517ac5a4d7ab5a497aa5ea4e535a217a85a1d7a75a197a65a157a537fd6805e9167f5e8d67e5e8967d5e8567c) else (if page < 28 then 0x3a30e8a3a20e64397c7a039bce043800432378cdd431ccdcf0cc0dd21984ba919809ac2dfc65f26a4b7d15188f22c6454423c4ae9150c8ef2b9c3ea0ffc8360fe0b1c0fe88310fe483029e8a7929dc82f00e88290fdc0330fc007f01a802e006806d3cf96c05f04f2c5af17c05efcf00 else 0x452126645291fe496114947f5257447924d44751d544710db43b91b0439d26b43a91ac43a51ab48c922e4694f6d468d19346451903da50e23da10e0432d0b542c10af40090003fdcff43f9cf9f3e54f8c3e08f7f3decf6f3da8f663d90f5c3d690bd400cffa3e14f5d399cdd73998ee2)) else (if page < 31 then (if page < 30 then 0x595964f3d30006267d012576c8fd0c68bae33bd5da4c6978b5e297885e1d7864df52334ded37a4de51f547d136a47cd1c647211c74ac93594d4118e467d36b4d7535a4d511404b6113f443131d4c6d0ed4c490ac43653364c8d31e4c5d30f3418d02340cd043220c853218f51452d1ff else 0x2670b064ae918b3d390dc46301193d3cfe428b83e50b9d1ce3d3448026901352808406294ca05281c52f2374f2e11acc19238cc1b14b41303c20f213c7c52b04d08392c3cf182fb87782ed4b0e050d0df0bad07c5b096c15af56b55ac96a65a796c35afd6bb5ae16ae5aa96a25a45676) else (if page < 32 then 0x49f01f92e3cf3333600490128a3a446c2ff0bccb733c78cb34114f79311031b4ad482602901422bc8fb04b745384634f3420e918f42acbcc3de0995156809323c108d02680773c4d0464330fac0250a733e990d71d452ec1010d6319785531db41830fa4b05100cf2a0288c532bc4821 else (if page < 33 then 0x10002e60c2ca9e000029e3f842250c08b760bd82f51ce87910b6ca662dd4b883070b9c33a51ca47b030a190866d3374ce8089111f337066c3344a4b410064e00dd2b61cf901c14d07313068cd54988faa3340cd72e08ccf443cfe23cd459028c863f1cfc58f013c32b1084b0a0610f3c else 0x5f0875c336c2232c9c76e0a8cc2c2c611653f8c2ef1d10ce01e405550c3cf50))))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x7e0a2c27a84b308220c3c16e8247045a0884030805f05060d4c30380390142095407b826b0136014404b802d02a2011c1078a570a5612c4234844707e60f8c1e1832d061a0b6c13b82450456087c0fd817f022603bc069808700de011401780190696103c13d81290306035402d852d0262008c0e1802b else 0x36203b40a302d5026c073410a81e3009a08e42658425066e098411d8209036e051c07f80ad012601e402b8003148604ec1028021013c01d400f802701280248037006c09e609240008207024a03f4048807700aa0a840c78a4500500d6c23583f5078a0cbc18882230302037c06e80db01b201740038321) else (if page < 3 then 0xb8816e02db01cb023604f412e81bd03aa10705288a4f003a04ac4cb817b047a0c4800001b3010a096418401bf0156038c2e58284020202e405a80b7011e165c02582130026094009080bf072211fc213833904c6092c10581cf0292049c057809500b20f34171801b03222e042e7888902d205700798148 else 0x2a29545268a49096a11bc22983f7078e0db4198831505c20a7414d8299052e0a54148828f051a0a241438285050209fc13e8413030a0d8c236831305be09e411281fd031a062c0c4818701ae0a4c32c0656035e184813980f90c1418102518600013200a42f105e00bb8176851a87010ba417302e505c8)) else (if page < 6 then (if page < 5 then 0xbb20b1426b849708760d1c16482b3053e0b0c16082bf057a0aec15c82b7056a0eb42de8103037617f431d862d09aa125421c834505620abc15582a9054e0a9415184d1091a10d41a08241042e077c0e0819f033a066c0cc8197032a064c1c082ad0742032c179813702c6014c08a86090c8a18d409a81b9 else 0x11a227c3b886690cf619cc17c84d9093210f41a482ff05fa0bec17582f705ea0bc417782ed058e0ba417383cb071e0dd433586850d0619f433a83050422100c1668167046a2a8810688cd018229c00f280a5045e04bc3a28a6b14c6264c5340233063603140b2803514de29940ac885e039202ec4cf861b) else (if page < 7 then 0x69e0d3422289bf0d0219e4338864f02ee3b8076f02651da83b38766092b03c2079c0318ea61d48055c18b81d11d08002c01e8e7e006639f000880651cc405cc47b8005136226b472d07c9150a2a0c53e8cae04a6140c12781db045229a45308a5d1940038464f0c9c193032582908c841904320063f0bf6 else 0x93a11041d883ab07520e5c1d283a3073e0e741cd8399071a0e541c9868f0e261c4437d86e30da20e1c26d849b087e0e2c1c482e5070a0e0c1bf837d06f60de41bb90440d2e1c0c37386d9002e2a2c5408a7b14ee29cc25b8471082a0fe41e4837306e20dbc1b5836906ce0d941af835d06b20d5c1aa8351))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x292c5240082947a28e8170c5558aa70ae2095c2df85a90fce05845508a99152a4d0899e132e06660094075874710fe20ac40d87e10eda0f7426f849f08860f941f083df075e0f6c1ec83d707aa0f4c1e883cf108e20943fa91fe23f805d403d8a9b13ae274c5518a9d13d21c1437986e10d961a2c1d384dd else 0x2e085bd80fb8ac1151e2a34b7616ea2dcc2b24561964e018e042449f892511da22c4b1116142c2408dc07d960e013e57900d387952b9420542db85a30a6216042c695ba0e4e02f444188a5124e258c4af895d12a224cc478896512c2254c49d88fd119604cc03e8179028a21ac41488190fba1d3c39e88c5) else (if page < 11 then 0x7760cfc19a831d01862dfc56f8adb15aa0024cd809cd138e270c4de82311262231c4e889c913aa22acc44082d0a36080c5638abd15726118c1c1834001a003c10081e9136a26ac4d2899d132a262c0d28a07136e26bc4d389a113322634ba117382e6c26e44d989a91346266c4c7898702e25c78072816d else 0x9fe138450189fb13ea27c45988b2b163e2c645968a05140227f44fb8b8b16462c445848b2516362c5c5898b0b16062bf425d84b908b6115c22a8451089e11342258449162a2c344f589e713c6277c4ed830336d41194da803fb14e22bc45739b1816f62c1457c8af315d624d457a8aed06860cec18f8309)) else (if page < 14 then (if page < 13 then 0x3de097c5188b7d3bd817241378a3b146614945c78a4103ea28fc51c881d16e22dac5c38b6316e62db45148a23143e2b2c5178a25145a289c50c8b8316ca2d6c5aa8b69142a1424277847317122d745a28b5f16ae22743a48b51168e2cf459c8b4f16962e3459f8b29019e2d0455885231426283c50b8519 else 0x3d6045d0450043407080c829da022048614d4fe5050d02de141cfe3011d0aae056cfb0010b02fa7d50fa9059f3e9c1624027806d118208fc308883b3de414dc27e81550b62159c49b9ea00afe0d841ff845f01ea043425f815f019214a45bc9e783cec79a8f331e643cc41f8c5ba9e3c11861b0c3d388bf) else (if page < 15 then 0x14169241246248a0b769209240081708ee8f602f5a39412ce076518d051d02328c50053822745d08b9916801ff45948af8386870f0aea124c479870b067a8a8007886ff447c88d82c985b90632171c0ae900d443c166c2d684bd00e603350ae215a42a801c40b5a136426884904c28539420c158507f00d1 else (if page < 16 then 0x148e28f45158a21143a147c5088a0d07d628244ff89f913e627bc4f689e513c2277416b89d9139e272c4e289c1137626444c48957122623744478887104e203c3cc874d0e6a1bac36f86c90d0e19fc33b866d0c9218642e8845909ee97e12dd050f4ad895a8282a51249f0207d26e025b4994931125e01f9 else 0x2dbc5b08b5916a62d0c59d8b37165e2c9c58e8b0f160e2bfc57d8af715de2b945718ae115ba2b5c56c8ad3159a2b1455d8ab705a617045598aaf155a14bc5548a9f152e2a4c5488a8714fe29e453a8a6714be296c52c8a4b)))))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x10bc249083406a01500620e3c38a003c36410bc42f10bc1a006b403500d0042001408b01a4053041802a0d94077027442f009800e0df042f00fc1a510bc03010bc148068c42f003402800000ca018022a000806401840b3022000c075c0ff026c1a10a7829f06982b6010419c01a0059 else 0x1b405609a40d000b4353020439d004807e08a442f10bc281029818a01180450110043035c00600443800c1c38e042834f09cc14a0aec157026025a05080a202800a110bc42f023406c029c42f0eb415410bc02f099c42f00ac0cb00a408c01ac055027c17f10bc42f00400ab10bc42f) else (if page < 3 then 0x5036b02c024806dc20e06782830dcc2800e240830570149041c2320d403950db814506a835c10bc02710bc42f10bc08f01b824710bc42f10bc0ba019842f04201010928003054842f02c8008023805710bc09910bc37002ec3af0df8105004c42f10bc3520db027210bc23d04b00a3 else 0xea00dc00543c009f433310bc42f0cfc42f0dfc29c06b815501e01af045842f06403b210bc0b710bc1a8024007a02f014310bc42f000411502a00b804ac10001bc42f02b007f034c42f10bc42f099429510bc42f04501130448111044010f043808701440db03680d903600e3001c047)) else (if page < 6 then (if page < 5 then 0x3980e500240de006442f034442f0ce442f00b042f10bc1b4024c0720cf80b90f100aa08d802e064c42f064442f024805a00e00180ddc1180d880af01c407609a815b05302b0054c037005c18f0eb00dd0120036005842f10bc42f045c079027015f0094159024407001600650a9829d else 0x5d017305c817905c016f042416e05b416c05c416a05a41e402240f3037c039006842f0fb407c104c42f10bc15d10bc13905ac13e04d813504d013304c813104c012f04e0123048810c0484120047c11e047405204dc0f203c40f003bc0ee03580ed03b00eb00f80ea03a40e800cc0e7) else (if page < 7 then 0x7841e0077c1de077416607301cb07280f607241c8071c1c6038835607141c401381c307081c100c81c006fc1be002c17504e81240b0c1190af839f0b0809401cc2bd08ac0f5012801c10bc42f10bc42f10bc0400b042bc052c39706a40f4038004900e801b10bc2c010bc1600b5042f else 0xd5442f0b401ce03e004c007c42f10bc42f0fdc42f10bc21e007821d0870222086821908602170858215085008a05a01cd03dc04b007442f10bc42f0afc42f10bc42f10bc1fd086c12e07f01fb08041f907e010b07dc1f607d41f407e81f207c4097059c1f307981e507a81e3078810d))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x25842f10bc42f0edc42f0c601d003e80e1013402110bc2d210bc42f0d5042f0b8c3d00b882e103e42e00b7c2de0b742dc00801bd087c1fe079c17604ec12510bc11a10bc42f10bc42f10bc42f025407410bc42f10bc42f10bc42f10bc1cf039003b002842f10bc42f10bc42f057842f else 0xbfc35d10bc42f0f3c03d016c42f0c6442f10bc42f10bc42f10bc2fe088420007a417804f412710bc11c10bc42f01d442f10bc42f10bc42f0d443900b942e407440fb00f002210bc42f10bc42f10bc42f033442f08801ff07a017704f01260e8842f10bc11b10bc42f10bc42f10bc42f) else (if page < 11 then 0xd5c42f10bc42f10bc3a310bc23710bc42f10bc42f0d6842f10bc38210bc42f10bc42f0dbc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f0de43840d7837610bc25f1038004008c34e10bc3360c101850fe83b00a9c30010bc42f10bc42f0f3037410bc31a0dc83c9064842f else 0x10bc12a10bc42f10bc42f10bc42f10bc42f0ed442f10bc42f10bc42f10bc42f10bc13f10bc42f10bc3d1021442f029433a0e5842f08e841208d412d0eec398098442f10bc35b10bc39110bc23410bc42f098042f0da042f0e4842f027842f0e6442f10bc25d10bc36610bc42f10bc25e)) else (if page < 14 then (if page < 13 then 0xf5816205ec1ba0f5416105e81b910bc3d4059417c10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f06e042f10bc3d310bc10310bc42f10bc42f04a442f10bc10210bc42f10bc12810bc42f10bc42f10bc42f10bc42f05003d210bc42f10bc36110bc42f10bc10400c442f10bc42f else 0xe7042f07b442f10bc42f081442f10bc42f0f6842f076442f07b02040f6442f10bc1d810bc42f10bc1eb10bc42f080c3d810bc42f0d0842f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f076c42f10bc42f07c042f080842f0f5c164058c1bb) else (if page < 15 then 0x10bc42f10bc42f10bc42f10bc17d10bc22310bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f09083dc10bc31108a015110bc42f10bc24110bc42f10bc3db10bc42f10bc42f10bc42f096c42f10bc42f10bc42f10bc42f10bc42f07bc1ee0e903a50e8042f10bc20607680c4 else (if page < 16 then 0x10bc42f10bc42f10bc21110bc42f10bc42f10bc42f08cc42f0d1822410bc24310bc42f10bc42f10bc42f10bc42f10bc19810bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f0d0442f10bc42f10bc42f10bc3dd10bc26410bc42f10bc42f10bc42f10bc42f10bc42f else 0x89c42f10bc42f10bc42f10bc42f10bc42f091842f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f084c42f10bc42f10bc42f0d8042f10bc42f10bc42f10bc2a808982450f7c21210bc42f0f1833008942440ee026210bc42f0f7842f10bc42f10bc42f10bc42f))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x10bc24c10bc42f067442f0e8425110bc26f10bc42f10bc42f10bc42f10bc3e210bc42f10bc42f10bc42f10bc158092c42f0ab82400d0c3630d0042f10bc42f10bc42f10bc26e10bc42f0aa842f10bc25810bc42f05f831210bc42f10bc42f10bc42f0f8442f10bc0840f8042f096442f else 0x10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f0ecc250095824f095425410bc42f0f9042f093825310bc42f10bc42f10bc42f10bc42f09c442f093442f0d642c609482af10bc42f06c042f095c27010bc42f10bc42f10bc42f10bc42f0f8c42f10bc42f10bc42f10bc42f10bc42f) else (if page < 20 then 0xfd42f20bf03f40bc42fb0fcc2fa0fc83f10b642070b603f00b5c3ef0b583ee0b543ec082c2ab08282ad0fac2b40fa82ac0acc3e90ac83e806f02b10f9c28a0a4c29b0a2419b0a4819a0a682880a442990a1c29005042980a1828f02c429705383e60a1428e0a583e50a1038510bc42f else 0x101c1950750406074c40507482cf051c42f054018e1010146053c18d100c18c100840100900fe10bc0b502d00fd10000fc0ffc050019c3340cc83fe0ce033110bc0c50cdc33d0c943230ff43290c883240ca03fc0c9c3fb10bc3210c0431b0c0c3f90c083f80efc3f60a502f40bf42f3)) else (if page < 23 then (if page < 22 then 0x10882e610842c910802c50b202ce107c2c40b1c42f0b3441e107441c0ae441b0ae041910682b7106042f10bc4170c982760a9441609d427c10bc2a410542a3105042f1044305104040f08e440d08e042f082423110302080830230102c22f102840909ec27a075842f102019706581d5 else 0xae833c0b2c34d10bc3450cac32f10b832a0cb831c10bc31f0cb042d0c503160c7842c0c4c31d10ac3100c3042f0c2c42f0c3c31510a83060c2430e10a430d10a042f10bc2f9109c2f50be030810982ec0bbc42f0bdc4250bac2f60ba82db0ba42ee10902da0ba02ed108c2ca0b9c42f) else (if page < 24 then 0x10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f0cd430a0bc03170cb442f0c80086 else 0x10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f))) else (if page < 29 then (if page < 27 then (if page < 26 then 0x10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f else 0x10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f) else (if page < 28 then 0x10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f else 0x10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f)) else (if page < 31 then (if page < 30 then 0x10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f else 0x10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f) else (if page < 32 then 0x10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f else (if page < 33 then 0x10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc39410bc42f10bc42f10bc42f else 0x10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f10bc42f))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0xec03e01d00dfc03a01b005c6422319083c6420b1804c00e004001900b00500111804c016007002000c80580291804c016007002000c805001117081c201f00c805eb80dc03e017ae01f00b801f700f805c00fb807c032017f806402e0078a84362a1098a840e2809402a007003001500900122210b88841e2210582031010804620090018008002200e006002220090028008002200e00600222009002800c002200e00600222009002800c004001100700322009002800c00400110070022100880340130f081c3811c04e017004001e00a0034f017807c01f3c05e00f003cf00f803c00f7807c01e0079e01f007802ef00f803c0173c05e011007cf00f804401f7807c02200f86840e1808c02600b002000d0050012d00e803400b3403a011006da01d0088036d008803400bd008803400b6807401a00bb402200d005f402200d005c2811404a015006801c00c005c24207a4092029004d9024806401344092011004c20110048014004001200600249014806401324052011004c900c80440134806402200992029004801e4804401200783021808c02600b003801000782021008802400a0030010005,0xd5c0d2f0d030ced0cd70cc10c5d0bf90b950b7f0b520b240af60ac90a9c0a700a5a0a440a2e09ca09b4099e0988095a08f60892082e07ca07660739072306bf069106630635060805da05ad057f05510524050e04aa047d044f042203f503c9039c036f034302df02c9029b026d023f01db01ad017f0151012400f600c800640000) else (0x94841e521059402a007003001480980480089402a00d003801800a404c0249402a00d003001480980480089402a00d003801480980480089402a00d003801800a404c0089402a00d003801800a404800893840f101780a404f9c05e027003e701b80bc04fb80bc04e007ce02f014809ef014809c00fb80bc0520279284864a11b92845e4a10d92840e480a403200b00500250110012421038103081040438408202100ec101080740230404201d00ce1020808403f8404201f008c1010807c0238404201f00cc1010807c0330807c032011c202100f80760808403e01d8403e01d008c201f00e80663e11d8f84663e1118f842e3e1078203f010807e3c09e01f008003e01a00b003a3c09e02f008003e01a00b003a3c09e02f00f804001f00d005a3c09e02f00f804001f00d003a3c09e02f00f804001f00b003a3c09e02f00f803e01a00b003af807c02e00fbe01f00d805e3a1198e84463a10b8e841e3a1058e027007802000e806802800c8e02700b803c01000740340148e02700b803c010007403400cba01d00a803636103fc07601f00ddb01d807c037d807c03600b,0xcf80ce20ccc0c680c040ba00b3c0ad80a740a5e0a310a0309d509a8097a094d0920090a08f408de08c808b2084e0838080907db07ad077f0751072306f506c70699066c063e061005e305b605a0058a0574055e0548051a04b6045203ee038a032602c2029402660250023a0224020e01f80194013000cc009e0088005b002d0000)) else (if page < 3 then (0x4c42070207102080c6600b0038010006202c014004388104062011e2031014804788104062029e203101680478810406202d820310168047880c405a029c405a029008c101880b4053c406202f008f102080c405f0406202f008f101880bc053880bc0520118203101780a7880c405e02dc405e02d008c101880bc05b880bc05a0299784b65e12997847e5e11d9784465e10b97841f881bc06202f9702b807c03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00e9702b80dc03e01780a804c00ede02f013803f780bc056027de031017809f1017809c01fbc06202f015e202f015803f101780ac04f2d08fcb423b2d088cb42172d082f103680c405b2c05600f006002d01500900192c05601b007803001680a80492c05601b007803001680a80192c05601b007802d0150090019880b404a00dda03101680af101680ac01b2b081eb01d80bc057d80bc05600bd603b01680afb01680ac017ac05e02d015f602f01680ae5211f94846652111,0xbc30bad0b7e0b1a0aec0abe0a900a620a340a0609d809ab097d094f092108f308c50898086a083c080f07e107b4079e07880772075c07460730071a06ec0688062405c0055c052e050004d204a50477044a041d040703f103db03c503af0381031d02b9025501f101c4019601690153012500f800ca009d006f0042002c00160000) else (0x140060020008203e01e00e00413f099cfc2070207f02080fff80fc06e01ffe03f01b80bff80fc07601ffc07602f00fff01f80ec06ff80ec06e01ffe04101f807ff810407e02ffe04101f80de080fc06e01f8203f01b80be080fc0760379d84d67612f9d84b6761299d847e7611d9d8466761119d842e740ba01f00f0076032015006a740ba03d00f807803b01900aa740ba03d00f807803b015006aec0f603b00ddd81ec07602bbb01d80ac0373709acdc25f3708fcdc23b3708ccdc20f3603b00f8070037019009802d3605b00f8070037019009802d3605b01d807c03801b80c802d3605b01d807c03801b809802d6e07701b805edc0ee037013db80dc04e017ee037013805fb80fc06e017b701c80dc02f6e03901b809e6a12f9a84b66a1299a847e6a11d9a84666a1119a842e6a1059984c66612799846e6611799840e640b203900e806c033011004a62125,0xa6d0a0909f309dd09ae09800952092408f708c9089c086e0840081207e407b607880772075c07460730071a070406ee06d806c2065e05fa059605670538050904f304dd04c704b1049b0485042103bd035902f502c602970268023a020c01dd01ae01980182016c01560140012a011400fe00e800d200bc00a60090007a00160000))) else (if page < 6 then (if page < 5 then (0x153086d4c21353081d4426751081d401a00600288138098048008710308144023c40a2049008e10288134023c40a204f008e1028813c0234409e049008f1028813c093840a204f024d3c2174f083ff037817c09f9e06f027803f3c0be04f007e781bc0be04fcf027811c01f9e05f027811f3c0de04f025e7817c09e04bde05f027812f3c0be051027d342174d082d2c22b4b081eb02d813c0974909ad2423b4908cd2420f49082f903481640934806401a00b00500248118011a4092045004e902c812408b44092045004d1c22b47081cf024811c00f9c09e049023d1426745092d1422b45081e2812408a005c5032812408b8a055024811682135a084be8212da0847e8211da084668210ba0841e82105a0020008203e01e00e0060020a0030008203e01e00e0060020a0030010004101f00f0070030,0x9b1099b0985096f0959094308df08b108830855082707f907cb079d076f07590743071506e606b706880659062a05fb05cc059e056f05590543052d051704e904d304bd04a70491047b044d03e903bb038d035f03490333030502d702c102ab0295027f0250022101f201dc01c601b0019a0184016e01580142012c00c800640000) else (0x2b614fad8536b6149ad8506b613bad84deb6135ad84beb6129ad847eb611dad8466b6111ad842eb40da03d01780b805b025006ab2153ac84ceb2115ac840fc8164092019f206102c806708164092019f206102c8127c81640aa049f205902b8066c815c092019f205902b8126ae14fab8526ae141ab84eeae137ab84beae12dab84a6ae11fab8466ae111ab03580ec05e02c015c08c016aa8536aa141aa84d6aa12faa84a6aa11daa8466aa10baa8416a80d403a01700b00550220052a6151a9852ea6147a98516a613fa984cea6131a984aea6127a98496a6121a9846ea6117a98456a610f,0x72a071406fe06e806d206bc06a60690067a0664064e06380622060c05f60592057c05660550053a050c04de04b004820454042603f803ca03b4039e03880372035c03460330031a030402ee02d80274025e02480232021c020601f001da01c401ae014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000)) else (if page < 7 then (0x2ca12fb284b6ca129b2847eca111b203900e806c0340194088024b1857ec615db18566c6153b18546c614bb1851ec6145b184cec6131b184aec6127b18496c6121b1846ec6117b18456c610fb18436c6109b1840ec215bb0855ec2155b08506c2135b084bec211fb08476c210bb0841ec00e004001840bc05c02c0082c00e004001840bc0580280082be153af8496be103af03780fc06002f81680ac04efe05f027807ff817c0ae01fbe057027807ff817c0b601fbe05b027807ff81840be01fc205f027807ff81840be04fc205f02b807f0817c0b601fae854eba133ae8496ba115ae840eb80dc03e01800ba05a02a0133e817409a01dfa05d02a8077e81840ba01dc205d0268077e81740b601d,0x86e08580842082c08160800079c07860770075a0744072e0718070206ec06d606c006aa0694067e06680652063c0626061005fa05e405ce05b805a2058c05760560054a0534051e050804f2048e042a041403fe03e803840356032802fa02cc029e02700242021401e601b801a2018c01760160014a00e600b8008a005c002e0000) else (0x3881bc0ce04fe206f03580bf881bc0d604fb6858eda153b68496da1038103e81c40dbf40da065016fd03881b405bf40e206d026fd03881b40cbc40da06b016dac2c36b0addac29f6b0a6dac2836b09ddac26f6b097dac25b6b08fdac2336b088dac2176a07501e80dc06c0358128055690b1da42a769092da42070207903881a7c81a4092029e206902480a7c81c40d2029f20710348127c81a40ca049f20690338127881a40ce049b38586ce15bb3855ece14fb38526ce141b384eece137b384d6ce12fb384b6ce129b3847ece11db38466ce111b3841ecc0e603b01b80d0067023009aca15bb28536ca149b28506ca13bb284deca135,0x7b60788075a072c0716070006ea06d406a506770649061b05ed05bf05a90593057d05670551053b0525050f04f904e304cd04b704a1043d0427041103fb03e503b60388035a032c02fe02d002a20274025e02480232021c020601f001da01c401ae01980182016c01560140012a011400fe009a0084006e00580042002c00160000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x179085de01f008003c81d80e806801c5e01f008003c81d80e805801c5e01f007903b01d00d005801c5e01f008003c81d80d005801c5e01f008003c81d00d005801c7903b81a40b3770b1ddc2a777099ddc24b77081f7033815c06ffc0ee06701bf903b815c06fe40ee06701bf903b819c0affc0f207701bdd42d3750b1dd42bf750aedd42a7750a2dd425775093dd421f75084dd42077407a01f00f007503901900a9710b5dc42cf710b2dc42b7710abdc42ab7109ddc426b71097dc425b71094dc423f7108edc422371085dc420f7007802000e206e03601a00a17007802000e206e03601a00617007801c40dc06c03401400617007802000e206e03601400617007802000e206e03401400617007802000e206c0340140061020710378146de163b7854ede115b7840ff81bc09e02fde06702780bf781ac09e02fe206f02780bff81c40de02ffe071037813f881bc0ce02f,0xa910a7b0a1709b3094f08eb088708590843082d0817080107eb07bd078f07610733070506d706c106ab0695067f06690653063d0627061105fb05e50581056b0555053f0529051304fd04e704d104bb04a5048f04790463044d0437042103bd035902f50291022d01c9019a0184016e01580142011400e600b8008a005c002e0000) else (0x2fe137bf84d6fe12fbf847efe10bbf841efe105bf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03efe077037817ff81ec0de05ffe07b03b817efa179be85c6fa16bbe859efa165be856efa157be8556fa13bbe84d6fa12dbe847efa107be03f010007d03d01d00d803cbe03f010007d03d01d00b803cbe03f010007d03a01b00b803cfa07b03a8176040fa07b02ec081f40f606dbd85d6f6163bd854ef6133bd8496f6115bd840ef40fa03f01f00f6072035016bf81ec0b603bfe07b03580efe81ec0b603bfa07b03580eff81f40f603bfe07d03d816ef2171bc85aef2167bc8596f215bbc855ef2155bc8506f213bbc84def2135bc84bef212dbc847ef211dbc8466f2111,0x91208fc08e608d008ba08a4088e0878081407b0074c06e806ba068c065e06480632061c060605f005da05c405ae05980582056c0556054004dc0478041403e603b703880372035c03460330031a030402ee028a025c022e020001d201a401760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000)) else (if page < 11 then (0x6a02701300950490210029a00a004882381180880086802c012208e0460220021a00b0050024411c08c0086802c014009104702200219e09f048823f3c12208f043cf824411e087cf048823c117da0cd05682373415a09d046e682b411a085cd04e823410b9a0ad04882373413a091046d6827412208dcd048823410b9a0ad046822f3413a08d045e6824411a08b9d0488234117940aa04d023811808b0055882a4122089a104c8244113900a8048022410c0840046402a01300890430210011920a904c822724152091044d48264122089a904c822410b520910448216a4132089043d4824411208799048822410f810bae042a78108ae042078008002040fc07c03c0180081020710308106040f2061020c081f40c20418103e81c40830207d03c8106040fa079038c081fc0c20418103f81c40830207f03c8106040fe079030c081fc0f20718103f81f40830207f03e8186040fe07d038c081fc0fa079bf85e6fe171bf85aefe167bf8596fe161bf856efe157bf8506fe13b,0xbcf0b790b230acd0a770a2109f209c3099409650936090708d808a9087a084b081c07ed07be078f0760073106db06ac067d062705d105a205730544051504e604b7048804590443042d04170401039d036e033f031002e102b202830254022501f601c701980169013a010b00dc00c600b0009a0084006e00580042002c00160000) else (0xaf05682ac117760af05682aee01600a90530290110028e805c02c01520a605200a3a01700a90530290110028e805c02c01520a604400a3a01700b00548290110028e90548294113d20a90538226c41520a7044d882bc1520a7e7057829c10fce0b7057829edc15e0a7043f382dc1520a7b7054829c10fce0af054829ebc1520a7043db82bc1520a7e405602a014a0a204200938014209e04e0260120020e0060028413c09c04c0083801800a104f0270120020e10608284123c20c1050826704142099048f0830414209dc10508274123820a104e82668413a099048f0830414209fc1050827c123820a104f82668413e099048d0827c13a099be050027c134096047007b7c14209f04dde028013a09a04a0230039b80a004e826812808c00e6e02f014009d04d0250039b80bc050027413408c00e6e02f013a09a04a0230039b80bc050027412808c00e5f82ec13e09bda05d027813809b049006b6c17609b045dd827c13608bdb04e826c1177609d04d822ee014009904b0250110018d805c028013209604a00636017009904b0250110018d805c02801320960440063601700a004c8250110018d904c82541134209904a822684132097044eb0278130097049021802dac0b604f025c12408600b5b827c12e087d705b826412fae09904b821edc132097043db827c132097,0xf680f390f0a0eb40e5e0e080db20d5c0d2d0cfe0ccf0ca00c710c420c130be40bb50b860b570b280ad20a7c0a2609d009a109720943091408e508b608870858082907fa07cb079c0746071706c1066b061505bf0569051304e4048e045f0430040103d2037c032602d0027a022401f501c60197014100eb00bc008d005e002f0000))) else (if page < 14 then (if page < 13 then (0x6082fc1720b1ff05f82ec15f7e0bb057827ffc17e0bb05bff830417e0bbc105f82ec13f820bf05d82bf0417e0bb05bfd02f81780bb05902a8135f40be05e02ec1640aa01d7d02f81780bb0590268075f40bc05d82c815409a01d7d82f417603bbd05d82ac077ec0be05c02dc1640a604b5f02e016e0b2053025806dec0be05c02dc1640a601b7b02f81700b7059025806dec0be05c02dc14c09601b7b82dc14e037b7053825c06fe40ba05b02cc1440920197803001620ae05602a0061e00c005882b0150090018788304162091f105882a4123e20c105882a7041620a9048f882c415a091f106082c415be20b105682a6c415a0a9048e082c415a0a9f105882bc123e20c105882bfc41620af054d882bc152091c105882bc153e20b105782b6c415e0ad048d882bc15a0a9be05802bc1540a604700bbb817c0b005782a811c02eee05f02bc1540a604700baf01600ad055029011802cec05e02c015a0aa05200b3b01600ad055029011802cec05e02c015a0aa04600b3b01780ad055029011802cec05e02c015a0a404600b2b41560a5046f682c415a0abb105782b4157740ae05602ac14408a0157502e815c0ac0558288055d40ae05602ac14408a0157502e815c0ab0510228055d60bb055822fac15e0ab045dd82bc15608beb05682ac117d60bb05682aeec15a0ab045f582bc15a0ab,0xf8f0f600f310f020ed30ea40e750e460e170dc10d6b0d150cbf0c900c610c0b0bb50b5f0b090ab30a840a5509ff09a90953092408f508c6089708680839080a07db07ac077d074e071f06f006c106920663063405de0588053204dc0486043003da0384032e02ff02d002a1024b01f5019f0149011a00eb00bc008d005e002f0000) else (0x3f01c00dd06d035013805cfd06e833413bc20dd0668277741b60cd04efe83741b60cdf807003641ac0d40640163e41c20d904cec8354192099f906c835c133b20d70648267c41c20d1048f8834419a091e10688334123a20cd0648247c41a20cf048f0834419e091f1070834419fa20cf0668247c41a20cf066f0834419e0cdd10678334193dc0de068033c1940c60477703781a00cf065031809dbc0d0067832818c08e02777034019e0ca063023809ddc0de068033c19408e02777833c11e04fdf067823c09fde0cf065823f7c19e0cb047fe83b41ba0cddc06803341940c40460133b01a00cd065031011804cec06e034019a0ca0460133b419a0c5046ee833418a08ded06e833418ba20cd0628237b41a20cd062e6832c18a08ded066832c18bd60cd065822f3c19a0cb045f5833c19a0cbdb0678334197d20d90648317a41b20c9063e7832418e087cd062821408bca0cd06281175419a0c5022f283341920c580030417c0bc05c02c0141820be05e02e01600a00204001820be05e02e016004080030417c0bc05c02800810006082f81780b00500102000c105f02e01600a00204001820bc05c02c014004080830417a0a1c105f8284083820bf05881070417e0b9020e082fc1720a1,0xe5e0e080dd90daa0d7b0d4c0cf60cc70c980c690c3a0c0b0bdc0bad0b7e0b4f0b200af10ac20a930a640a3509df0989093308dd08870858082907fa07cb079c074606f0069a066b063c060d05de05af05800551052204f304c4049504660437040803d903aa037b034c02f5029f024801f1019a014300ec00bc008d005e002f0000)) else (if page < 15 then (0xfb075836c177fe0fb07582effc1f60eb06dfe83ec1d60bbff07e83ec1b7fe0fd07d83ae000f907b03d01d00b803c4001f20f607a0360170078f907b03d01d00d805c01e3e41d20d905cc041f20e906cfc83d41d20d98083e41ea0e9ff07b835c16ffe0f707382dffc1ee0e706bfc83dc1ae0b7ff07c83dc16ffe0f907b835ffc1f20f7073fe03e01ea0f207203500e9e20ee07603a01a00b00384001e20ee07603401600708003c41dc0e806802c00e1e20ed07482c7c41de0e9058c041e20ef074c041fe0f1077ff03bc1d40e606702b80dde20ef06782bffc1e20ef067f883bc1ce0cff107783ac19fe00ed07503901980ac0367e83b419a0aded072833415be20ed06682b7f41e20ed056fe83c41da0cded075833415be20ed0758337e81dc0ec075832815406a8083e41e20e9f807803a41cc0e406401a3c01d20e60720320150068f807483981c80c805401a3e41d20c9054f883a41920a9f907883a4153d20e506482a7c41d20e5054f4839c1920a9f9074839c153e20e907382a6000e106f03701a00a00304001c20dc06c0340140060e006f83681ac0ce04f017bf81c00df06d035813c05eff06f833c13ffe0df06b833ffc1be0db067f0837c19e09ffc07003741b40d40660173801ba0da06a033013805c,0xeb00e810e520e230df40dc50d960d3f0ce80c920c630c330c040bd40ba50b760b470b180ae90aba0a8b0a3509df09880931090208d308a30873081d07ee07bf07900761070b06dc06ad067e064f062005f105c2056c053c04e60490043a040b03dc03ad037e034f032002f102c2026b021401be01680139010a00db00ac00560000) else (if page < 16 then (0xed036f581afa40d3ce067e5032f081877c0bfba05dd902cea8157440a39a04dcb025e481271c08f7e03fbd01edc80e6cc06762031af017d680b6ac05752029a7013d28096840433e01f9d00ecd806e640332e0179500ac880463c01f1a00d8b005c480261c00f0107f03f01f00f00700202020fe07e03e01c00c00404041f20f1060c041fa0f1060c041fa0f9060c041fa0f9078c041fe0f1060c041fe0f9060c041fe0f9078c041fe0fd060c041fe0fd078c041fe0fd07cc001fe0fa07b03b81bc07e8003fc1f40f607702f80fd0007f83e81ec0de05f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07eff07d03d81dc0de05f01fa020ff07b837e000fd07d03d01d80dc03e4001fa0fa07a03b017807c8003f41f40f406e02f00f90007e83e81d80dc05e01f3f41f40f4076037017807c8083f41ea0dd,0x9dc09c709b2099d09880973095e09490934091f090a08f508e008cb08b608a1088c08770862084d08380823080e07f907e407cf07ba07a50790077b07660751073c0727071206fd06e806d306be06a9065205fb05cb059b056b053b050b04db04ab047b044b041b03c4036d031602bf0268021201e2018b013400dd008600300000) else (0xf30540260050018e005182600c0018e004e02600c001c00c7f038012607e0307f03800fc060009fe03800f8060009fc03801260780307983800c0013f0070024c0e0060f007001c00c0013f30640120027c00c80498180091c00c00498180081c00c00300100027c00ae049818005dc00ae03000b8027c00ac0498180059c00ac03000b0027c009c0498180039c009c0300070027c00980498180031fc0e004801f80c0010fc07002400f80600087c03801200780300043cc1c00900300043801200730300043c01c00900380180021c00ce048018009c010f30640240090010e006402400c004800870030012006002000438016c09003000d8021c00ae048018005c010e005602400c002c0087982a012002800870028c1200600087002400c002300870027012006000e00438012609003000438012006000980433c18a0bb02781140779e0bb05b813c076037e70714381ba0dbf3c19dcf027714189c5022704181c10206ec175bb01d6dc16db701b404103fe07ffd03efd81efe40f3ee077f503af981cfc40e3de06f,0xc5c0c200be40b9b0b5f0b230ae70aab0a7c0a400a0409d50999095d092108e508a9086d083107f507b9077d073406eb06a20666062a05e10598055c051304ca0481043803ef03b30377033b02f202b6027a023101e801c501af01990183016d01570141012b011500ff00e900d300bd00a80093007e00690054003f002a00150000)))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then (0x1c00ce056018009c02cf306402b009002ce006402b00c004801670030015806002000b3cc16c0ac01b00b38015c0ac03000b8059e60f005401c0051e60c80540120051c00c00540180080028f305702a005c028fe070028c0fc060fe07001f80c0023fc070028c0f8060f8070028c0f0060f30700180047e00e005181c00c1e00e00380180047e60c8024008f801900a30300123801800a3030010380180060020008f8015c0a303000bb8015c060017008f801580a303000b380158060016008fcc19809e026007bcc19009e024007b8018009e030010003de60b604f00d803de60ae04f00b803dfc0f304e01f8039f00f304e01e0039e60f004e01c0039fc0e004e01f80c001cfc07002700f806000e7c03801380780300073cc1c009c0300073801380730300073c01c009c0380180039e60c804e0120039c00c804e018009001ce006002700c004000e7982d813803600e7002b813806001700738015809c03000b0039e60a804e00a0039c00a304e0180039c009c030008c039f00f304c01e0031e60f004c01c0031fc0e004c01f80c0018fc07002600f806000c7c03801300780300063cc1c00980300063c01c00980380180031c00ce04c018009c018f30640260090018e006402600c004800c7003001300600200063cc16c09801b0063cc15c09801700638015c09803000b8031e60ac04c00b0031c00ac04c0180058018,0x10110fc80f8c0f430efa0ebe0e750e390dfd0db40d780d3c0d000cc40c880c590c1d0be10bb20b760b3a0afe0ac20a860a4a0a0e09d20996094d091108d50899085d082107d8078f0746070a06ce06850649060005b7057b053204e904ad0471043503f903bd0374032b02e202a6025d021401d8018f0146010a00ce008500490000) else (0xfc07c03800f80780307f03cc1c007e0307f03800fc0730307e03cc1c007c0307e03800f80730307c03cc1c00780307f03c01c007e0380183f01e00e003e01c00c1f00f007001e00e0060f307803800e0060f007001cc0e0060f007003380e00600277f03cc19807e0267983801980600267f03cc19007e0247e03cc19007c0247c03cc1900780247983c01900700247f038019007e0300123f01c00c803e0180091e60e00640180091e00e006401c00c0048f3067032009c048f30660320098048fe07003000fc0600207e038018007c0300103e01c00c003c0180081e60e00600180081c00c00398180081e00e006001c00c0040e006703000c004e0207003301800600260103cc1900c00240103801900c00300120081e60c805d0120075c00c005d018008003afe07982d80fc036fc07982d80f8036f807982d80f0036f307802d80e0036fe07002d80fc06001b7e038016c07c03000dbcc1c00b603000dbc01c00b6038018006de60cc05b013006de60c805b012006dc00c805b0180090036e006002d80c004001b7f038015c07e03000bbf01c00ae03e018005df00e005701e00c002ef307002b80c002ee005701cc0c002ef007002b80e006001779832015c04801770032015c06002400bb801800ae030010005dc00b6057018006c02efe07002b00fc0600167e038015807c03000b3e01c00ac03c0180059e60e00560180059c00ac0398180059e00e005601c00c002c,0x10a01057101b0fdf0fa30f670f2b0ee20e990e500e140dd80d8f0d530d170cdb0c9f0c630c270bde0b950b590b100ad40a980a4f0a0609bd0981094508fc08b3086a082e07e507a90760072406e806ac0670062705de05a20559051d04e10498044f040603bd0374033802fc02b30277022e01e5019c0153010a00c1008500490000)) else (if page < 20 then (0xd0865a225cf8652225cf86579e0c9c44b9e0ca73a19288973a193e70323112e70325cd844b9b0c8e2405200932c18b88872a18a88872818988872818ae4c311110e4c313c9061e221c9062391088722187c400a001062c30110de282ff10de28301c485fa21bc485ff880bec437880bf70e10de1c2fb86813401ac005d6217c005db7f0ba442f7f0baefc173885efc174df4217be85cf0b025802d760b5c42b750b5442b740b4c42b740b56e610adcc2d3850128014b5858220fb5057e20fb5058369083ed215fc1c08e0075802ab106d7c20daf8557060230019550826080440023f81f80f303f01f3f81f80e003f01f00c1fc0f807001f80f0060,0x7dc07b80794077d07590742071e070706e306cc06b5069e067a06560632060e05f705d305bc05980581056a0553052f050b04e704d004ac04950471045a0443042c040803e403cd03a90392036e035703400329030502e102bd02990282026b02540230020c01e801d101ba01a3017f015b0144012d010900f200ce009200490000) else (0xe9071e239e90723d10e34473d10e3fa01c588e7a01c6f3c38911cf3c38be707131c02e0071ca0dfc467c90df4467c80dec467c80df78e1bc88cf8e1bdf18377119f18379e286ea233e286efc40dcc467c40dd63205900cb7e1b488c77e1b5ef8367118ef8369de86ca231de86cfbc0d8c463bc0d97761b088c7761b1ee835f118ee8361dc86bf1802c0061b50d5f681a988af681aaecc351115ecc353d9069e22bd906a3b10d34457b10d3f601a588af601a6ebc22bd786971502a8055ab0d0f5419f889f5219e889f5219fea033b113ea033dd38672227d38677a60cdc44fa60ce74a113e9433789814c026,0x760073c0725070106ea06c606af068b0674065d0639061505f105cd05b60592057b05570540051c050504e104ca04a60482046b04470430040c03f503d103ba0396037f035b0344032d030902f202ce02b70293027c02580241021d020601e201cb01b4019d01790162013e011a010300df00c800a4008d00690052003b00240000))) else (if page < 23 then (if page < 22 then (0x40e1fc892e070fee060fdc4970307f30287ea24b8143f78103f3125c081fac061f8892e030fce020fc64a065012bfa1f2891ffa1f3ff03e3123ff03e5fd87c2247fd87c7fa0f7c48ffa0f87f21ee891ff21effe03dd91818c046f987a7f20f3c48bf20f47e21e7fc03cb122fc03cdf78797ee0f26440620113d21de88ffd21dffa03bb11ffa03bdf3877223ff38777e60edc47fe60ee7ca1da88ffca1dbf903b311ff903b58f817c03eef875223def8757de0e9c47bde0ea7ba1d288f7ba1d3f703a311ef703a5ed874223ded8747da0e7c47bda0e87b21ce88f63c05e00f3aa1ca88e7a81c988e7a81caf4c393,0x76b0746072e070906f106cc06b4068f06770652063a062205fe05da05c3059f05880564054d0529051204ee04d704c0049c04850461044a0433040f03f803e103ca03a60382036b03470330030c02f502d102ba0296027f025b0244022001fc01e501c101aa0186016f014b0134011000f900d500be009a00760052002e00170000) else (0x256125c4db2b09332a892f2a092626d9b01d806c934485134c9a243c9824189a64c12164b12044d32589072488ff3403a00d12188e72108e32088df2008db1f88d71c88ba25f8e445f8e045b12fc7022ec6e22c897e37116e36115c4bf1b08b31a88af2f03780bd17889225d8bc44b8b844712ec5c224c5a22289762d111e2c110c4bb16088b1588872e03700b912886a25989443789043312cc4821ac4621889662310ce2210bc4b311086310885f2c03600b10d88470d08430c883f0c083b0b883708881a25184440f84040b128c20206c1e20489460f102e0e101c4a307081306880a2518344079401a0050,0x76607410729071106ec06c806a3068b0666064e0629061105f905d505bd05a5058d0575055d0538052004fb04e304be04a6048104690451042d040803f003cb03b3038e037603510339032102fd02d802c0029b0283025e02460221020901f101cd01b5019d0185016d01550130011800f300db00b6009e00790061003c00240000)) else (if page < 24 then (0x2d1163e1c04e0072cb1604433658b07650afe219b28581b2457d10cd922bfd902bed8e2bdc3009800c5822b6884ec015ac427600adb5f8ad2213afc56baf8567109d7c2b4d7a109d7a2b3c2409200956c2ab8846b515544235a8aaf5a0aa6211ad0555acc553840120010aac541105d5429f882eaa1506a9082ea914fe0a045002aa014ac40f4f840f4f8a5703021800d4a840b0202100094004001013f89d227b9fc4eb9e81f407a9d44d513bcea26bce826989de7413567607b01da6b13044eb35898735097e2759a84c19a44bf9d01e80749844ad137cc2257cc025589be6012b65f12a44df2f89573703b80dd2b893226d95c49b,0x7ae07960772074d0735071006f806d306bb06a3068b06670642061d060505e005c805a3058b0573055b0537051204ed04d504b004980480045c0437041203fa03e203ca03a6038103690351032d031502f102cd02a80290026c0247022f020a01f201ce01a90191016c0154013c011800f300db00b6009e00790061003d00180000) else (0x31a187c46f8d0c438c8c3f8c0c3b1b02d806d890c23888c1f880c1b878c17870c13840bf622fc205fdc1c5f9117e0e2fde0c2fb88bf0617e70517d445f828bef820beb1702b805d7f0bce22dbf85e9bf45e5116dfa2f3df82f188b6fc1796fb178efa17862c05600b2f4174c4537a0bab798ba2229bcc5d3bc85cf114de42e8de22e7de02e6c500a80145d42df888ee916f4447748b7f740b76223ba05bdb9c5b9111dce2dddcc2db888ee616e622051008adf16a443f6f8b576f0b4e21fb785a9b745a510fdba2d3db82d2db62d1c3c09e00f5aa2ca8876d5165ed4164c43b6a0b2b698b2221db4c593b48591,0x76607410729071106f906d506bd06a5068d0675065d0638062005fb05e305be05a6058105690551052d050804f004cb04b3048e0476045e0446042203fd03e503c003a80383036b0353033b031702f202cd02b5029002780253023b021601fe01da01b5019d01780160013b0123010b00f300cf00aa0092006d0055003000180000)))) else (if page < 29 then (if page < 27 then (if page < 26 then (0xda86c19581ac056d906b312aec63588957631acf621abc4abb10d63b08d5a255d806ab12aec0356ebe355ca80d402a6b234e893f591a7f581a6c49fac0d3bab8d3224fd5c69bd58697127eac34ceaa34bc9c0ce02769e34489374f1a2f4e1a1c49ba70d13a68d0a24dd34687d30685d2c68393019804cd14675124e8a33be8833989274419d74319c4493a18ce7a10cde249d08671d0466f920190048ce465fcc064b120e60326e5e32489072f192f2e191c483970c93968c8f960c8b200300081930c6e23bc98639c9463511de4a31be4831988ef2418d72318cf2218c63a05d00eb1c188c46f8e0c4b8d8c42237c6c623,0x78c07740750072b070606ee06c906b1068c0667064f0637061305ee05d605b105990574055c0537051f050704e304be04a6048104690444042c041403fc03d803b3039b0376035e0339032102fc02e402cc02a80290026b0253022e021601f101d901c101a90185016001480123010b00e600ce00b6009e007a0055003d00180000) else (0x1da8eaa273ed0753139f683aace40f20397563a089c7ab1d0faa1cfc4e3d50e83d48e7a271ea473f9c01e0070e8472d135f42397f4039589afa01cb79f1ca44d7cf8e57cf0e533503a80d5cb8e32267e5c71be58717133f2c38cf2a38a899f951c5f941c4c4cfca0e2b3303980cdc68e0a265e34707e30703132f18382f1638089978a1bfc4cbc50e03c48dff3203900c9c18de2261e086ef130f04378f023768987811bbf801bac4c3c00ddbbf8dd73003800c1bc0db625bde06ddddc6d912deee36deec36b896f761b67751b544b7ba8daf2d03680b5b70d8e257db86c9db46c512beda363ed8361895f6c1b176b1b044afb58d87b50d7e257,0x7cd07a80783076b07470722070a06e506cd06a80690066c0647062f060a05f205cd05b5059d05790554053c051704ff04da04c2049d04850461043c042403ff03e703c2039d0385036d0349032402ff02e702c202aa0285026d02550231020c01f401cf01b70192017a0155013d011900f400dc00b7009f007a0062003d00250000)) else (if page < 28 then (0x3d81bc0d7ec0da06bde06d035f50368197681a40cb6203901a80cc0640116b033fb02f816ef81740b77c0ae017ee05f02bf502e8156c815408b740b2055a901c80b405602a004ad8157e80f403bf408203d8203d00ec101e80b7e80f4077e80ec03be80ec05b0407a03bf203900cf901c80a7c81040730407201982039014f901c80df901b8067901b80a6080e406f3403a00f00700320120053a8057a8096500af501cf2015e404b980573012fa033e4067d80dc0679405a025b404a005b4052025aa01d00af402a005e806402b3805c00f3802400f2803400ba009002d801e7e07f01fbc91df44fbe48eff3e03f00f9df8ed2279efc76bef87699e01f0078,0x7fa07d907b8079707760755070b06f706d606b50694067306520631061005c605b205910570054f052e050d04ed04cd04ac048b046a04490428040703e603c603a60385032e031a030602f302df02cc02b902a602930280026d024d022c020c01ec01cb01ac018d016d014d012d010f00fe00da00b5009d00790054003c00240000) else (0x2f415a09dfd06082f70417a09dc105e82b7f417a0bbbd05d8276f41760adc105e82efe4172099f906082e704172099c105c82a6e416e099f405e02e01640a404a7a8257d414b4a095f505ede8256f414b72095b9052de82ceec16e0b3e50548296a414a085ad0548296ac1474e0a3a5051ce825410baa09904acc825410b3a09904ad9824e6c1272e09395049e5826c1175609b045d5823c1173608f045c782341178e0a7043d3825c10f4e08f043d3822410f2e089043c7822410f8a0a5042e2825410b8a08d042d2823410b8a089042d2822410b46093a3045c9822e2c10f16085fa075032f903a8157c81d40cbf40f2075,0x7920770074e072c070a06e806c606a406820660063e061c05fa05d8058f057a05650550053b0526051104fc04e704d204b0048e046c044a04350420040b03e903c703a50383036e03590344032f030d02eb02c902a7028502630241021f01fd01db01b90197017501530131010f00ed00d800c300ae009900840063004200210000))) else (if page < 31 then (if page < 30 then (0x1df88ffab11ed1024811408604240804401200500180099a0c1056828c12202cfd06682f015a0a304671036d2f07e02b010007d03d01b007803001680aa8008003f818408203c01b80c00237e07f02000fe076038818409e03ee28134093ce0e006dbf81f00f707903981ad9d8cc39d0cbf9c8cbb9c0cb79b8cb3fa0f907af982cfec1e7ee0f3f5079fd83ac157de0eb055fd83bc1d7da0eb055f3831c14fde0e7053f4839c14fd20e7063fb83a41cfea0e9072f903a81cc0e405179828fcc1d7e60e7eb073f983977c1b609bdf06d832f741b609bd906b825fdc1b20d7df06c835f741aa095f506c8357c81b40d606a024bcc127e60dbf306bed835fcc1abae0d5ea06d03381980cb0256d03381980cb045012ba81b40cc0658228095d40da067032c11404ae606b03381900c70236b03381900c7043011b9819c0c8063821808dc80d4066032018a084fd05e8277f417a0ad,0xa950a7e0a670a2b09e10998094f093908ae083d07cc07a90786073d0725070d06f506dd06c506a3068e06790664064f062d060b05e905c705a505830561053f051d04fb04bf04aa04950480046b04560434041203f003ce03ac038a03680346030a02f502e002cb02b602a1028c024301fa01b10168011f00d6008d004400220000) else (0x76030415a0a904600b3801b605b80df8a0cd064f903bc1d20e4055828abc144092048823c109e80c105d82dc148094f2077839019e0af0514b815c06e01f00c005e026005e782bc1440920478213a81740ac05582881157004001c40d004f02480c005f7808c03e016e09804001e40d005801c00dc04001900a6803341600a9051028012409104700435419a0c505682a6ec14409f04d8218109d00d805c02dc1600a904c822006e02800c5c010007f03e81c40a003001780b6000fa06102f014007802000e80500190106082b80f007003000ba3c05e01f008003e01a00b5c010007103701a00a003080830415c07c03c018005d0106082b80fc07c03000bb601820b804e8264110018f207502f816e0b205802a414c0a204b02200510007f83e81e40ee06a033c17c0b704901fb801b00c005c027813209604802200400188003841820be05d82e013a040f106482e015a0a904400a2000e106082f81780b804f81038417009d04c82581100188e00f004001d00d0050019f80fb077837c0f50007e83e81e80ec05d81f2000fd07d03d01b80bb03e5c028013a09904b02200310006102e01600a003c010007402800c9701b807c03001780a804d7803c81d80e807102c00e2000fd07a037019a0bc05681f2020e006001f00f00700300102c008003081780b00500105f810007f03d01d80bc03ebc02000f207603401600712c01e00ec06002f01680a4019ba0d4051826c130095ed06683141600a00488238021520a004c8258128091f2627fefe27ded6279eae273e86271e5e26be362679fe2819d627b9ae27798627595e26f93626d90e2698be25f81e251,0x12d7128e125e123b11f211a91160111710b3106a10210fbd0f0b0e8e0e520e090d7f0d0e0c910c3a0be30b8c0b350ade0a8809f1096608dc0878082207be0768071106d5067e062705d1055404fd04a6044203de0387033002d90275022c01c901800168015001380120010800f000d800c000a80090007800600048003000180000)) else (if page < 32 then (0x8003e41e60d8060c701e60d006403041600a004701f409003c01000740340108003c41820bb04880ee000ff07983c41820af03f4001e60cd06402f00f8048ac03f81f40e407102b00ec06002d011008003a01a00900300140068e01f40e405601e008804001d00d004801800a0035f80fe07d03d01c40bc03e017c001c20c105f02f0160099f306403040fe06102f013c09003e01e008003e01d00d0046380f306403040c204801e008003a01a00a0047cc1780bb0578268075fa0f3078837017607cf3078832015e04e0247702ec1600af053023b981ac0c8063821a020f30608290128041e703cc1900c105202500900410188047e01e60e006c8323cc18a0ac05402940491804c016008203800e8064011e00ac03881b80d805002480f005a02a01480333c16e04f02280dee01600a905302901110007e03841bc0da06c03501a00ccba03d013c07c03b01b807c03a019ff07903bc1c80cf0517f83f41dc0de06082f817607e9701c40ce03e01d80c005e02d0137f83c81e20ef072028bfc1e40df06a033c125fe0f2078839c19e0cd062830417c0b004e02481200450207141e40e606682bc1560a2049021b201820bc056824812008c045022410c0840164e80f403e01e00ec05401a8802400a002000e804401c00b0045e00fa07903a0184092038014f7033c17c0af05482981233c09001f00ec06002d010007c03a01600880380111801c00dc04001900a004400f0107f03f01e20c104981f3b817c0b0057829811dd20e705f02e016e093f806402e013209304454024007003001480980480200088038018008c105f02f0170081018e802c01400910460223f01f00f5072024f0015806c02080ec07003001780b4048020e2839419b1e02780f804001f00d005abc0de03f01800be05d02b013af808003e81d00b603c01d80763c05902b80f804001f00d7f83e41c00c105f02f013c09c04c01000413c09c02e00f8078037010007c03a01a00c803a3809c03d816c07802000e80536c0c105b80dec208003c81d80b002000c805bf41f40f906e03040f91804c016004001900b00239e0c1020e082dc0820379601c40d803c01d80bc05a024,0x18b8187b17bc1772171b16c415ec154714e3148c13ce133612ed12a4125b121211d6118c110e10d2108910250f8e0f520f090e980e280ddf0d7c0d0b0cc20c790bbb0b4a0ab30a5c09eb09870931088d082907d20789074006f70660061705ce0592050804e5048e042a03c6036f02e5024e01ea01ba0156010d00b6009300640000) else (if page < 33 then (0xf306283041780b805882ac114015f3068033c18a0b00500244118010f306c03201820be04f02000f206102f013c09003e0100047cc1900c105f0228090036a083f81e60bc05d82b813c08003f81b80bc03e01d00dc05e02000f803bcc1e20c805f02f01600a004f0210090010f306082c41560910457983c41900c004f820009003c0108042c008003f81f40c204f0100074023e60be05d827c13a03a8e03cc1900be05e02bc13804801e00800280119703cc1900be05e02000fe04f024010407c03c01c008003a014008cb81e60c805e02680fe04f02400f806001ff306f032017c09f0470210090041010e803141400910470214021f80f30780320090041018f982f81780bb04f0270075e60c802400ee000c105682a4140040fc07802000fa07a03a01c40dc06c03401400790007e83cc1c00c80608270091e60f00748320151e60f007783381620ab8003cc1e20de064030013007c03c018009004101f00f0040011f306e02f014009d04d024410c01c8003f41e60e1068033c190048020808403d0007983841900c104f81f80910007e83cc1c00c805e02700914008003f01e60f0070833c19009f040012008203e01e00840210007c83cc1e00e10640266000f3067832018209f03f012282100079838419e0c804882000e2048020808403dce08003cc1d00c803c0122e00f004001c40d806802780c3cc1c20dd068032018a0a004e824411df80f307002f014009d04d02500391c03e818408a03c010007400bf00f307803a4191f808003f81f40e8071036013c07803b00ff9832018a09d0488237e41e60e106402801320940488063cc1c00c802400ec04001f8003e41e60e0064030413a0408003cc1c20c804e81f0091fa0f30760370179700b705782a41480910447382000f306c03200f00488003cc1b80c805d81f00917e04001fc0fa06e02f00f80770007983601900b803c0123cc1c00d906402636817409e04d82481150007f83cc19e0be03f4602000f307883701b20cd064030414009a024010404001c8003cc1e20ee068033419004802080c405f8a0bc050027413408500e5f810007f03e81c409e03e01d807ec010007983801900c104d02000e204f024008003e01ce405a02b008803a015009002800d7808e03e01b808003e01e40ec07203001680ac03c01c008003a01a00a004a000f307083200fe07702400dc03e017bc03e010007903a017c0ae03897047816e0ae03700f806e030017808003e01a0074001fe0f3078838419e07e,0x1c7c1c0c1b9c1ade1a8819a2191818cf185217e1179817001627159c151f14c91473141d13ee13a4130d12a9126d1224115810e8105d0ff90f950ec90e720e0e0d690d120cae0c310bc10b5d0b210a970a4e09de0988092408cd0891083b07e4078d072906d20696064d0603054404b9046303f2034002d101de016000fc00570000) else (0xa083f81e60bc05d82b813c08003f81c40bc03e01d00dc05e02000f803bcc1c00c805f0278100050024010407c03c0180082000f3070032017c09e03f0123f01e60e00640278100048018008002100079830417c0bb04f024408003af306403001000480107002000fd079838419009f0240042820fc079838419e0c804f82441000710240107cc19009f02401040730007f83cc19e0bb04ff9827813809b04579838419e0c806282c013a0910084001e60c8060012007e01f8083cc19008002479832017809f0308120082021fe07983201820bf04f02000f2071030813c09002000d79832018209f0240084023bc0cf05f02ec1440a004f826c132084,0x7e80702065e05fa057d050c04c3045203ba0371032702eb027b022401e7018400d3007d0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2130 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<6082 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank) i else 0x200000000000000004008000000000000180040004000000180020000400000004480800180004000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6083 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6083 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6083 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6083 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6083 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6083 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6083 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6083 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6083 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6083 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6083 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6083 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6083 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6083 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6083 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6083 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6083 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6083 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<6083 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<6083 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<6083 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<6083 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<6083 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<6083 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<6083 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<6083 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<6083 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<6083 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<6083 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<6083 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<6083 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<6083 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<6083 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 18, refAt (2112+i.val)<6083 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2130) : refAt i<6083 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_17 : i<1088
  · by_cases he0_8 : i<512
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
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
        · by_cases he10_11 : i<704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
      · by_cases he12_14 : i<896
        · by_cases he12_13 : i<832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
        · by_cases he14_15 : i<960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · by_cases he15_16 : i<1024
            · have h := seedPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := seedPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases he17_25 : i<1600
    · by_cases he17_21 : i<1344
      · by_cases he17_19 : i<1216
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
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
    · by_cases he25_29 : i<1856
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
      · by_cases he29_31 : i<1984
        · by_cases he29_30 : i<1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases he31_32 : i<2048
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases he32_33 : i<2112
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<6083, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2130) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6083, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2130
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x819008ec20a4023b0ef3008ec208c023b0ed9008ec3b5c023b0e97008ec3acc023b0405008ec0cfc023b0953008ec1b84023b108d008ec41f4023b07b9008ec3864023b0e85008ec1594023b0559008ec23f4023b108f008ec0fb4023b011d0251c1f4c0cd1033f819480cfe008210768135c211c04d7007d0135c258404d708cb0135c417404d7093b0135c426404d70e710135c422404d708190135c20a404d70ef30135c208c04d70ed90135c3b5c04d7066b0135c19b404d7105f0135c426c04d707c50135c167c04d70ddd0135c41e404d710730135c079404d70dbf0135c3fbc04d7108d0135c081404d7088f0135c254c04d702110135c01941f35007d84b0801f61196007d882e801f61276007d884c801f61ce2007d840c801f61052007d8779801f61046007d876c801f61da6007d874b801f61d66007d84ab801f600fa026b819f809ae0946026b833b809ae0ce6026b84b1809ae1226026b818f809ae02c6026b80b3809ae02b2026b80af809ae103a026b84ae809ae11fa026b8478809ae1dd2026b8725809ae1cd2026b8412809ae1cca026b8135814260f7e0509870d814261d0a0509839b814261efe050983dc814260ad605098458814261bbe0f5c8251c4224094710990251c3bb40947105d0251c24ec09470e710251c3b6409470ed70251c19b40947107b0251c058c0947016f0251c244c094705fd047e40cfe00fa033f83ec80cfe12c2033f846580cfe20ba033f849d80cfe2132033f873880cfe2112033f840c80cfe1052033f877980cfe1046033f874b80cfe1d66033f842380cfe067e04a383398128e122604a381a18128e103a04a387748128e104a04a384138128e008204a382518142612ba05098371814260a1205c983458172620fa05c98734817261c3205c98478817261d0a05c980aa817260aca08fc8284c255c0a1308cb0284c42640a13105d0284c24ec0a1306770284c258c0a13031f0284c19c40a1309250284c42240a130eed0284c17340a1306810284c223c0a13101b0284c370c0a1300650284c3ffc0a13101d0284c02840a130e010284c11740a1302d70284c121c08f504a3884c8128e20ba04a3849d8128e0ce604a384898128e211204a387768128e1ce204a3840c8128e105204a387798128e104604a3876c8128e1da604a3874f8128e1d2e04a380ad8128e02c204a382848128e11fa04a384788128e1c9604a387348128e20b604a387328128e0b9a04a383df8128e1c36057e81a1c41740687093b01a1c19cc0687091301a1c19dc0687084701a1c1f6406870e7101a1c20640687082901a1c3bcc0687082301a1c3b6406870ed301a1c3ae406870eb701a1c3a5c06870eb301a1c1a1c0687068301a1c41840687015701a1c0574068708fd01a1c23c406870e4b01a1c399406870e1b01a1c3a14068706e901a1c404c0687056501a1c41f40687080103a340cfe108e033f83ec80cfe20ba033f849d80cfe1ce2033f840c80cfe1052033f877980cfe1046033f841080cfe1d3a033f874b80cfe20be033f884d80cfe0f8e033f82e480cfe2062033f883080cfe0d2e033f883a80cfe1cae033f834f80cfe0b56033f83f881c0a00fb1089003ec426400fb0eed003ec255c00fb0961003ec232c00fb105d003ec24ec00fb0e71003ec206400fb0829003ec3b5400fb0ed3003ec427400fb0273003ec257400fb0fed003ec19dc00fb0671003ec19cc00fb0963003ec249400fb0913003ec0c7c00fb0031003ec01f4067f081d019fc3ba4067f0825019fc09ac067f040d019fc069c067f04eb019fc1174067f095f019fc3ffc067f0e6d019fc1dcc067f07ef019fc1c7c067f0333019fc23c4067f033f01a1c0384027d01a784658069e09f201a7827d8069e014601a783e28419a00fb08cb003ec427400fb1099003ec417400fb093b003ec258400fb0fed003ec19cc00fb0913003ec00c400fb0957003ec19dc00fb0963003ec0c7c00fb0671003ec249400fb1089003ec3bb400fb0e71003ec206400fb0829003ec3bcc00fb0821003ec237400fb086b003ec3b6400fb0ed7003ec201400fb0ddd003ec1a1c00fb0eef003ec083c00fb0211003ec085400fb0343003ec140c00fb00a3003ec028400fb07c5003ec01ac00fb0065003ec019c00fb0669003ec223c00fb07d3003ec050c00fb01a7003ec13bc00fb04a3003ec403400fb08b1003ec0c1400fb1037003ec01f41bcf033506f3c3be41bcf0de7081cc09ec1bc5100d83e3840361c7a103887f6c42241fdb109907f6c3bb41fdb027307f6c25741fdb095707f6c232c1fdb105d07f6c24ec1fdb0e7107f6c3b641fdb0ed707f6c19ac1fdb105f07f6c427c1fdb107b07f6c1f141fdb059f07f6c0c7c1fdb0ddd07f6c41e41fdb10a107f6c3bbc1fdb026b07f6c08441fdb0fe507f6c028c1fdb0031048943bb611960eed882e83bb612760eed873883bb61db20eed876b83bb60fc20eed833583bb620be0eed884f83bb60b3e0eed80fb841e204e709570139c232c04e7105d0139c206404e708290139c09cc1ddb081d0776c3ba41ddb08250776c0c741ddb093b0776c42641ddb0e710776c41ec1ddb06770776c258c1ddb05090776c22c41ddb0ddf0776c41bc1ddb0fed0776c0cfc1ddb07c508334142620ba0509849d8142621320509833881426124a0509833b8142612c60509840c8142610520509840e814261dd2050984128142612ae05098465814262112050983e3814262056050984af81426210a0509822e814260f8a05098776814260a12100c883dc255c20f708cb083dc417420f70819083dc20a420f7081d083dc3ba420f70825083dc0c7420f7093b083dc426420f70e71083dc422420f7105f083dc40ac20f7095f083dc3f6c20f502738465809ce2112027386ee809ce04e610a383f08428e03d6109e8139c255c04e702730851c232c2147105d0851c24ec214710990851c39c4214710a10851c19dc214706710851c19cc214709630851c2494214709130851c0c7c21470eef0851c00c42145) (ReplayFast.packedGroup 3 0x913008ec19c4023b0925008ec19dc023b0963008ec1f84023b007d008ec211c023b05d1008ec2584023b08cb008ec39c4023b0819008ec20a4023b0ef3008ec208c023b0ed9008ec3b5c023b0eb9008ec3a5c023b0eb3008ec3aec023b0ddd008ec1a14023b0dbf008ec0814023b011d0251c2574094706eb0251c0cfc094709530251c42340947107d0251c386409470e850251c1594094705590251c423c094706690251c1f4c0c21033f820680cfa023b0961008ec3774023b026b008ec1f84023b105d008ec24ec023b1099008ec19c4023b0925008ec36fc023b0205008ec084c023b0685008ec19cc023b0913008ec19dc023b0963008ec01f4023b0847008ec1744023b08cb008ec39c4023b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11d82e88047604d6011d83f0804760cee011d8338804760ce6011d84b180476124a011d848980476023a04a3840e8128e1dd204a384128128e065204a382068128e008204a380d38128e09d604a3822e8128e12be04a387368128e0ee604a383458128e0ff604a383278128e0c920726808ec4264023b105d008ec24ec023b026b008ec19cc023b) (ReplayFast.packedGroup 1 0x11d803e804761196011d882e804761276011d884c804761ce2011d8844804761032011d8414804761daa011d8769804761d6e011d875980476108e))))
def a0 : List (Nat × Nat) := [(62,0x7e03cc1c00c804f0200090020), (142,0xfc079832013c08002400c0040010), (211,0x17f079832017809e03f817809e04801f00c004000e), (313,0x79838019009e04001f40e204801f00c0040011), (415,0xa083f81e60bc05d82b813c08003f813c07c03a01b80bc04001f), (417,0x2000fc07983201820bf0240104062010), (2054,0x7e03cc1c00bc0500274134099)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x105d003ec24ec00fb0009003ec19d400fb0e71003ec3b6400fb0ed7003ec19ac00fb05a3003ec41e400fb0dbf003ec41b400fb08b1003ec0c1400fb0ddf003ec1f1400fb0e6b003ec39b400fb088f003ec257c00fb0d9b003ec380400fb02d7003ec023400fb0099003ec083c00fb0485003ec01cc00fb0205003ec069408f50009882e8002612760009884c800261ce20009884480026103200098414800261de600098411800261db200098769800261d2e0009875980026119600098004801f6101e007d87fb801f61d0a007d870d801f61c3a007d87ba801f61cca007d8492801f60fba007d8735801f61cd2007d8736801f6111e007d8478801f612be007d8032801f600fa011d83f0804760cee011d8339804760d06011d84b1804761226011d840e8047608ba011d8070804761dd2011d80d780476104a011d80de804760082011d81948028200fb08cb003ec426400fb105d003ec206400fb0829003ec3bcc00fb0823003ec3a5c00fb0eb3003ec24ec00fb0e71003ec422400fb0009003ec203c00fb0ff7003ec3a1400fb0e1b003ec3b4c00fb0e1d003ec3dd400fb0925003ec3b6400fb0e65003ec39ac00fb088f003ec019400fb0e6d003ec257c00fb0ed7003ec3cec00fb07f1003ec417c00fb1029003ec255c00fb109f003ec0b5c00fb031f003ec117400fb0f8b019a4002620ba0009849d800262132000987388002621120009840c800261052000987798002610460009876c800261da60009874f800261d2e0009803e800260012011d808e8069e0ce601a784898069e034e01f780b1807de02b201f780af807de11fa01f78478807de1c9601f78734807de20b601f78732807de0b9601f782e7807de0f7e01f7870d815fa034f109900d3c4174034f093b00d3c4224034f007d00d3c0024034f011d00d3c19cc034f091300d3c19c4034f092500d3c19dc034f096300d3c1f84034f07d900d3c232c034f0e7100d3c2064034f082900d3c211c034f034300d3c1744034f081d00d3c1a2c034f0ee900d3c39ac034f0e6d00d3c2094034f088f00d3c257c034f004100d3c0ca4034f040d00d3c0194034f045d00d3c0284034f04f90275404760fb2011d882e804761276011d8738804761032011d8414804761de6011d84118047620be011d82e5804760d1e011d834b804761f0a011d8830804761caa011d872b804761fba011d84238047620ea011d8818804760dd6011d870a83e8a0013007d0004c232c0013105d0004c24ec001310990004c39c4001310890004c2064001308290004c3b5400130ed30004c04740013000900d3c1f84034f067700d3c19c4034f067300d3c258c034f092500d3c244c034f003100d3c07dc034f081d00d3c3ba4034f082500d3c0ca4034f040d00d3c069c042704eb0109c401c0427045d0109c02840427095f0109c053c0427042d0109c39b4042707730109c04fc042707fb0109c0384042708f10109c1c7c0427095d0109c09b4083501f78465807de023a01f7884c807de20ba01f7849d807de001201f78339807de122601f78018807de0ce201f78492807de0cee01f784b1807de0fc201f7803e807de12c201f78738807de211201f7876c807de1dae01f7874d807de1d6e01f786ee807de0d0e01f78342807de0d0601f786df807de040a01f78106807de042201f7810a807de092601f7819f807de12a601f780fb8084e0dbe02138109809ae04d6047383e9811ce0cd2047383e2811ce211e04738051811ce1c1604738716811ce1c66047383f9811ce1fc206d08135c200c04d709130135c422404d701410135c050c04d708010135c038404d707510135c23c404d707fb0135c1c7c04d7095f0135c380404d7045d023e4084e0fea021384658084e20ba0213840c8084e1052021387798084e10460213874b8084e1d6602138109809ae0f8a026b8051809ae0152026b83f9809ae0f82026b8032809ae0e26026b8447809ae0df6026b87a1809ae1c2a0e848109c1f1c042707f50109c41740427093b0109c39c4042708190109c20a404270ef30109c208c04270e970109c3acc042710110109c3a14042706fb0109c40540e2101f78489807de119601f7882e807de127601f7876c807de1dae01f784ae807de080a01f7809f807de028201f783e7807de01c201f783e9807de11e201f78334807de0f8a01f78054807de0f8201f78032807de200e01f78447807de208a01f784af807de206a01f78700807de1e6601f782fc807de0fde01f7872f8166a0013011d0004c01f4001308cb0004c41740013093b0004c426400130e710004c4224001308190004c20a400130ed90004c3b5c0013066b0004c19b40013105f0004c1f1400130e310004c172c001310790004c3e34001302130004c2074001306910004c3ba4001307dd0004c39ac00130e690004c39b4001308250004c209c0013088f0004c23c40013095f0004c002403ef01b100fbc07dc04d7101704b1406c600ca01b187cd806c6016601b18082806c6037a01b1803a806c61f0e01b186d7806c61b6e01b180d8809ae08e600f08109c42640427105d0109c24ec04270e710109c3b6404270ed70109c19ac0427066d0109c38c4042710790109c01f40427105f0109c172c042707d30109c1f140427011d0109c2584042708cb0109c422404270eb90109c3aec04270ddd0109c36fc042701e50109c0814042702110109c084c04d702150135c09ac0b9304a302e4c17240c6b095d031ac3f940c6b0913031ac18440c6b0031031ac19140c6b00a9031ac3fbc0c6b00650447417261db205c9882e81726127605c98738817261dae05c98336817260fa605c9828481726122605c9801881726080a01408284c3b640a13105d0284c24ec0a130e710284c3b5c0a13066d0284c1f4c0a1305fd0284c23f40a1303ed0284c047c0a130da10284c23c40a130e690284c18d40d2d04a380198128e065200a28135c232c04d70ed70135c3b5404d709630135c405c04d707950135c254c04d707f30135c00cc0145) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x106d008ec22c4023b0d9b008ec0474034f0e6b0447406960b8201a5883981a3a00fb105d003ec24ec00fb0009003ec426400fb0675003ec41b400fb08b1003ec0c1400fb0ddf003ec39c400fb0ed9003ec3b5c00fb066b003ec168c00fb1079003ec1f1400fb066d003ec422400fb0ed5003ec36fc00fb007d00d2c0474034b008d00d2c083c034b020500d2c079c034b01e300d2c258c034b104300d2c244c034b079500d2c1e5c034b0ff900d2c16dc034b1053034b4047620ba011d849d804761ce2011d876c804761dae011d833a804760cd6011d82d18047620da011d8458804760cda011d840c804761052011d8779804761046011d86cd8047620fe011d8447804760b7e0696803ec426400fb) (ReplayFast.packedGroup 2 0x1a7882e8069e127601a787388069e1db201a7876b8069e0cea01a783358069e1d7601a7840c8069e105201a787798069e104601a784108069e0d3e01a787b18069e0b8601a788368069e116201a786ef8069e0b4601a783e28069e0cda01a784238069e20e601a783738069e0ae20ffc808ec4174023b093b008ec19d4023b))))
def a1 : List (Nat × Nat) := [(4,0x1e60c804f0200090020), (62,0xf306402000fa0610240104060020), (142,0x4001e60c8060827c090015), (210,0x2000f306082f81780ab04f8244114040), (211,0x4701e60e1066832018209f03e8120040010), (216,0x2d815009803c813c07c03801b80c005202000f8068032008), (593,0x11e04f01fc09e03e010007c034011), (644,0x12c08003cc1900c105f02bc14007d0388120078030)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab849d802ae006a00ab8738802ae001200ab83e5802ae211200ab8779802ae104600ab8423802ae213600ab833b802ae0ce600ab84b1802ae122600ab8194802ae008200ab8206802ae015600bd8846802f60d1600bd8458802f61cd600bd805b8223a015700350055c41740157093b0055c19cc015709130055c19c4015709250055c19dc015709630055c1f84015710890055c3b5401570ed30055c193c015706490055c19fc015708f10055c4154015700e10055c04fc015704fb0055c13ac0157045d0055c1dcc12bd007d8029801f620ba007d849d801f6006a007d8738801f60012007d83e5801f62112007d840c801f61052007d8779801f61046007d876c801f61da6007d874f801f61d76007d84ab801f6018e007d805e801f60186007d8423801f61162007d8447801f62056007d8735801f6201a007d871e801f61fb6007d8732801f60b3e007d87a8801f61c3a007d829e83bea00a7105d0029c24ec00a700350029c39c400a700090029c1f2c00a708190029c20a400a70ef30029c208c00a70ed90029c3b4c00a70e970029c3acc00a700c90029c030400a700bb0029c031400a709570029c223c00a708b10029c211c00a70e6b0029c38f400a710310029c399400a705ab0029c387400a706fb0742400d600120035849f800d600fa00358465800d60156003584b0800d6006a005386ee8014e00a600cd8838841820157007d0055c232c0157093f0055c207c015700090055c42240157105d0055c24ec0157080f0055c39dc015710870055c255c015710970055c40a4015700cd0458400d600fa00358465800d620ba0035840c800d610520035840f800d61dd200358413800d6127e00358004800d60f9600358844800d61de600358411800d61276003584b0800d61bba0035801a802ae1cea00ab8458802ae019e00ab8066802ae12ae00ab8423802ae20e200ab8382802ae0aea00ab8370802ae12ba00ab8831802ae208200ab8832802ae0fc21046801ac24fc006b0961001ac3774006b105d001ac24ec006b1089001ac2064006b0829001ac207c006b0ee9001ac209c006b007d001ac232c006b1091001ac258c006b1093001ac2094006b0009001ac3b64006b0ed7001ac421c006b0957001ac02ac006b07e1001ac19ec006b05a9001ac0804006b0913001ac19a4006b0215001ac1034006b07d3001ac0504006b0035008ec211c023b1071008ec425412b900ab8843802ae12ae00ab8382802ae0f9600ab882e802ae103200ab8414802ae1de600ab8411802ae127600ab876c802ae1dae00ab875d802ae20da00ab8335802ae116200ab8066802ae019600ab8423802ae111e00ab82ba802ae0dc200ab88318420200fb105d003ec206400fb0829003ec207c00fb0ee9003ec209c00fb0825003ec24fc00fb0009003ec1f2c00fb1089003ec3bcc00fb0823003ec24ec00fb0ed9003ec3b5c00fb0ed5003ec3b4c00fb0e9d003ec3a5c00fb0eb3003ec032400fb00c1003ec02ec00fb00ab003ec031400fb0957003ec223c00fb08b1003ec211c00fb0e3d003ec40a400fb0e75003ec40c400fb108d003ec1b8400fb102f003ec203c00fb0ddd003ec16ac00fb07d9003ec257c00fb06fb003ec40ec00fb0e01003ec372c00fb0e85003ec1b2c00fb06c9003ec080400fb0e1d003ec3f3c00fb0493003ec399400fb07ef003ec399c00fb047b003ec249400fb045d003ec1e6412c5000988448002620ba0009840c800261052000987798002610460009849d800261db20009876b800261da60009874b800261d660009884c800261ce200098004801f60cea007d8836801f60cd6007d8336801f61162007d83e2801f60b46007d883c801f6023a007d803e8057612c2015d879e805762042015d87fb8057620ae015d83f8805761d0a015d82e1805762096015d870d805761c3a015d8732805760fba015d87348057611e2015d80b7805760d1e015d80ae8058a02df07ff00b7c1f4c02df0eb900b7c3acc02df0ebb00b7c186402df061100b7c18ec0e79016386ed8058e03ce016380468058e041e0204803ec417400fb093b003ec426400fb0009003ec19d400fb0e71003ec422400fb007d00b1c1f6402c7016300b7c069c02df068f00b7c170c12ad016383ec8058e1db20163882e8058e1276016387388058e1dae0163833a8058e0cda016380ae8058e11e2016387348058e0d2e016382e08058e108e016380b1805be02de01e384898078e0bfa08fc80aec417402bb093b00aec057403c7016900f1c244c03c705fd047e401f62112007d884c801f60012007d808e801f620ba007d849d801f60cea007d8738801f61db2007d876b801f60cd6007d82d1801f620f2007d8336801f60fa6007d8836801f61032007d8414801f61d72007d875d801f600fa01e3840e8078e034a01e387748078e108e01e384128078e104e01e388218078e034e01e384ab8078e0b8601e387a28078e0d1e01e383ee8078e1cd201e387368078e11e201e384af8078e1c0201e3822e8078e03c601f58489807d60c2201f58206807d6006a01f58322807d612ba01f581dd807d603ea01f780a0807de0916047c80f1c22c403c70ddf00f1c417403c7093b00f1c39c403c7063b00f1c41ac03c7095d00f1c04ac0a1101a780048069e211201a7884c8069e20ba01a7840c8069e105201a7840e8069e1dd201a784138069e208601a784128069e127601a787388069e0cea01a7876c8069e1dae01a783368069e0cd601a782d18069e034a01a784238069e20da01a784588069e1bbe01a7808e8069e0f8a01a787f58069e0676106e803ec417400fb093b003ec002400fb1099003ec19d400fb106d003ec22c400fb0ddf003ec422400fb011d003ec39c400fb0ed9003ec3b5c00fb066b003ec168c00fb1079003ec1f1400fb0dbf003ec01f4034f095700d3c170c034f104b00d3c079c034f020500d3c083c034f021500d3c0234034f07f100d3c0c24034f095100d3c069c03c7106900f1c254c03c7070500f1c1b640e25) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x105d003ec206400fb0829003ec232c00fb0053003ec207400fb0ee9003ec209c00fb0825003ec24ec00fb0035003ec39c400fb0009003ec1f2c00fb1089003ec3bcc00fb0823003ec3b6400fb0ed3003ec3a5c00fb0eb3003ec258400fb007d005ec1fd4017b00ab005ec02e4017b00bf005ec22c4017b088f005ec39ac017b0e3d005ec3d24017b0e65005ec1f84017b0677005ec19c4017b0673005ec3874017b0963005ec2494017b0913005ec3a14017b0329005ec1034017b06fb005ec1b64017b0711005ec1fbc017b06f3005ec257c017b0e01005ec3714017b045d005ec11ec017b05130275402ae20ba00ab840c802ae105200ab8465802ae00a600ab840e802ae1dd200ab8413802ae104a) (ReplayFast.packedGroup 2 0x7d8465801f620ba007d849d801f6006a007d8738801f60012007d8844801f61032007d8414801f61de6007d8411801f61db2007d8769801f61d2e007d8759801f600fa00ab8407802ae1fee00ab8742802ae1c3600ab870e802ae1cca00ab8735802ae111e00ab805f802ae018600ab80558255a00fb))))
def a2 : List (Nat × Nat) := [(4,0xf30640200090020), (26,0xf30640300100048), (41,0x1e60c8040012008201f), (62,0x1e60c804f0200090030), (177,0x4e02000fe05c02080e006e0300100074034014), (183,0x3cc1da0cc06082c415608a)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d83e1801b61db2006d876a801b60b06006d879c801b61c4606628029c0b5400a700650039400d6110e003582fe8220a00130ed90004c3b5c00130ed30004c41740013093b0004c0024006b0813001ac00d400a70e710029c014c00db06750036c19ac00db066d0036c168c00db006d003ec170c00fb104b003ec01f401770f45005dc1a3c01770e6d005dc257c01770515005dc258401770f3d005dc3fdc02dd007d8029801f60012007d8409801f6006a007d8036801f62096007d82e1801f620ba007d849d801f60cea007d8738801f61dae007d8769801f61f0a007d828d801f60a46007d8290801f62046007d881f801f612c2007d879e801f612ba007d84af801f60eda007d83a781a5a00db105d0036c24ec00db00530036c00d400db06750036c41b400db00090036c204c00db08190036c20a400db09570036c415c00db09610036c14b400db05190036c207400db10430036c209c1dd10053882e8014e12760053801a8014e1ce2005380048014e10260053840c8014e1052005387798014e10460053876c8014e1dae005387698014e1d720053874b8014e1d660053875d8014e00da00538029801f612c2007d879e801f61fee007d8814801f61d0a007d882f801f61c12007d870d801f61c3a007d833b801f60ce6007d8847801f61cca007d84b1801f60cd2007d8736801f60fa6007d84af801f60c22007d828e801f60e6a095c8029c01b400a7105d0029c206400a708290029c014c00fb081d003ec3ba400fb0825003ec232c00fb093b003ec00d400fb0e71003ec002400fb0813003ec3b5400fb0ed3003ec01f4017707e1005dc19dc01770671005dc19cc01770963005dc249401770913005dc0ca401770517005dc145401770041005dc25740177095f005dc3ffc01770e6d005dc1dcc017707ef005dc1bcc0177071f005dc223c017708f1005dc0384017700ab005dc1f2c017700bf005dc1a2c0177064f0423402ae00ca00ab86e1802ae014200ab8059802ae037a00ab8039802ae1b5e01b2803ec01b400fb105d003ec206400fb0829003ec014c00fb081d003ec3ba400fb0827003ec24ec00fb0035003ec39c400fb0009003ec204c00fb105f003ec3d2400fb0e6d003ec257c00fb0515003ec405c12c5006d8029801b620ba006d849d801b6006a006d8738801b60012006d8409801b612ae006d8036801f60a3e007d828c801f612be007d84b0801f6205610488036c00d400db00090036c204c00db105d0036c24ec00db09630036c19dc213d0053882e8014e12760053801a8014e1ce2005380048014e10260053840c8014e1052005387798014e10460053876c8014e1da60053874b8014e1d6600538029801b600da007d87fb801f62052007d8742801f620be007d870d801f61c3a007d83418399200db00530036c00d400db0f850036c417400db093b0036c39c400db00090036c204c00db0ed70036c3b5400db052b0036c14a400db051b0036c257400db095f0036c40fc00db09630036c39b400db06770036c1e5c00db105f0036c1d3400db05cb034b4014e006a005380048014e10260053882e8014e1276005384ab8014e0a4a005384b18014e0cee109e801ac0024006b0813001ac4174006b0819001ac20a4006b0ef3001ac208c006b093b001ac3b64006b0ed7001ac3b4c006b0e97001ac3acc006b081f001ac24fc006b0ee9001ac209c006b00350029c258400a70f3d0029c408400a70e770029c1adc00a70e850029c386c00a70e1d0029c399400a700530036c1f2400db10910036c258c00db05250036c148c00db05210036c07e400db09570036c257400db095f0036c425c00db07050036c40a400db06df0036c39bc00db08b10036c413400db0ddb08284014e006a0053849f8014e0012005384098014e119600538029801b601a2006d805d801b612ae006d8814822c200a700090029c204c00a708cb0029c422c00a70ed90029c417400a708190029c20a400a70ef30029c208c00a70e970029c3acc00a7093b0029c00d400a710210029c3b5c00a709610029c3b4c00a70f3d0029c1adc00a70e850029c386c00a70e770029c387400a70e650029c1f7400a70e090029c207c00a70ee90029c209400a7093f0029c3ae400a70ebb0029c014c00db10290036c22c400db108f0036c376c00db0fe90036c19a400db09130036c1f4c00db00410036c184400db07350036c257400db017d0036c101c00db02030036c08540281005380048014e1026005384658014e21160053876c8014e20ba0053840c8014e1052005387798014e10460053874b8014e1d660053849d8014e006a005388108014e1dae005384b08014e1da60053879e8014e0d6e005387428014e1c360053873b8014e1c3a005387328014e0fba0053840f8014e1dd2005384128014e127e005384ab8014e063a005382988014e0a4a005382978014e12ba005384b18014e213e005384af8014e0e6a0053833c8014e0cfa005387378014e11fa005384928014e1226005384478014e1bb2005380ab8014e0082005380328014e04060053810880282006b105d001ac2064006b0829001ac207c006b0ee9001ac209c006b093f001ac0024006b0813001ac14b4006b052b001ac146c006b0957001ac2574006b100104b14002620ba0009849d800261db20009876b80026211200098004800d60f960035801a8014e1ce200538029801b60cea006d8841801b620da006d8335801b60cda006d8423801b61162006d82d1801b620e6006d80d2801b60196006d834b801b61cd6088e8029c417400a7093b0029c00d400a70e710029c002400a707cb0029c422400a708190029c20a400a708cb0029c014c00db081d0036c3ba400db08250036c01f400db07d90036c1a3c00db068b0036c1f8400db06770036c19c400db06730036c1f7400db0e6b0036c39a400db0e6d0036c258c00db09250036c244c00db088f0036c23c400db095f0036c0ca400db045d0036c03b400db040d0036c01b4015704eb0055c13fc035d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xed9008ec3b54023b05e1008ec160c0cc500e1876c803861da600e18759803861d7600e1871e803860b5a00e18732803861c2e00e1830d803860f9a05d88068c1ef401a305c50068c40c420f900cf81f58033e12ca00cf83ff8033e07da00cf84828033e1c9600cf83208033e0aca061c8066c1f0c019b0ed90066c3b4c019b0e650066c17c40b2900cb803f8023201930e9f0064c3aec019307d70064c3ddc0193060903164031e1b7e00c786e5824ca014b0065005240316113e00c5843f80316077e00c58700811d2018702d50061c0b4c113d00bd876c802f61daa00bd832e824da01770ed9005dc3b54017707c1005dc01940177065d04954005600e60015800a801d200fb0165003ec05d411d9) (ReplayFast.packedGroup 2 0x60c36fc018300c100d7c0794035f020300d7c36ac035f006500d9400a6060600298137800a600520f3680d3c1294034f01ef00d3c204409d901a584088069609e201a5812f813ba02fb0e3d00bec16ec02fb07c302ce405760b8e015d871e805761cf6015d83e3816c2023b))))
def a3 : List (Nat × Nat) := [(4,0x3cc190048), (10,0x8c0260092038010006402c014), (20,0x80030816009a03c0100074028011), (26,0x3cc1760ab04c00b8058018), (41,0x2300980308124070037010007c032014), (54,0x7982f81700b70500274132087), (62,0x1e60ae05401c4082031), (82,0x11e04f017807c037010007c034019), (85,0x5b027813005e02c00f806e026010007c03200e), (93,0x79838017c0b8030007c032017), (94,0x3f81e60be05c02580fc036), (96,0x28013606002d8082037018009803e019), (97,0x1f00f304c01840b2049), (98,0x5e01f00f3054026010007d02c0124070018), (99,0xf807982d8082039), (100,0xf305f02ec1600af0530244116084), (101,0x11c04e017007803b010007c03a014), (102,0xf307483601780b80548280132094), (103,0xf307002f015209103e81c40da060), (104,0xf3068033c1900c50580274132091), (112,0x1e60dc05e02e01560a804e826813201c), (142,0x3cc17c0b805b82a4132087), (174,0xdc0608274134099), (190,0x17009f04e826412c088), (210,0x5f810007f03d01d809e03e), (211,0xbf02000fe07d0370178076037)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac1865083242157b0ca7064742aee19420c8e855cc328c19190ab7864f8323205a702d306454170e190a05c282e0c32140b8105bf8643816fa156b0c8102df416de190e05b68559c32040b6d05a98641816a215630c7d02d44168e190605a28557c31f40b450571863d815c20a630c7f029842ab618f605308297c31e40a5d0aab862a8311215530c55062142a9e18ae0c408551c314418810aa1862b830fa153f0c51061f42a7618a60c3c854dc313418790a998629830ea152f0c4d061d42a56189e0c388549c312c18710a918624830da151f0c33060f42a36185e0c1e8545c30cc18390a87861783072150b0c31060d42a0e18560c1a8540c30c418310a7f86158306214fb0c2d060b429ee185a0c14853cc309c18290a7786148304a14eb0c230609429ce184a0c1080e1c302c03850a71860582fea14df0c0d05fb429ae180e0bf68534c303417e90a67860382fd214cb0c0905f94298e18060bf28530c302417e10a5f860182fc214bb0c0505f74296e18020bee852cc2ffc17d9052b85f3814aa14af0be102954295617ce0bd28528c2f8417a50a4f85f182f3a149b0be305e64292e17ba0bcc8524c2f7c17950a4785ec82f2a04d70bc5013542916177e026a8102c2f1404090a4385df8081214830ba505ce428fe1e1a0b9c851ec2e9417350a3b878682e6a14730ba705cc428d617420b988519c2e9c172d0a3185d082e5a145f0b8f05c1428b61e120b828515c2e3c17010a29878482e02144f0b9105bf4289617160b7e8511c2e4416f90a2185c582df2143f0b8d05bd42876170e0b7a850cc2e2416f1052385b98148a142f0f0502914147e16e6051e850ac3c140a3d051985ba8146214270b6f028c4142616ea05088508c2dbc0a1104ff85b8813fa141f0b6b027f413be16e204ee8506c2dac09dd04e185b68138208e70b6d023940fae16d203ea8505c2d1416650a0985a282cc2140f0b4105974280e168e0b2c84ffc2d04165909fd859e82caa13f70b430594427e6167a0b2884fbc2cfc164d09f5859f82c9213e70b390592427c616760b2284f7c2cdc1645034381a182bfa13db0343057e427ae1e020afc81ddc0eec15f5033b819d82bea13cf03bb057c4279606760af8819fc0cfc15ed031f818f82bda13c7033f057a42786063e0af4819ac0cd415e50309818482bca13bf033505784277606120af0818ec0c7415dd09db818e82bb205af02d7057640c0e06060aea84ecc2b94159d09d5857382b3213a30ae105664273e15c20aca84e6c2b8c159109cb856e82b2213930ad905634271e15be0ac484e2c2b64158909c3856d82b0a13830ad50561426f615ae0ac084ddc2b4c158109b9877f82a8a136f0abb0551426d61dfe0aa084d9c2af4153d09af855b82a7a13570abd054e426a615720a9a84d3c2acc153509a5855c82a6213470ab5054b42686155e0a9684cec2ad41529099b855882a4a13330aab05494265615620a9084c8c2aac1521098f855682a3a131b0aa705474262e155a0a8c84c4c2a9c15190987855482a2a12cb0a8705354258e15060a6a84b0c2a1414d1095f8540829a212bb0a7d05334255e14fa0a6484a9c29fc14c50951853c8298a127f0a7f0530424ee14f60a5e8499c29d414bd0925853d8297212270a75052e423f614ee0a5a8478c29c414b508ed853b8296211bb0a71052c4232e14e60a568458c29cc14a9088f853782952110f0a4f051a421fe14960a328435c2944146108478526828ba10570a470517420a6149a0a2c8413c291c145908258524828aa10370a4305154206614920a288407c290c145107f585228289a0fc30a3f051341f76148a0a2483ccc28fc1449076d851d8288a0e9f0a41051041d3614760a2083a3c28e4143d073d851e828720e6b0a39050e41c4e143209fe8388c284c13f90705850b827ea0e070a1504fc41bee141e09f88379c285413ed06eb8507827da0dcf0a1104fa41b8e141609f48370c284413e506df8505827ca0db30a0d04f841b46140e09f08365c283413dd06c98503827ba0d2f0a0904f641a3e140609ec8345c282413d506878501827aa0d0b09e704e841a0e13ca09ce8340c27941399067f84f0827320cfb09e304e5419ee13ba09ca833cc278c1391067784ee827220ceb09df04e3419ce13b209c68338c277c1389066d84ec827120cd709db04e1419a613aa09c28327c276c1381064984ea827020c8b09bd04d4418ee136e09a8831ac26e4134d062d84d98269a0c3709b904d241866136609a48304c26d4134505fd84d78268a0bb309b504d041746135e09a0816ac266c05a905cf84ca80b520427099b01094172e132a021280f7c07bc1b0502d3876e8327203df01ef01694172603de0d8a82e1c31d418d505c1863a831a20b7f0c730633416de18e60c6482d4c31c418c505a38638831820ae30c6f062f414c618de0c5c8297c31b418b501c385fc8070e17d201c28296c2f9403870bd500e1414ae17a201c385e38070a041f0bc300e1c083c0385026b85db8070a03eb01f50135414a603ea0baa8292c2e8c1729052385b282d6a0a3f0b6505ac4146616c60b568284c2d8c16a904ff85b082d4a09df0b6105a84138616be0b4e8239c2d7c169903eb85ae82d2a07770b1f058a40d0e163e0b12819fc2c741621033b858e82c3a066b0b1b058640c7e16360b0a818ec2c6416110309858c82c1a06070b17058240b5e162e0b0280f1c26ec03c709ab00f1c267403c5021584cc8078e042a01e2816ac263403c502d386c68362204df0f1d06c4409ae175a0ba8812fc3c3c1751021584c88262a0427098f04c54083e17760bb48102c2ee4176902038413820aa040308250415407e61036082880fbc2064105101f5878882eba03df0f1f06c74078e1312098680e1c2ecc176101b387c1806ce103e01b387be806ce105201b3840c806ce1ba201b380f0806ce1b7e01b38101806ce042a01b38108806ce014201b380d4806ce103601b38051806ce0386014280d7c0fb4035f080300d7c05cc035f041d00d7c13840991) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd15068142c6e1a2e0d00858cc345c19fd0b178687833ea162b0d11067c42c4e1a160cf88588c344419ed0b0f8685833da161b0d0d067a42c2e1a0e0cf48584c343419e50b078683833ca160b0cf1066d42c0e19e20cd8857fc33b419b10afd86778335a15f70ceb066b42be619ca0cd2857bc339419a10af586738333a15e70ce1066742bc619ce0ccc8577c338419990aed86718332a15d70cdd066542b9e19c60cc88572c337419910ae38662832c215c30cbf077242b7e19820ee2856ec32ec1dc50adb865e83b8215b30cb7077042b5e196e0cac856ac32e41dbd0ad3865983b7a159f0ca9064c42b3619520c968565c32ac19290ac9865283252158f0cab064942b16194a0c928561c329c1921) (ReplayFast.packedGroup 2 0x16830d3f069542cfe1a760d2a859ec34fc1a510b3b869d834a216730d3d069342cde1a720d268599c34d41a450b3186988348a165f0d31069042cb61a660d1e8595c34b41a3d0b29869983472164f0d2d068e42c961a360d048591c34541a090b1f868d8340a163b))))
def a4 : List (Nat × Nat) := [(215,0x3f010007d03d01d00e206e02800f005a011), (217,0x2dc15c09e02f010406e030017808003e00e), (225,0x2d5084c42220b043021000c004), (241,0xc0042a20f0460220018008), (247,0x76907f03f00fc07c), (250,0x4e908003e810007a), (251,0x36e03a), (252,0x36e0ba), (256,0x71438004e), (257,0x7143800ce), (258,0x2aa082c10c006), (263,0x554043021000c004), (265,0x16a083c11800c), (266,0x2d40460220018008), (303,0x13ac1f407a), (309,0x2aa082c108004), (311,0x1dfc1f807c), (361,0xcdc631), (362,0x16a083c110008), (363,0x85c3f3), (385,0x10b87e2251), (388,0x10c07e624b), (398,0x2180fc44a224b), (399,0x10c87ea24b), (410,0x2190fcc4a224b), (413,0x10d07ee24b), (415,0x21a0fd44a224b), (417,0x10d87f224b), (477,0x21b0fdc4a224b), (501,0x924457), (569,0x12588b2269), (624,0x24b115c4d225f), (631,0x12608b6269), (639,0x24c11644d225f), (644,0x12688ba269), (652,0x24d116c4d225f), (655,0x93445f), (657,0x12688ba25f), (658,0x13a097e277), (660,0x13ac200080), (661,0x160042620b043021000c004), (662,0x160042220b043021000c004), (663,0xc605f5), (664,0x18d0bee237), (696,0x18c8bea22f), (721,0x18d8bf2237), (724,0x31b17dc46e22f), (731,0x18e0bf6237), (735,0x31c17e446e22f), (736,0xc705fd), (737,0x18e0bf622f), (740,0x1dfc1fc07e), (741,0xb4811800c), (743,0xb48110008), (744,0x5f42d3), (748,0xbf05a6217), (766,0x5f4215), (772,0xbf042e215), (780,0x5f82d5), (781,0xbf85aa217), (790,0xbf05a6215), (794,0x17f0b4c42e215), (797,0xbf85aa215), (802,0x1800b5442e215), (804,0x6442fb), (807,0xc905f6221), (820,0x64421b), (821,0xc9044221b), (822,0x6482fd), (824,0xc985fa221), (825,0xc905f621b), (826,0x1930bec44221b), (827,0x64c2ff), (828,0xca05fe221), (829,0xc985fa21b), (830,0x1940bf444221b), (831,0x650301), (832,0xca8602221), (833,0x1950bfc44221b), (834,0x1960c0444221b), (835,0x694323), (837,0xd30646227), (839,0x694225), (843,0xd3044e225), (868,0x698325), (869,0xd3864a227), (872,0xd30646225), (876,0x1a70c8c44e225), (879,0x69c327), (880,0xd4064e227), (881,0xd3864a225), (883,0x1a80c9444e225), (885,0x6a0329), (889,0xd48652227), (893,0xd4064e225), (897,0x1a90c9c44e225), (898,0xd50656227), (904,0xd48652225), (905,0xd5865a225), (922,0x6e434b), (926,0xdd0696231), (931,0x6e422b), (934,0x6e834d), (935,0xdd869a231), (950,0xdd069622b), (972,0x6ec34f), (1006,0xde069e231), (1008,0xdd869a22b), (1018,0x1bc0d3446222b), (1031,0x6f0351), (1036,0xde86a2231), (1037,0xde069e22b), (1042,0x1bd0d3c46222b), (1043,0x6f4353), (1044,0xdf06a6231), (1045,0xde86a222b), (1059,0x1be0d4446222b), (1077,0xdf86aa231), (1087,0xdf06a622b), (1091,0x6fc357), (1095,0x738375), (1112,0xe786ea239), (1125,0x1cf0dcc472233), (1134,0x73c377), (1142,0xe806ee239), (1144,0xe786ea233), (1150,0x1d00dd4472233), (1161,0x740379), (1170,0xe886f2239), (1177,0xe806ee233), (1181,0x1d10ddc472233), (1183,0xe906f6239), (1192,0xe886f2233), (1193,0x1d20de4472233), (1195,0x74837d), (1198,0xe906f6233), (1199,0xe986fa233), (1200,0x1d40df4472233), (1201,0xea06fe233), (1202,0x1d50dfc472233), (1219,0x1e40e7447e23d), (1220,0x7903a1), (1221,0xf2874223f), (1222,0xf2073e23d), (1223,0x1e50e7c47e23d), (1224,0x7943a3), (1226,0xf3074623f), (1228,0xf2874223d), (1229,0x1e60e8447e23d), (1230,0xf3874a23f), (1232,0xf3074623d), (1233,0x1e70e8c47e23d), (1234,0xf4074e23f), (1235,0xf3874a23d), (1236,0x1e80e9447e23d), (1237,0xf4875223f), (1239,0xf4074e23d), (1241,0x1e90e9c47e23d), (1242,0x75623f), (1243,0xf4875223d), (1244,0xea447e23d), (1245,0x7e03c9), (1246,0xfc8792247), (1248,0x7e43cb), (1249,0xfd0796247), (1250,0x7e83cd), (1251,0xfd879a247), (1252,0xfd0796245), (1253,0x7ec3cf), (1254,0xfe079e247), (1255,0x7f03d1), (1256,0xfe079e245), (1258,0x1fd0f3c48e245), (1260,0x7f43d3), (1261,0x10c07e6251), (1262,0x8603f5), (1263,0x10c87ea251), (1264,0x8643f7), (1265,0x10d07ee251), (1266,0x8683f9), (1267,0x10d87f2251), (1269,0x7f6251), (1270,0x86c3fb), (1271,0x8ac42f), (1272,0x116085e25d), (1273,0x8b0431), (1274,0x116886225d), (1275,0x22d10bc4ba259), (1276,0x8b4433), (1277,0x117086625d), (1278,0x1168862259), (1279,0x8b8435), (1281,0x117886a25d), (1283,0x1170866259), (1284,0x8bc437), (1285,0x117886a259), (1286,0x92c45b), (1287,0x12588b225f), (1288,0x93045d), (1289,0x12608b625f), (1290,0x8be269), (1291,0x11744d225f), (1292,0x25f124c4de26d), (1294,0x97c497), (1295,0x130092e26f), (1296,0x980499), (1297,0x130893226f), (1298,0x130092e26d), (1299,0x261125c4de26d), (1300,0x93626f), (1301,0x98449b), (1302,0x12644de26d), (1303,0x130893226d), (1304,0x9d04c1), (1305,0x13a8982277), (1306,0x13a097e275), (1308,0x27512fc4ee275), (1309,0x986277), (1310,0x9d44c3), (1311,0x13044ee275), (1312,0x13a8982275), (1313,0x154810c006), (1314,0x1548108004), (1315,0xaf4553), (1316,0x15f0aa6213), (1317,0xaf8555), (1318,0x15f8aaa213), (1319,0x2bf154c426211), (1320,0x15f8aaa211), (1322,0x2c01554426211), (1323,0xafc20b043021000c004), (1324,0xb4457b), (1325,0xb4857d), (1326,0x1698afa21d), (1327,0xb4c57f), (1328,0x16a0afe21d), (1329,0x1698afa219), (1330,0x2d415f443a219), (1331,0xb50581), (1332,0x16a8b0221d), (1333,0x16a0afe219), (1335,0x2d515fc43a219), (1336,0x16a8b02219), (1337,0x1730b46223), (1338,0xb985a5), (1339,0x1738b4a223), (1340,0xb9c5a7), (1341,0x1740b4e223), (1342,0x2e8169444621f), (1343,0xba05a9), (1344,0x1748b52223), (1345,0x1740b4e21f), (1346,0x2e9169c44621f), (1347,0xba45ab), (1349,0x1750b56223), (1350,0x1748b5221f), (1351,0x2ea16a444621f), (1352,0xbe85cd), (1353,0xbec5cf), (1354,0x17e0b9e22d), (1355,0xbf05d1), (1356,0x17e8ba222d), (1357,0x17e0b9e229), (1358,0x2fd173c45a229), (1359,0xbf45d3), (1360,0x17f0ba622d), (1361,0x17e8ba2229), (1363,0x2fe174445a229), (1364,0xbf85d5), (1365,0x17f0ba6229), (1366,0xc645f7), (1367,0xc685f9), (1368,0x18d0bee22f), (1369,0xc6c5fb), (1370,0x18d8bf222f), (1371,0xcb4633), (1372,0x1970c66241), (1373,0xcb8635), (1374,0x1978c6a241), (1376,0x1970c6623b), (1377,0x32f18cc48223b), (1378,0xcbc637), (1379,0x1980c6e241), (1380,0x1978c6a23b), (1381,0x33018d448223b), (1382,0xcc0639), (1383,0x1980c6e23b), (1385,0xd0865b), (1386,0x1a18cb6249), (1387,0xd0c65f), (1388,0xd0c65d), (1389,0x1a20cba249), (1390,0xd1065f), (1391,0x1a28cbe249), (1392,0xd14661), (1393,0xd2c66f), (1394,0xd5c687), (1395,0x1ac0d0e24f), (1397,0x1ab8d0a24d), (1398,0x3581a1449e24d), (1399,0xd60689), (1400,0x1ac8d1224f), (1401,0x1ac0d0e24d), (1402,0x3591a1c49e24d), (1403,0xd6468b), (1404,0x1ac8d1224d), (1405,0xd7c697), (1406,0x1b00d2e255), (1407,0xd80699), (1409,0x1b08d32255), (1410,0x3611a5c4aa24f), (1411,0xdb06b1), (1412,0x1b68d62257), (1413,0x1b60d5e255), (1414,0x36d1abc4ae255), (1415,0xdb46b3), (1416,0x1b70d66257), (1417,0x1b68d62255), (1418,0x36e1ac44ae255), (1419,0x1b70d66255), (1420,0x1ba8d8225b), (1421,0x3751afc4b6257), (1422,0xdd46c3), (1423,0x1bb0d8625b), (1425,0x1ba8d82257), (1426,0x3761b044b6257), (1427,0xe046db), (1428,0x1c10db6261), (1429,0x1c08db225b), (1430,0x3821b644c225b), (1431,0xe086dd), (1432,0x1c10db625b), (1433,0x3831b6c4c225b), (1435,0xe246eb), (1436,0x1c50dd6265), (1437,0xe286ed), (1438,0x1c58dda265), (1439,0x1c50dd6261), (1440,0x38b1bac4ca261)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8884c3c261c151109b984dc82a22136f09b70544426be135e0a8884d3c269c151109a184d082a2213330999054442636131a0a888503c3bf41511096584b2829b212c3096105364254e12a60a6c849dc24ec14d908fd847e829b2119708cb0536424fe127e0a6c8492c249414d908ed8476829b2116308b105364259612ca0a5284b0c258414a5095384a98294a1277093b0529423f611fa0a528465c232c14a5096384b18294a12bf095f05294257612ba0a5284a8c254414a5093384998294a11e308f105294211e108e0a368412c2094146d07f583fa828da10d7086b051b420a610520a36840cc2064146d07dd83ee828da0e9f074f051b41cf60e7a0a368423c211c1435082584128286a0feb07f5050d421fe10fe0a1a8415c20ac1435081b840d8286a0fc307e1050d41db60eda0a1a83a3c1d1c143509f784fb82cd214070a03059a427ee13f60b3484fac27d4166909f184f882cd213ef09f705904281614160b208500c281c164109fd84fe82c820e070703050041b9e0dce0a00836cc1b6414010697834b828020e0b0705050041bce0de60a008370c1b84140106cb8365828020d17068b0500427a6140a0a008381c1c0c13d106e78373827a20db306d904f441c4e0e2609e88388c1c4413d106fb837d827a20dc706e304f441b460da209e8834bc1a5c13d1068f8347827a20a33051905b3413fe09fe0b668270c138416cd0a17850b82d9a0a13050905b3413be09de0b668239c11cc16cd0a15850a82d9a0a33051905a4413fe09fe0b488270c138416910523829182d22142f0a1705a44284e14260b488507c283c16910ab1878182d220b7f05bf063b416a60b520c7682dbc16dc18ed05a382d1831da0a630531063b416fe0b7e0c5882d4c16a418b105c382e18316215570ab5062c42a9e15620c5882b8c15c418b10aa385518311a153b0a9d062342a8615420c46854cc2a64188d0a95854a8311a15470aa7061a42a76153a0c34854dc2aac186909d78551830d213a70a9b061a41a160d0a09d28341c1a0c13a5067d833e8274a0ceb067504e9419ae0cd609d28340c1a0413a50679833c8274a0ce3067104e94193e0c9e09d284dfc275c13a506858342826fa0d07068304df419f60cfa09be833ac19d4137d067b833d826fa0ce7067304df419ae0cd609be8334c19a4137d0a27851382e1214330a1905c2428b6145a0b848511c288c17090a1f850f82e1214530a2905c24289e144e0b76850cc286416ed0a2f851782dda145b0a2d05bb42896144a0b768565c3c1c16ed0ac985648326a15870ac3064d42b1e158e0c9a855ec2af419350ab9855c8326a15930acb064442b0e15860c888560c2b3c19110a8f856483222151b0ac1064442a16150a0c208541c2a0c18410a7d853e8308215170a8b061042a0615020c20853dc29ec18410a77853b8308214e70a73061042a16151e0c0e8541c2a14181d0a7d853e8303a13630a8d0607426b615060c0e8322c191413590635831a826b20c13060904d64186e0c3609ac82ecc17641359099f84d8826b203c701e304cf419160c8a099e831ac18d4133d063b831d8267a0c5b062d04cf418260c12099e82fec17f4133d0525829282e7a14730a3905cf428fe147e0b9e8519c28cc173d0a3b851d82e7a03eb01f505c9428e614720b928520c290417250a3f851f82e4a171f0f0b05c942d0616820d248599c2ccc1a490b2d859683492167f0b3f069242ca616520d2485c6c34bc1a490b258592833f216370b1b067e42c56162a0cfc8586c2c3419f90b238591833f216230b11067e42c2616120cfc85c5c342419f90b0585828335215eb0af5066a42bb615da0cd48578c2bc419a90ae785738335214e30cdf066a429be14de0bfc8532c299417f90a69853482ff214c30a6105fe4297614ba0bfc8537c29bc17d50a65853282faa14d70a7105f54298e14d60bea84c9c298c17d501e380f18264a05ab02d504c94084e0426099284cbc265c13250b4b85a58352216bf0b5f06a442d5e16ae0d4885a7c2d3c1a910b5d85ae83522168b0b4506a442e261aaa0d4885a5c2d2c1a6d0b4185a0834da16a30b51069b42d3e169e0d3685a3c2d1c1a6d0b3d859e834da16730b39069b42cce16660d128596c2cb41a250b2585928344a16370b1b068942cc616620d128595c2cac1a250b1f858f8344a16330b19068942c56162a0ce88586c2c3419d10b058582833a2162f0b17067442c4e16260ce88585c2c2c19d10b038581833a215fb0afd067442bd615ea0cc28576c2bb419850af9857c8330a15e70af3066142bae15d60cc280e1c070c17ad052b829582f5a14a30a5105eb4293e149e0bd68526c293417ad0a49852482f5a14ab0bdb05eb4070e03860bc88296c14b417910a51852a82f22149f0a4f05e4428d614a20bc880fac07d41469052580fa81492146301f5051842dce16e60d6a85b6c2db41ad50b6985b4835aa170f0d7706b542d8e16c60d6a85afc2d7c1ab50b5785ab8356a16d30b6906ad42d9616ca0d5a85adc2d6c1ab50b5585aa8356a17070f1506ad4070e03860bbc8295c14ac1779052d829682ef214af0a5705de409ae04d60bbc8102c081417790b8185e082ef215bf0adf065742b6e15b60cae856ac2b54195d0b7f865a832ba0b9305c906c0409be04de0d8085bec3c6c1b010b7385b9835e216db0b6d06bc42dc616e20d7885b5c2dac1af1081d878c835e20407081d01014207e103e02028100c207404010b7b840f8080203f301f90779407de03ee0ef2840bc205c1de50815840a83bca0b9305c906c3409be04de0d8685bcc17241b090b7581378361216e70d7f06b942dc61afe0d7085b7c35ec1ae10b6d86be835ba16d70d7d06b642da61e2e0d6885b2c35d41ad10b63878b8359a16c30d7506b342d7e1aca0d5085aec357c1aa10b5b86b28353a16b30d5f06a742d5e1ac20d4c85aac35841a950b5386ae8352a16a30d5706a342d3e1e260d4685a6c355c1a890b4b86ac8350a168f0d5306a142d161ab20d4085a1c354c1a81) (ReplayFast.packedGroup 3 0x33f819f82c02066b0335058040c76063a0b0084f3c279c160109e384f182c0213bf09df05804276e13b60b008181c0c0c160109eb84f582c02077703bb057440cfe067e0ae8819ac0cd415d1031d818e82ba206870343057440cee06760ae8818fc0c7c15d10309818482ba213ab09d5056842736139a0ad084e3c271c15a109c384e182b42137b09bd05684275613aa0abe84e8c2744157d09c984e482afa136709b30552426a613520aa484d1c268c1549099b84cd82a92131f098f05524261e130e0aa484dcc26e4154909ab84d582a92134b09a5055242676133a0aa484cac26541549098b84c582a92136b09b50552426ce13660a8884d4c26a4151109a384d182a221337099b05444263e131e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2a100004063e031e00008124c09240001012580928000201fb00fd00004015600aa00008279c13cc00010077803b80002040f02070000402460122000081ddc0eec1601) (ReplayFast.packedGroup 0 0xad80568000a00f30079000140826041200028049c024c00050001811c800020543))))
def a5 : List (Nat × Nat) := [(0,0xa4821008802400a0030010005), (42,0x88821008802400a0030010005), (59,0x8c821008802400a0030010005), (60,0x8c821808c02600b0038010007), (72,0x8e821008802400a0030010005), (73,0x8e821808c02600b0038010007), (86,0x8f821808c02600b0038010007), (126,0x94821008802400a0030010005), (146,0x96821008802400a0030010005), (199,0x9a821008802400a0030010005), (225,0x16a81240900450218108012008002800c004), (241,0x30004a023811808800a0038018008), (250,0x12fc2000fa07a02000f4074), (251,0x38803a), (252,0x3880ba), (256,0x71409c040), (257,0x71419c040), (258,0x5540450218014006), (259,0xa0821008802400a0030010005), (260,0xa0821808c02600b0038010007), (265,0x2d4047023001c00c), (292,0xa6821008802400a0030010005), (309,0x5540450210014004), (311,0x76907e03e00f8078), (336,0xaa821008802400a0030010005), (362,0x2d4047022001c008), (385,0x2170fc41a0050), (388,0x2180fcc19404a), (398,0x8603f106803280a004a), (399,0x2190fd419404a), (410,0x8643f306803280a004a), (413,0x21a0fdc19404a), (415,0x8683f506803280a004a), (417,0x21b0fe419404a), (477,0x86c3f706803280a004a), (569,0x24b11641d0068), (624,0x92c45707403780d005e), (631,0x24c116c1d0068), (633,0xbf821008802400a0030010005), (639,0x93045907403780d005e), (644,0x24d11741d0068), (652,0x93445b07403780d005e), (657,0x24d11741bc05e), (658,0x12fc2000fa07b02000f4076), (661,0x580049022810c084009002800c004), (662,0x580048022810c084008002800c004), (664,0x31a17dc16c036), (696,0x31917d415c02e), (721,0x31b17e416c036), (724,0xc6c5f705b02b806c02e), (731,0x31c17ec16c036), (735,0xc705f905b02b806c02e), (737,0x31c17ec15c02e), (740,0x76907f03e00fc078), (748,0x17e0b4c12c016), (766,0xbe8128014), (772,0x2fc04b025002c014), (781,0x17f0b5412c016), (790,0x17e0b4c128014), (794,0x5fc2d304b025002c014), (797,0x17f0b54128014), (802,0x6002d504b025002c014), (807,0x1920bec140020), (820,0xc8813401a), (821,0x324050026804001a), (824,0x1930bf4140020), (825,0x1920bec13401a), (826,0x64c2fb050026804001a), (828,0x1940bfc140020), (829,0x1930bf413401a), (830,0x6502fd050026804001a), (832,0x1950c04140020), (833,0x6542ff050026804001a), (834,0x658301050026804001a), (837,0x1a60c8c14c026), (839,0xd28148024), (843,0x34c053029004c024), (869,0x1a70c9414c026), (872,0x1a60c8c148024), (876,0x69c323053029004c024), (880,0x1a80c9c14c026), (881,0x1a70c94148024), (883,0x6a0325053029004c024), (889,0x1a90ca414c026), (893,0x1a80c9c148024), (897,0x6a4327053029004c024), (898,0x1aa0cac14c026), (904,0x1a90ca4148024), (905,0x1ab0cb4148024), (926,0x1ba0d2c160030), (931,0xdc815402a), (935,0x1bb0d34160030), (950,0x1ba0d2c15402a), (1006,0x1bc0d3c160030), (1008,0x1bb0d3415402a), (1018,0x6f034d05802a806002a), (1034,0x388036), (1035,0x3880b6), (1036,0x1bd0d44160030), (1037,0x1bc0d3c15402a), (1038,0x1d5c1e4072), (1039,0x71419c0c0), (1042,0x6f434f05802a806002a), (1044,0x1be0d4c160030), (1045,0x1bd0d4415402a), (1059,0x6f835105802a806002a), (1077,0x1bf0d54160030), (1087,0x1be0d4c15402a), (1112,0x1cf0dd4170038), (1125,0x73c37305c02c8070032), (1142,0x1d00ddc170038), (1144,0x1cf0dd4164032), (1150,0x74037505c02c8070032), (1170,0x1d10de4170038), (1177,0x1d00ddc164032), (1181,0x74437705c02c8070032), (1183,0x1d20dec170038), (1192,0x1d10de4164032), (1193,0x74837905c02c8070032), (1198,0x1d20dec164032), (1199,0x1d30df4164032), (1200,0x75037d05c02c8070032), (1201,0x1d40dfc164032), (1202,0x75437f05c02c8070032), (1219,0x79039d05f02f007c03c), (1221,0x1e50e8417c03e), (1222,0x1e40e7c17803c), (1223,0x79439f05f02f007c03c), (1225,0x2d315f4130018), (1226,0x1e60e8c17c03e), (1227,0xb4811c00e), (1228,0x1e50e8417803c), (1229,0x7983a105f02f007c03c), (1230,0x1e70e9417c03e), (1231,0xbe812c016), (1232,0x1e60e8c17803c), (1233,0x79c3a305f02f007c03c), (1234,0x1e80e9c17c03e), (1235,0x1e70e9417803c), (1236,0x7a03a505f02f007c03c), (1237,0x1e90ea417c03e), (1238,0x2e8169c13c01e), (1239,0x1e80e9c17803c), (1240,0x2e916a413c01e), (1241,0x7a43a705f02f007c03c), (1242,0xeac17c03e), (1243,0x1e90ea417803c), (1244,0x3a905f02f007c03c), (1246,0x1f90f2418c046), (1247,0xc88140020), (1249,0x1fa0f2c18c046), (1251,0x1fb0f3418c046), (1252,0x1fa0f2c188044), (1254,0x1fc0f3c18c046), (1256,0x1fc0f3c188044), (1257,0x2fc173c150028), (1258,0x7f43cf063031008c044), (1259,0x2fd1744150028), (1261,0x2180fcc1a0050), (1263,0x2190fd41a0050), (1265,0x21a0fdc1a0050), (1267,0x21b0fe41a0050), (1268,0xd2814c026), (1269,0xfec1a0050), (1272,0x22c10bc1b805c), (1274,0x22d10c41b805c), (1275,0x8b442f06e03600b8058), (1277,0x22e10cc1b805c), (1278,0x22d10c41b0058), (1280,0x22e10cc1b0058), (1281,0x22f10d41b805c), (1282,0x22f10d41b0058), (1283,0xeac17803c), (1287,0x24b11641bc05e), (1289,0x24c116c1bc05e), (1290,0x117c1d0068), (1291,0x45d07403780d005e), (1292,0x97c49307703b00dc06c), (1295,0x260125c1dc06e), (1297,0x26112641dc06e), (1298,0x260125c1d806c), (1299,0x98449707703b00dc06c), (1300,0x126c1dc06e), (1302,0x49907703b00dc06c), (1303,0x26112641d806c), (1304,0x4c108003e810007a), (1305,0x27513041ec076), (1306,0x2bf1554120010), (1308,0x9d44bf07b03d00ec074), (1309,0x130c1ec076), (1311,0x4c107b03d00ec074), (1312,0x27513041e8074), (1316,0x2be154c124012), (1318,0x2bf1554124012), (1319,0xafc5530490240024010), (1320,0xb005550490240024010), (1322,0x15e8124012), (1323,0x15f8114086042002800c004), (1326,0x2d315f413801c), (1328,0x2d415fc13801c), (1329,0x2d415fc130018), (1330,0xb5057d04e0260038018), (1332,0x2d5160413801c), (1333,0x2d51604130018), (1335,0xb5457f04e0260038018), (1336,0x3571a6419c04e), (1337,0x2e6168c144022), (1339,0x2e71694144022), (1341,0x2e8169c144022), (1342,0xba05a5051027804401e), (1344,0x2e916a4144022), (1345,0xba45a7051027804401e), (1346,0xba85a9051027804401e), (1349,0x2ea16ac144022), (1350,0x32e18cc17403a), (1351,0x32f18d417403a), (1354,0x2fc173c15802c), (1356,0x2fd174415802c), (1357,0x2fe174c150028), (1358,0xbf45cf05602a0058028), (1360,0x2fe174c15802c), (1361,0xbf85d105602a0058028), (1363,0x31a17dc15c02e), (1365,0x31b17e415c02e), (1368,0x117c1bc05e), (1372,0x32e18cc180040), (1374,0x32f18d4180040), (1376,0x33018dc17403a), (1377,0xcbc63306002e808003a), (1379,0x33018dc180040), (1380,0xcc063506002e808003a), (1381,0x126c1d806c), (1386,0x343196c190048), (1389,0x3441974190048), (1391,0x345197c190048), (1395,0x3581a1c19c04e), (1397,0x3571a1419804c), (1398,0xd60685067033009c04c), (1400,0x3591a2419c04e), (1401,0x3581a1c19804c), (1402,0xd64687067033009c04c), (1404,0x3591a2419804c), (1406,0x3601a5c1a8054), (1409,0x3611a641a8054), (1410,0xd8469706a03380a804e), (1412,0x36d1ac41ac056), (1413,0x36c1abc1a8054), (1414,0xdb46af06b03500ac054), (1416,0x36e1acc1ac056), (1417,0x36d1ac41a8054), (1418,0xdb86b106b03500ac054), (1419,0x36e1acc1a8054), (1420,0x3751b041b405a), (1421,0xdd46bf06d03580b4056), (1423,0x3761b0c1b405a), (1425,0x3751b041ac056), (1426,0xdd86c106d03580b4056), (1428,0x3821b6c1c0060), (1429,0x3811b641b405a), (1430,0xe086d907003680c005a), (1432,0x3821b6c1b405a), (1433,0xe0c6db07003680c005a), (1436,0x38a1bac1c8064), (1438,0x38b1bb41c8064), (1439,0x38a1bac1c0060), (1440,0xe2c6eb07203800c8060), (1441,0xe58705), (1442,0x3971c141cc066), (1443,0x3961c0c1c8064), (1445,0xe5c70307303900cc064), (1446,0xe5c707), (1447,0x70507303900cc064), (1448,0x3971c141c8064), (1449,0xe78715), (1450,0x39f1c541d406a), (1451,0xe7c71307503980d4066), (1452,0xe7c717), (1453,0x3a01c5c1d406a), (1454,0x39f1c541cc066), (1455,0xe8071507503980d4066), (1456,0xeac72f), (1457,0x1cbc1e0070), (1458,0x3ab1cb41d406a), (1460,0x72d07803a80e006a), (1461,0x3b41cfc1e4072), (1462,0xed073d07903c00e4070), (1463,0xed0741), (1464,0x3b51d041e4072), (1465,0xed473f07903c00e4070), (1466,0x1dac1f807c), (1468,0x1dac1fc07e), (1469,0x71418004e), (1470,0x1dac1f0078), (1471,0x34219bc190048), (1472,0x154811400a), (1473,0x1cbc1d406a), (1475,0x3ab1d041e0070), (1476,0x3961c5c1cc066), (1477,0x36c1b0c1ac056), (1478,0x3811bb41c0060), (1479,0x130c1e8074)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x931876a824c61fa6093182c08197211ef0dbf047bc079403fd0883876c8220e1daa088384988220e0bb6065e8199c3b6406670ed50199c23dc066705db032f40c6e113a031b83f38220a04cb031b0132c099406650a0b84058282e1daa0a0b87698282e0ede0a0b839581dc20dff07f1037f4078602e201e1840a807861b7e01e180f0807fa02e3082100b8c208c02e30b7b00b8c20bc103d016580b2805c602e2003483f3c0fb40fcf0171020c41f8e1dae07e3876a81f8e1d3a07e3874d81f8e202e07e383ca81c3e0fe6070e829dc3a041de9053983ea83bda0a6f07e30743414d60fce0e8c8287c1f9c1d25050d83f383a420a1707e707474141e1c7210188282c1f8c1d1504fd83f183a2209ef0ed50773412f61d4a0f24822cc20341e7d0445822c811120827041302224103e081e0444822dc116c0889044f822781112089b044d02224112e089604448224c112408890457822b811120977053b0222412e6097a0444822ac11540889045182288111201af00d706fa4017600ba0df481a9c0d4c1be9018580c2837d20697034b06fa412de09760df48238c11c41be90459822c837d2082b041506fa40fe607f20df481e4c0f241be9037381b9837d206e3037106fa40dbe06de0df481b5c0dac1be9036981b4837d206cf036706fa40d9606ca0df481b0c0d841be9035f81af837d206bb035d06fa40d6606b20df481abc0d5c1be9035581aa837d206a3035106fa40d3e069e0df481a6c0d341be9029381498378a0517028b06f140a0e05060de2813dc09ec1bc504b5829c8378a08df04b906f14114e08de0de28209c114c1bc503f782098378a078f03f706f140db6078e0de28198c0cc41bc502e181708378a053b029d06f140a6e05360de2814cc0a641bc50295814a8378a0523029106f140a3e051e0de28146c0a341bc5028981448378a050f028706f140a16050a0de28140c0a041bc5027f813f8378a04fb027d06f140c56062a0de2814bc0a5c1bc5018581b68378a0307018500c140636031a018280c5c062c030501fd80fe8060a0313018900c1409e604f201828236c11b40305018780c38060a05bf02df00c140d8e096e01828149c0a4c0305031381898060a044b022500c14035e06c60182806ac035c01a903f581fa80352078b03c5006a40606030200d4806fc037c01a900dd806e80352065f032f006a4036601b200d48235c11ac01a900db806d8035206b704b5006a40a2e051600d48188c0c4401a9022381118035200bb035b006a4016e00ba005a802fc017c00b5041182088016a045b022d002d4091e048e005a8030c018400b504f5829b8016a05bb02dd002d412ce0966005a8141c0a0c00b5030f81878016a04430221002d40d4e06a6005a8258c14d41df10469825883be2088f0469077c4103e088e0ef881f9c103c1df103e381f983be2078703c3077c40cb6065a0ef88186c0c341df102db816d83be204f7027b077c409de04ee0ef88122c09141df1022b811583be203f701fb077c40616030a0ef880bfc05fc1df10113808983be201df00ef077c4035e01ae0ef88069c034c1df10087804383be200df006f077c4017600ba0ef88022c01141df1002f801783be200330019077c4087e043e0ef881a5c0d2c1df103cb81f180f2a079b03cd01e54127e093e03ca81f0c0f84079503df81ef80f2a09bf04df01e540f6e07b603ca81ecc0f64079503d781eb80f2a07ab03d501e540f9607ca03ca8221c110c079503cf81e780f2a07bb050f01e540f4e07a603ca81e8c0f44079503af81ee80f2a071f03af01c740eb6075a038e8001c000c071d03a181d080e3a075303a901c741276093a038e81d5c0eac071d04dd826e80e3a074b03a501c740e8e0746038e81cfc0e7c071d039d81ce80e3a076303b101c740e6e0736038e8220c1104071d039381c980e3a074f050d01c740e660732038e81cac0e54071d039781d380e3a071b039701c740dd6071a037481c0c0e0406e9038981c480dd20937049b01ba40e2e07160374826dc136c06e9038581c280dd20707038301ba40dfe06fe037481bec0df406e9037b81bd80dd2087f043f01ba40dde06ee037481c3c142c06e9037981bc80dd205cb038701ba40b8e05ca02e28179c0bcc05c502fb817d80b8a071b038d017140ebe075e02e2824cc126405c503e381f180b8a05ff02ff017140bf605fa02e2826cc136405c502f7817b80b8a05eb02f5017140bc605e202e281a4c0d2405c502ef817780b8a087b043d017140b9e05ce02e2817cc141c05c502ed817680b8a05d302e9017140bae05f202e28163c0bac05c502b3816380aca075b03ad01594125e092e02b28164c0b24056504d7826b80aca058702c3015940b06058202b2815fc0afc056502bd815e80aca068f0347015940aee057602b2821dc10ec056502b5815a80aca058b0505015940ae6057202b2815bc0adc0565029f816280aca0037001b014f40a860542029e8156c0ab4053d0495824a80a7a056302b1014f4135609aa029e8155c0aac053d034581a280a7a055302a9014f410e60872029e8152c0a94053d02af815780a7a054f02a7014f4064603220dbc80c7c063c1b79048d8246836f2074303a106de40e0607020dbc8179c0bcc1b7902ad8156836f20483024106de4134609a20dbc80efc077c1b7901c180e0836f2033f019f06de40676033a0dbc81a0c0d041b79019b80cd836f2086b043506de4064e03260dbc8151c13f41b79019980cc836f2032b019506de4085e042e0dbc80cbc065c1b79001b81518006a05cb02e5000d411fe08fe001a81e6c0f340035026381318006a03230191000d4092e0496001a80e7c073c0035014980a48006a024f0127000d40ce60672001a8213c109c00350059802c8006a072304f7000d402be015e001a8105c082c00350095804a8006a000703910001408ee047600028130c0984000504cb82658000a036f01b700014051e028e0002819bc0cdc000500ff807f8000a084b042500014015e00ae0002811cc13d40005) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x25b83a481e3a02130dcb0084c3724113d00fb8700803ee07720474801fc1034007f0f35001fc04fc007f0f71001fc0424007f025b001fc00fc01f7034b007dc119409d50017807c8005e002e00fa8281c12940a0701070281c01fc1f750211828180846042205bd80d2816f6035a0f9a82c9c282c0b270ed902c9c3b4c0b2707d102c9c1c7c0b27064302c9c392c0b270e6502c9c164c0be505b9876c816e61daa05b982c0816e60bb6066282bac20440fc501ff876b807fe1daa01ff8408807fe0e1601ff83a181e3a03d707c900f5c16f403d7057502dc407a603d201eb80f58231203cf0dbf00f3c079c03fd08f38408823ce0f4207e280b4c23cc02d30dc700b4c05a414370da1007d424c61db2) (ReplayFast.packedGroup 2 0xc5e1d3a0317874d80c5e06320317818b81e5616560b8a83a4c2d840e930eb903a4c3adc0e930eb303a4c2d1c0e930b4b03a4c37cc16c9070b83d1815d20b7b089502dec366c00290237823d808de046e047c8232c205c08cb082d00fb4096e1dae025b876a8096e0f2a))))
def a6 : List (Nat × Nat) := [(1,0x7302180ec06e034019c08c02600b0038010007), (11,0x9402a009203801800a404c024), (12,0x212022009002800c004), (13,0x1a808a03a01700b0055025011005401a00a003801800b), (23,0x21a022009002800c004), (31,0x5f825c0fe06782b810007f039019009e03e01b80c005e02d0130088024004), (34,0x21e022009002800c004), (43,0x88821808c02600b0038010007), (44,0x88822809402a00d003801800b), (45,0x1280540110070030015009002800c004), (46,0x14807203501980c802c0140094044004), (47,0x8482500a801c00c0054024004), (48,0x8682500a801c00c0054024004), (55,0x22e022009002800c004), (67,0x236022009002800c004), (74,0x8e822809402a00d003801800b), (87,0x8f822809402a00d003801800b), (105,0x242022009002800c004), (106,0x14806401600a004a022009002800c004), (107,0x16407203501980c803a01b00cc044012), (108,0x8682900c802c0140094044004), (109,0x8b82900c802c0140094044004), (110,0x8d82900c802c0140094044004), (111,0x9082900c802c0140094044004), (119,0x24e022009002800c004), (125,0x17807c02000fa0790388160092038), (127,0x94821808c02600b0038010007), (132,0xf80798260082039), (137,0x256022009002800c004), (147,0x96822809402a00d003801800b), (163,0x97821808c02600b0038010007), (164,0x97822809402a00d003801800b), (178,0x7982ec1560980388104062018), (180,0x12807983c015007002080b404c008), (184,0xe2830017603b), (191,0x262022009002800c004), (192,0x9882900c802c0140094044004), (193,0x16407201d00d8066022009002800c004), (194,0x7203501980c805a02b0150044012), (195,0x8b82c80e403a01b00cc044012), (196,0x8d82c80e403a01b00cc044012), (197,0x9382c80e403a01b00cc044012), (198,0x9882c80e403a01b00cc044012), (199,0x2100e804401e00e006402400a0030010005), (200,0x8a03a012807803801900a804801a00a003801800b), (201,0x4440e803c01c00c8048014), (202,0x4640e803c01c00c8048014), (203,0x4740e803c01c00c8048014), (204,0x47c0e803c01c00c8048014), (205,0x4a40e803c01c00c8048014), (206,0x4b40e803c01c00c8048014), (207,0x4bc0e803c01c00c8048014), (219,0x9b821808c02600b0038010007), (224,0x4dc0e803c01c00c8048014), (231,0x9d822809402a00d003801800b), (239,0x4ec0e803c01c00c8048014), (240,0xa0030017608002080f0076020), (243,0xa0030010007f02080f006e020), (244,0x1e60ae04f01fc08203f), (245,0x33c17c09f04d026412c091), (253,0x27e022009002800c004), (254,0x9f82c80e403a01b00cc044012), (255,0x1fe0f3078833c17c09f), (261,0xa0822809402a00d003801800b), (264,0x50416e08003f81e809e03e01b808003e01a), (267,0x5040e803c01c00c8048014), (271,0x28a022009002800c004), (272,0xa282500a801c00c0054024004), (273,0xa282900c802c0140094044004), (274,0xa282c80e403a01b00cc044012), (277,0x28e022009002800c004), (278,0xa382500a801c00c0054024004), (283,0xbc03e010007903b01d0092038), (284,0xbf821808c02600b0038010007), (285,0xa4821808c02600b0038010007), (288,0x5240e803c01c00c8048014), (290,0x296022009002800c004), (291,0xa582500a801c00c0054024004), (293,0xa6822809402a00d003801800b), (301,0x1fe0f3078837817c07e), (304,0xa7821808c02600b0038010007), (305,0xa7822809402a00d003801800b), (306,0x16007002000fe06102c013c092020), (315,0x2a2022009002800c004), (316,0xa882c80e403a01b00cc044012), (317,0x7202d01580a8022009002800c004), (318,0x21207202d01580a8012), (319,0x21a07202d01580a8012), (320,0x21e07202d01580a8012), (321,0x12807202d01580a801c00c0054024004), (322,0x22e07202d01580a8012), (323,0x23607202d01580a8012), (324,0x24207202d01580a8012), (325,0x5201c80c805a02b01500580280128088024004), (326,0x24e07202d01580a8012), (327,0x25607202d01580a8012), (328,0x26207202d01580a8012), (329,0x16407202d01580a803a01b00cc044012), (330,0x27e07202d01580a8012), (331,0x28a07202d01580a8012), (332,0x28e07202d01580a8012), (333,0x29607202d01580a8012), (334,0x2a207202d01580a8012), (335,0xa083580ec05e02c015c08c016), (336,0x6a02100e805c02c015408802400a0030010005), (337,0x5fc0e803c01c00c8048014), (338,0x8c83500e805c02c0154088014), (339,0x8e83500e805c02c0154088014), (340,0x9483500e805c02c0154088014), (341,0x9783500e805c02c0154088014), (342,0x3500e805c02c015408803c01c00c8048014), (343,0xa083500e805c02c0154088014), (344,0xa683500e805c02c0154088014), (345,0xa483580ec05e02c015c08c016), (346,0x8883580ec05e02c015c08c016), (347,0x8c83580ec05e02c015c08c016), (348,0x8f83580ec05e02c015c08c016), (349,0x9483580ec05e02c015c08c016), (350,0x9683580ec05e02c015c08c016), (351,0x9783580ec05e02c015c08c016), (352,0x9b83580ec05e02c015c08c016), (353,0x9d83580ec05e02c015c08c016), (354,0xbf83580ec05e02c015c08c016), (355,0x8e83680f405e02e016c09401a), (356,0xa783580ec05e02c015c08c016), (365,0x2b2022009002800c004), (366,0xac82500a801c00c0054024004), (367,0xac82c80e403a01b00cc044012), (368,0x2b207202d01580a8012), (369,0x6d02280f405e02e016c09402a00d003801800b), (370,0xa083900e806c0340194088024), (371,0x8883680f405e02e016c09401a), (372,0x8c83680f405e02e016c09401a), (373,0xa083680f405e02e016c09401a), (374,0x8f83680f405e02e016c09401a), (375,0x9483680f405e02e016c09401a), (376,0x9783680f405e02e016c09401a), (377,0xda03d01d00bc05c02d81280780380190090034014), (378,0x9b83680f405e02e016c09401a), (379,0x9d83680f405e02e016c09401a), (380,0xbf83680f405e02e016c09401a), (381,0xa483680f405e02e016c09401a), (382,0xa683680f405e02e016c09401a), (383,0xa783680f405e02e016c09401a), (390,0x2ba022009002800c004), (391,0xae82500a801c00c0054024004), (392,0xae82900c802c0140094044004), (393,0xae82c80e403a01b00cc044012), (394,0x2ba07202d01580a8012), (395,0xe046c307981840be01f), (397,0x5c01e60f0056026010007d0340140082018), (406,0x2be022009002800c004), (407,0xaf82900c802c0140094044004), (408,0x2be07202d01580a8012), (409,0x7982f81700af05602a406c02c), (411,0xb0821808c02600b0038010007), (412,0xb0822809402a00d003801800b), (416,0x5840e803c01c00c8048014), (418,0xb083500e805c02c0154088014), (419,0xb083580ec05e02c015c08c016), (420,0xb083680f405e02e016c09401a), (421,0x7203501980c8022009002800c004), (422,0x21207203501980c8022), (423,0x21a07203501980c8022), (424,0x21e07203501980c8022), (425,0x4a01c80d4066032015004401c00c0054024004), (426,0x22e07203501980c8022), (427,0x23607203501980c8022), (428,0x24207203501980c8022), (429,0xbd82900c802c0140094044004), (430,0x24e07203501980c8022), (431,0x25607203501980c8022), (432,0x26207203501980c8022), (433,0xbd82c80e403a01b00cc044012), (434,0x28a07203501980c8022), (435,0x28e07203501980c8022), (436,0x29607203501980c8022), (437,0x2a207203501980c8022), (438,0x2d207202d01580a8012), (439,0x2b207203501980c8022), (440,0x2ba07203501980c8022), (441,0x2be07203501980c8022), (442,0x1c80da03d01d00d806803281780b805b025011004801a), (443,0x8883900e806c0340194088024), (444,0x8f83900e806c0340194088024), (445,0x9483900e806c0340194088024), (446,0x9683900e806c0340194088024), (447,0x9783900e806c0340194088024), (448,0x3900e806c034019408803c01c00c8048014), (449,0x9b83900e806c0340194088024), (450,0x9d83900e806c0340194088024), (451,0xbf83900e806c0340194088024), (452,0xa483900e806c0340194088024), (453,0xa683900e806c0340194088024), (454,0x8e83980ec06e034019c08c026), (455,0x1cc0da03d01d80dc06803381780b805b025011804c01a), (456,0xbf822809402a00d003801800b), (457,0x8883980ec06e034019c08c026), (458,0x8c83980ec06e034019c08c026), (459,0xa083980ec06e034019c08c026), (460,0x8f83980ec06e034019c08c026), (461,0x9483980ec06e034019c08c026), (462,0x9683980ec06e034019c08c026), (463,0x9783980ec06e034019c08c026), (464,0xe603b01d00dc06803381180780380190098048014), (465,0x9b83980ec06e034019c08c026), (466,0x9d83980ec06e034019c08c026), (467,0xbf83980ec06e034019c08c026), (468,0xa483980ec06e034019c08c026), (469,0xa783980ec06e034019c08c026), (470,0x7303580ec06e034019c0bc05802b811804c016), (471,0xa083a80f406e03601ac09402a), (472,0xb083980ec06e034019c08c026), (481,0x2d2022009002800c004), (482,0xb482900c802c0140094044004), (483,0x2da07202d01580a8012), (484,0x2d207203501980c8022), (485,0x7503680f406e03601ac0bc05c02d812805401a), (486,0x7502280f406e03601ac09402a00d003801800b), (487,0x8883a80f406e03601ac09402a), (488,0x8c83a80f406e03601ac09402a), (489,0x8f83a80f406e03601ac09402a), (490,0x9683a80f406e03601ac09402a), (491,0x9783a80f406e03601ac09402a), (492,0x9b83a80f406e03601ac09402a), (493,0x9d83a80f406e03601ac09402a), (494,0xbf83a80f406e03601ac09402a), (495,0xa683a80f406e03601ac09402a), (496,0xa783a80f406e03601ac09402a), (497,0x2da022009002800c004), (498,0xb083a80f406e03601ac09402a), (505,0x2de022009002800c004), (506,0xb682900c802c0140094044004), (507,0x2de07202d01580a8012), (508,0x2da07203501980c8022), (519,0x7a01f00f007503901900a8022009002800c004), (520,0xb782500a801c00c0054024004), (521,0x1e807c03c01d40e406402d01580a8012), (522,0x2de07203501980c8022), (530,0xb8821808c02600b0038010007), (531,0xb8822809402a00d003801800b), (538,0x5c40e803c01c00c8048014), (540,0xb883500e805c02c0154088014), (541,0xb883580ec05e02c015c08c016), (542,0xb883680f405e02e016c09401a), (543,0xb883900e806c0340194088024), (544,0xb883980ec06e034019c08c026), (545,0xb883a80f406e03601ac09402a), (546,0x1e807c03c01d40e406a03301900a8022), (547,0x2ee022009002800c004), (548,0x8483d00f807803a81c80c8054), (549,0x8783d00f807803a81c80c8054), (550,0x9383d00f807803a81c80c8054), (551,0x9583d00f807803a81c80c8054), (552,0xa283d00f807803a81c80c8054), (553,0x2ee07202d01580a8012), (554,0xae83d00f807803a81c80c8054), (555,0xaf83d00f807803a81c80c8054), (556,0x7e03ec1de0df), (557,0xb483d00f807803a81c80c8054), (562,0x1c406782ec09e037), (564,0x2f6022009002800c004), (565,0xbb82900c802c0140094044004), (566,0xbb82c80e403a01b00cc044012), (567,0x2f607202d01580a8012), (568,0x2ee07203501980c8022), (575,0xbc822809402a00d003801800b), (582,0x5e40e803c01c00c8048014), (586,0xbc83500e805c02c0154088014), (587,0xbc83580ec05e02c015c08c016), (588,0xbc83680f405e02e016c09401a), (589,0xbc83900e806c0340194088024), (590,0xbc83980ec06e034019c08c026), (591,0xbc83a80f406e03601ac09402a), (600,0x302022009002800c004), (601,0xbd82500a801c00c0054024004), (602,0x30207202d01580a8012), (603,0x2f607203501980c8022), (604,0xbd83d00f807803a81c80c8054), (605,0xc083d00f807803a81c80c8054), (606,0xdd051826c130095), (613,0xbe821808c02600b0038010007), (616,0x5f40e803c01c00c8048014), (618,0xbe83500e805c02c0154088014), (619,0xbe83580ec05e02c015c08c016), (620,0xbe83680f405e02e016c09401a), (621,0xbe83900e806c0340194088024), (622,0xbe83980ec06e034019c08c026), (623,0xbe83a80f406e03601ac09402a), (634,0xc082500a801c00c0054024004), (635,0xfe07c03dc1cc0d6), (638,0xd6067032018e086), (641,0x27407f03e80f807803b01780b403e01d), (642,0xe606b03381900c7), (643,0xda05d027813608a), (645,0xea06d033019608a), (646,0xda067033019608a), (647,0xea06d03381980cb), (666,0xea06d033819608a), (667,0xe6067032018e086), (668,0xcd06082b4146091), (669,0xfd06682b414608c), (698,0x2000ff079838017c09e), (713,0x7c83cc1e20bc05c02b4152099), (732,0x7982f81700b705782a413e099), (734,0x2300f307002600c004901c008003a016), (895,0x1f80e006e83681a809c), (901,0x3fc1f20f3070030417c09e), (903,0x1c00df06d035819c09e), (932,0x3ab1c0c1e6064), (1009,0x4001fe0f307002f813c07e), (1011,0x17007802000fa071034014008202d), (1089,0x7983c017c0b805782a40e0036), (1145,0x3fc1f20f3078838017c09e), (1147,0xa0030010004101e00dc04001f), (1176,0xf306782f81700b704f826409e045), (1285,0xf907983c41b00b8)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b8080801ee121e007b8079801ee01e2007b87b9801ee1ede007b83e7801ee1b42007b87d6801ee0c52007b830b823e2001f093d0007c252c001f03b90007c22b4001f01f90007c2084001f08230007c3bac001f09410007c1a7c001f09390007c2324001f08670007c2364001f02030007c0804001f000f003dc02e400f70843003dc1b7400f700f5003dc3d9c00f707d9003dc18dc00f70641003dc243c00f708f9003dc07c400f70f6b003dc010400f70407003dc041c00f7043300a04003e03f2000f81008003e0406000f849c8003e1046000f84108003e127a000f810e8003e1dd6000f84a08003e0d3e000f810c8003e0d36000f810d8003e0d3a000f84a38003e103a000f85b08003e16a2000f85948003e1626000f85778003e15ba000f855e8003e001e007b8133801ee1296007b81dc801ee115a007b86ea801ee1192007b803f801ee10ca007b846b801ee10ce007b846c801ee00f6042b8019810ae0206042b812a810ae121e042b811e810ae1ee6042b87b7810ae1242042b80f6810ae1b4e042b812b810ae0fa6042b80e6810ae03ae042b821b810ae0146042b812c83d5a04af062b012bc17ac0c51025583eb8095603e2025587b580956080e02558216809560866025580a080956027e0255805480956014602558087809561bda025586cc809560642027a811ec1ef4047b0867011ec2364047b090f011ec3dcc047b0f6f011ec176c047b0fad011ec18a4047b0617011ec1f4c047b08f9011ec009c047b004b011ec025c047b0129011ec3d04047b0db700904040e1042010384118040e0d3e0103834e8040e10ce0103846c8040e0406010383ec8040e02ce010384878040e1ee6010387b78040e1f5a010383158040e0bba010382ef83efa00f707c3003dc24f400f7094b003dc0ee400f70843003dc040c00f70547003dc1efc00f7059d003dc165400f707ef003dc3aac0de9000f849e8003e04ce000f84a58003e0772000f84568003e1baa000f84648003e00fe000f84328003e10ce000f846b8003e11b2000f85578003e152e000f853d8003e14be000f85268003e148a000f85248003e14b6000f853b8003e1526000f84458003e1b36000f805b8003e1b9e000f816c8003e001e007b8081801ee0f7a007b8005801ee0066007b8038801ee00f6023d811e809561f720255811a8095604d602558114809561c16020e8081c22b4020708670081c2364020708430081c1b74020700f50081c3d9c020707d90081c154c020706370081c15f40207090f0081c1ee402070f6b0081c10ac011d00f582b9803d60ade0efa8007c252c001f093d0007c222c001f02d90007c373c001f02670007c0ee4001f08c90007c23bc001f000f007ac01c401eb00b3007ac040c01eb023d007ac120c01eb0235007ac11d401eb0477007ac095401eb0257007ac36e401eb0809007ac028c01eb00a7007ac03d40b3f01ed02cfc1f040b3f07cf02cfc196c0a610557874f8155e1d76055787098155e0a7a0efa8290c39d40a43059f0290c155c0b69051b82908146e0a36097584ba8286e118609788016c1ee4005908c3876b8230e0f5208c387c48230e0dfa06c282c4c3b640b130ed502c4c1624118705e10331423060f8608c1876c823061daa08c182c1823060cc608c18711816620e1b0e9d0386c3a6c0e1b07f303864100e065204038201823061f3608c180d6813aa023b0e9f008ec3aec023b011d0460c24dc1df5049383cd815d2041b020d0249c124c119908bf83d581b0a11570f8302c041dc611820771846181dc6117e0771845581dc607720771822e811da0b770ed502ddc3b4c0b77080b02ddc1e8c0ee1059b83e18166e1c7a059b82dd8166a08cb0465040a426160fa209858326826161c9605f883a2c376c0e8b0d9b0046418460fa60611875c818461d7606118725818460c220745831c81d160e8a098582ee83f8a0b5b0e1b02bf4159e0f8e056787218159e0ace05ac80bac0ef402eb0175020d420ee0fa2083b83e9820ee1d72083b875d820ee0bea083b82f9820ee0bba083b87258184202f3017500bcc05e410750701874f81c061d760701832683d9a04b70811012d41b0e1cee06c3876b81b0e1da606c3874e81b0e1d2e06c3879e81b0e0f0e06c3836181c060fe2070080abc055c1f3d096783e683f620f4f0ed703d3c3b4c0f4f0e9d03d3c3a5c0f4f07a704b3c3f9c12cf0f3d04b3c1fc412cf06c30380424de1db209378769824de1c9a0937871f83992126b0985049ac259c126b06fd07f3424ae1ba201e08493c24d4124f09270495c1bf41fcd08cd87b4823361b76047480f2c019403cb01e507cd4231e1fa6058c82d8c3b640b630ed302d8c39340b630e430732415860fa6056183e3815861d720561875d81586209e056182d8815860b5e05618705815860a7e0561872f815860ac208c7881281842118b0ed70462c3b54118b04190462c3d5c118b07ff0462c2004118b10270462c1e3c130908a582c6824aa113f08c1044fc2294113f0e0107db422261156088987eb82222113b0eb9044ec3adc113b0eb3044ec2d44113b0b4f044ec37cc17050305846080c16113e03058182822761b36008c82c0c3b640b030ed502c0c16040cb9082d8726820b61c360fde82bfc3a7c0aff0e9702bfc1efc0afd058d876c816361daa058d874d816361d3e058d832f816360cba058d83e0816361c4e058c83e4c3b640f930ed503e4c3a7c0f930ebb03e4c23340f9308c703e4c1a7c0f93065f03e4c19740f930e27077d41c9e1db20727876a81c9e1d360727874f81c9e126e0727805e81c9e0cbe072783e081c9e1c4e058c82e3c3a6c0b8f0e9f02e3c1f0c0b8f05c70393c38f40e4f0f510393c166c0e4f07c10393c38840b15033d83d2815d2045f00650117c0294045f00b30117c0cf4045f0f870117c08bc1e5902318405808c600120231876a808c61da60231875b808c61d66023183f7808c60462072783b781c9e019a072680b2c059411390795870081e5608ba0236818cc38f40199) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1d980e68076603ae01d9821b807661eae01d9812c8076604ba00a28082c24e4020b0da70082c07b4020b07d70082c07e4020b02030082c2364020b08670082c2084020b08230082c3bac020b09410082c1a7c020b00f50082c23bc020b02010082c2514020b02670082c3754020b007f0082c0874020b021b0082c2194020b08d70082c251c020b062b0082c18a4020b06310082c1f3c020b08f90082c3684020b00170082c041403b3042f00ecc076408570f9b0215c40f408570f570215c0734085700670215c37ec085703ff0215c042c0695007b8477801ee04ce007b8432801ee11ae007b84a3801ee1192007b8433801ee11b2007b83de801ee02ee007b8006801ee0066007b8024801ee04aa) (ReplayFast.packedGroup 2 0xecc1f5c03b308ef00ecc099c03b3062b00ecc18a403b3063100ecc1f3c03b305e700ecc23e403b30b4b00ecc368403b303ff00ecc005c03b3042f07ab4041603f20105810080416128a01058133804161272010586ea8041611920105803f804160406010580f6804161b4e01058082807660fa6))))
def a7 : List (Nat × Nat) := [(7,0x7c03c81c00c806002f81740b8054828013c09c04001c40c0040), (22,0x43009802c0080034014004), (61,0x3c81c80e0067830017c0a804f021010007103401800a804f02481000760380100068022004), (122,0x19e0a2049024411e084), (129,0xe283c81c00cd06002f81520710300100062011), (130,0x7803b81c00c005f02e815e0a804f0244100068030012408003801b80c004001d), (142,0x7982f81780b805b82a413208a), (171,0x1800ac036010407603801780b4048020), (178,0x7983c01760ab04c0104062018), (186,0x17007802000e206e0280124082029), (188,0x1e60a804801c4082031), (236,0x1cb8e060ee07203801800be05b82bc1540a8048823810007103401900c004f0248100070030), (242,0x8f013c082037010007c034019), (262,0xa083e016e09804001e40d005801c00dc040019), (279,0x13c09804001840bc058024811407c037010007c034019), (280,0x3e41e60f006402f01700a004c82500b2045), (286,0x7903901c00cf06002f816e0a904201800a004001e00c005c02000e806802200e), (298,0x13c08003901c40d00540278124076030017808804001f00d004801c004), (299,0x3b817c0af05502a411c02e), (301,0xff07983c41bc0be), (386,0x4701f00f304e02600fa07803080f004001a), (396,0xf307483601780b8054828013a099), (414,0x3fc1e60f1070030417c09e), (513,0x17e08f03f816e08003f81c409e03e01b808003e01a), (562,0xe2033c17604f), (585,0x3fc1fa0f9079838017c09e), (653,0xf307003341820bb04081fc0c0041), (656,0x2ec14009d04a024411601c), (683,0x1e60a504c8244114089), (688,0x3cc1b80bc05c02dc1560a90500274134091), (691,0x1b80cd05e0274134085), (703,0xf304e026012a084), (704,0x3cc17c0b805b827c132036), (708,0x3cc17c0b805b82a413e087), (710,0x3cc17c0b805b8278130036), (717,0x1b00b804f8274132096), (726,0xf30628270130095), (728,0x1e60bc05c02a413a085), (733,0x1fe0f907983601820b8), (739,0x7983601820b805b027813a099), (776,0x1e60f106782ec1560a90528238114087), (865,0x4001fa0f307002ec13807c), (896,0xf3078834019a0a9050024411c010), (902,0xfe07983801be09e), (915,0x7f03cc17c0b804f02600fc036), (930,0x8e02700b80410100074034019), (952,0xbc03f81f00f307802d813808002c012407001c), (970,0x17807c02000fe07d03c8124070037), (979,0x7e83e41e60f107002ec13807c), (996,0x1e60c505f02e013c08a026011406c01e), (1046,0x4041e60c506082a410a041), (1053,0xf307402e01600ab0548228110087), (1092,0x2300f305b027013005802080e006c008), (1102,0x1c141e6064), (1103,0x2f00f807982a013807d030812407001c), (1106,0x79838017c0b804f02600c0036), (1109,0x79830417c0b805b827c132041), (1119,0x7e83cc1e20e006082ec13807c), (1120,0x79836017c0b805b8264128087), (1121,0x7e83e41e60e0066830417607c), (1122,0x2e00f307803781b80be05e02000fc07c03881a00a0030), (1123,0xf306782f81700b704f026009e045), (1126,0x17808c03e016e09804001e40d005801c00dc040019), (1171,0x7983c41760b604e81f0098036), (1173,0x5001800bb0400104076020), (1178,0x7f03cc1e20bb04e81f80f804c), (1179,0x1e60bc05c02a4132085), (1203,0xf306282b01500a5), (1218,0x3c41d00b805682a414c091)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdd50078c01fc01e3042b0078c210c01e302690078c003401e300330078c012401e300970078c040401e300f1021bc36dc086f0da1021bc023c086f00cb021bc23e4086f07b9021bc0074086f07f1021bc1cdc086f026b021bc1aac0d79042b836d810ae128e042b840e810ae10ce042b846c810ae0f7a042b807a810ae00f6042b8487810ae03e2042b8020810ae07fe042b8323810ae0aca057881ffc243c07ff08ef01ffc375407ff0b4701ffc2d8407ff08f901ffc368407ff010701ffc096407ff0b4b01ffc3ad407ff0b6501ffc102407ff014101ffc054407ff0153000340966081602598072809660282025980a88005a00f700f5003dc1ef400f706db003dc3dcc00f7063d003dc3eb400f70579003dc15dc00f70559003dc388c1df5000f84a58003e1272000f84648003e115a000f803f8003e03f2000f84108003e1046000f849e8003e1dd6000f84a08003e0d3e000f834e8003e043a000f810c8003e10ca000f846b8003e128e000f84338003e11b2000f81018003e0402000f84a28003e0772000f8007801ee0f96007b82e9801ee0baa007b83de801ee0aa2007b836e801ee01ea007b803d80966020a025984878096600820259812a8096602b6025983ec8096611f2025982b2815ea020b00f50082c1b74020b07bd0082c3dcc020b06370082c3ed4020b057b0082c1774020b0559077d401ee03f2007b8101801ee11b2007b8433801ee1042007b8411801ee1dd6007b84a0801ee0d3e007b807a801ee0dba007b83de801ee128a007b81dc801ee11de007b86e6801ee00f6010583ec8041602da010582bd804160aca08f8803dc251400f70939003dc232400f7007f003dc07e400f70823003dc208400f7021d003dc086400f70865003dc235c00f70947003dc080400f7007b0082c243c020b0041012a401ee128a007b80fc801ee0402007b8411801ee1042007b810d801ee128e007b840e801ee1dd6007b84a0801ee0d3a007b810c801ee0d36007b846b801ee11b2007b8432801ee10ce007b810e801ee0d3e007b8522801ee1492007b852d801ee14ee007b8549801ee155a007b855c801ee15b2007b8572801ee1616007b868c801ee171a007b81fd801ee04ce007b87ab801ee0862007b8217801ee0406007b807a801ee0dba007b83de801ee1272007b86ea801ee16c2007b85a8801ee1652007b8589801ee15de007b856e801ee157a007b8557801ee152e007b853d801ee14be007b8526801ee1ee6007b8082801ee0a62007b80ec801ee0fa6007b8003801ee0aca007b830b815ea000f08ef0003c23e4000f0da10003c03c4000f01210003c001c00f70021003dc083c00f70e0b01354003e127a000f84a58003e128a000f81dc8003e115a000f80fc8003e1042000f84118003e1dd6000f84a08003e0d3e000f84648003e10ce000f846c8003e0406000f8007801ee11de007b86e6801ee00f60259805c8096610860259836e8096601ea0259812c80ffe0fb203ff80b680ffe0af203ff82b2823e204b308ef012cc07e404b30201012cc208c04b30821012cc086c04b30947012cc207404b30eeb012cc250404b3069d012cc086404b3069b012cc235c04b308d9012cc219404b30867012cc087404b3069f012cc291404b30a49012cc296c04b30a77012cc2a4c04b30aad012cc2ae404b30ad9012cc2b9404b30b0b012cc346404b30b8d012cc251404b303fb012cc099c04b30939012cc3d5c04b30433012cc096407ff090f01ffc07c407ff004101ffc04fc07ff014101ffc038c07ff00e501ffc043c07ff011101a540966128a025980fc809660402025984118096610420259810d80966128e0259840e809661dd6025984a0809660d3a0259810c809660d360259846b8096611b2025984328096610ce0259810e809660d3e025985228096614920259852d8096614ee0259854980966155a0259855c8096615b2025985728096616160259868c80966171a025981fd8096604ce025987ab80966086e02598217809660406025984218096601ea0259836e8096611de0259849c809661baa0259803f809660fae025987b98096604b203ff849080ffe03da03ff86d380ffe039a03ff83e980ffe0c5603ff831480ffe0c6203ff83e780ffe11f203ff86d08005a07f70b4701fdc2d8407f703ff01fdc0fec08570b4b0215c3ad416c9025984218096611de025984a28096604ce025985a38096616c2025984338096611b2025980ec8096604b2042b83e9810ae0c62042b847c810ae04ba042b881e810ae1eae042b81f3810ae07fe042b85b2810ae1d6a0b4a803dc23bc00f70945003dc24e400f708c9003dc01fc00f701f9003dc208400f70823003dc3bac00f70941003dc1a7c00f7069d003dc087400f70219003dc219c00f708d9003dc080c00f70201003dc01ec085708430215c1b74085700f50215c10ac0b3f07d902cfc05b40b3f057902cfc159411f1042b84a2810ae1272042b8464810ae00fe042b80fc810ae1046042b8410810ae043a042b810c810ae10ca042b846b810ae128e042b8100810ae0856059f84878167e008202548215c07e4085702030215c2364085708670215c2084085708230215c3bac085709410215c1a7c085702010215c24e4085702190215c08740857069d0215c23240857007f0215c25140857007b0215c210c085700f50215c1b74085708ef0215c099c08570dd50215c086c0857069b0215c235c085708650215c291408570a490215c296c08570a770215c2a4c08570aad0215c2ae408570ad90215c2b9408570b0b0215c346408570b8d0215c2d1c085709470215c207408570b610215c2d4408570b290215c2c4c08570aef0215c2b7408570abd0215c3dcc085701050215c14c4085701d90215c1f4c085702590215c18c4085708f90215c09740857103d0215c3d5c085703e70215c0ffc08570b650215c3ad41695025d86d080976085e025d82188097601e2025d8090809760f6a025d83dc815f204b30579012cc3eb404b30559012cc17941df5) (ReplayFast.packedGroup 3 0x3ff848780ffe03e203ff802080ffe0b3e03ff847c80ffe02aa03fe82cfc1ef40b3f064702cfc15940af50437807a810de0f7a0437836d810de1006043787b9810de0c7a043787d6810de0af6043782ac810de0d760437877d810de0eaa043782f481c9201e3094b0078c23bc01e30dcd0078c24f401e303bf0078c250401e306db0078c200c01e308670078c236401e300f1021bc1f64086f007b021bc210c086f016b021bc057c086f08f9021bc243c086f0737021bc3dcc086f0f6f021bc3eb4086f0755021bc3b140e49007b83ec801ee0db6007b8433801ee11b2007b83de801ee01ea007b803d810de0af204378487810de0aca043780aa823e201e308ef0078c250401e306db0078c22b401e3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x94b0078c22b401e309410078c232401e3093d0078c23bc01e303bf0078c373401e300f101ffc1f2c07ff00b901ffc210c07ff007b0215403c6129600f18477803c61b9a00f1849e803c6077e00f184a0803c60db600f18456803c6128e00f1840e803c6119200f18433803c611b200f1807880ffe0ba603ff82ea80ffe0aa203ff807a80ffe086e) (ReplayFast.packedGroup 0 0x1e3))))
def a8 : List (Nat × Nat) := [(3,0xaa812c09403801800ac05402100d0060024810007803801800a803a004), (7,0x1f00f207803801900c005f02e817009e04e02000c0040), (61,0x3c81e20e4070033c19a0c005f02801220840300100062029), (120,0x1c0caa80f807903c41c80e0067832018a0c005f02a013c09c04201900c004f0260100076004), (130,0x79039019e0cd05f02bc1520a20490244110084), (300,0xae054019c09e04901f00e006002f01500a404800e), (302,0x5c41a00ac054028012208e03400f007003001680a8052010), (509,0x1d58e060e403881bc0c804f), (719,0x3c41a00cd056824411c088)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdc107d3411de1006047783a9811de0e560754811ac2324046b0843011ac00cc046b01f1011ac057c046b0049011ac02c4046b04a3011ac028c046b094f011ac1fcc046b0325011ac1e84046b0743011ac1e44046b075b0586403c6104200f18411803c6043200f18775803c6128200f1834d803c611ae00f1846c803c610ca00f18433803c6043a00f1834f803c6148a00f18524803c614b600f1853b803c6152600f18556803c6157200f1856c803c615ca00f18585803c61a3200f185c6803c6043600f1834e803c6128e00f1840e803c616c200f185a8803c6165200f18589803c615de00f1856e803c6157a00f18557803c6152e00f1853d803c614be00f18526803c6119200f18101803c6040200f1838f803c6085600f1822f803c6046a00f18409803c208bf06db022fc200c08bf07bd022fc03d408bf064d022fc0ffc08bf07cb022fc175408bf0551022fc15ec08bf06bb022fc17ac08bf0755022fc1cfc1d7900f18464803c6121e00f180f8803c6100600f18405803c6115a00f1803f803c6108600f1811a803c6017200f183d0803c61e5e00f184a7803c6065200f18206803c6094600f1827c8407a001f01f90007c208c001f08210007c24f4001f0eeb0007c2504001f069d0007c1a6c001f09390007c219c001f08d90007c080c001f094b0007c003c01e308130078c03c408bf0945022fc147408bf0527022fc253c08bf094d022fc3f2c08bf0fc3022fc1e4408bf0793022fc1dd408bf0777022fc3af408bf07610750403c6104200f18411803c6127a00f1810c803c61dd600f184a0803c60d3600f1846b803c611b200f18432803c610ce00f1810e803c60d3e00f18522803c6149200f1852d803c614ee00f18549803c6155a00f1855c803c615b200f18572803c6161600f1868c803c6171a00f1810d803c60d3a00f184a3803c6103a00f185b0803c616a200f18594803c6162600f18577803c615ba00f1855e803c6155e00f1854b803c614f600f1852f803c6149a00f18464803c6040600f18100803c6100600f1836d803c601e2045f82158117e046a045f83de8117e01ea045f83268117e07fe045f83e58117e0baa045f82a88117e0af6045f835d8117e0bd6045f83a98117e0e7e0ebc811ac243c046b0041011ac07c4046b0941011ac1b6c046b0803011ac22b4046b007f011ac2364046b0843011ac02e4046b0269011ac176c046b07d9011ac0564046b08f9011ac1cdc046b05eb011ac1d4c046b073f075e4003e1272000f84568003e1baa000f84648003e00fe000f80fc8003e1042000f84118003e127a000f810c8003e1dd6000f84a08003e0d36000f846b8003e11b2000f84328003e10ce000f810e8003e0d3e000f85228003e1492000f852d8003e14ee000f85498003e155a000f855c8003e15b2000f85728003e1616000f868c8003e171a000f810d8003e0d3a000f84a38003e103a000f85b08003e16a2000f85948003e1626000f85778003e15ba000f855e8003e155e000f854b8003e14f6000f852f8003e149a000f81018003e0402000f8007808d60db602358078808d6085602358487808d603e20235811a8117e0082045f83e58117e0ba6045f82ea8117e0f7a045f82a88117e01ea045f83268117e0af6045f82cf8117e0f72045f82ac8117e0d76045f83588117e11f2045f81358117e0bd6045f80838117e1d7a045f830a8117e0ffa045f839f8117e0e5a045f84068117e1f76045f80eb8117e039e045f81288028a046b090f011ac07c4046b0941011ac1b6c046b08ad011ac3754046b007f011ac235c046b08d9011ac2194046b0867011ac2914046b0a49011ac296c046b0a77011ac2a4c046b0aad011ac2ae4046b0ad9011ac2b94046b0b0b011ac3464046b0b8d011ac251c046b081d011ac2d84046b0b51011ac2ca4046b0b13011ac2bbc046b0add011ac2af4046b0aaf011ac2a5c046b0a7b011ac297c046b0a4d011ac24f4046b03ff011ac210c046b00b9011ac09a4046b0033011ac176c046b07d9011ac0564046b08f9011ac392c046b0737011ac17ac046b0ebd011ac2d2c046b073f011ac089c046b0235022fc08fc08bf0efb022fc38ac08bf06070311408fe0fa2023f870f808fe1c4a05fa811ac24f4046b094b011ac0ed4046b0941011ac1aa4046b08f9011ac392c046b08ad011ac2194046b0867011ac235c046b08d9011ac2c4c046b0aef011ac2b74046b0abd011ac2abc046b0a97011ac29ec046b0a5f011ac2934046b0a45011ac2924046b0a5b011ac29dc046b0a93011ac2ab4046b0ab9011ac2b64046b0ae5011ac08d4047f0623011fc117c047f0607011fc373c047f0efb011fc11dc111502358725808d6129602358456808d610ce0235849e808d611b2023583dc808d60aba0235877d808d608ee02358445808d61b360235816c808d6001602358047808d6047e0234823bc1f4408ef07c3023bc150408ef05fb023bc38a408ef0e27023bc1b5408ef0597023bc3a9c08ef07ef037a4117e076a045f83118117e0c3a045f835e8117e0c0e045f87408117e0fe2045f837f8117e04d6045f874c8117e003a045f85868117e0116045f822f811de059604778242811da0bb7084302edc243c0bb7094102edc1b6c0bb708ad02edc37540bb7094702edc20740bb70b6102edc23640bb7043702edc392c0bb7064302edc1cdc0bb705eb02edc2d2c0bb7040b02edc176c0c7307b9031cc15740c73004b031cc09ac0c73014b031cc043c028105db83ea8176e0bb6062282f5c200c0bd7071502f5c1d040ea905db83e98176e1d7a05db85a58176e0d5205db83038176e081605db835e8176e04d605db80a08176e0fe205db800e8176e029a008a821bc210c086f0dd5021bc23e4086f0027021bc041c086f004b021bc025c086f0129021bc3d04086f0db70090410ae1042042b8411810ae0d3e042b834e810ae0fae042b87b9810ae0c72042b87b7810ae0c56042b87d6810ae0bba042b82ef83efa07ff06db01ffc1ef407ff00f501ffc19341ecd) (ReplayFast.packedGroup 3 0x40b012cc09640bb7014102edc36a40bb701dd00e64165e0f7a0597823b8165e0d76059787918165e0af6059782a8817520a3b0741028ec1cfc1d7902358477808d60db6023586ea808d611920235803f808d610ce0235846c808d610860235805c808d604d202358006808d600660235811a81476121e051d87b9814761ede051d828e8165e0fb2059783198165e00920597847c8165e012e059780808165e0252059786d08165e004e059787a08165e0242059786d98165e0fa60597800b8165e0f9e0628828ec243c0a3b0843028ec23bc0a3b08d9028ec18ac0a3b0fad028ec1f3c0a3b0477028ec3b2c0a3b0737028ec3af40a3b08f9028ec179c0a3b0da1028ec009c0a3b016b028ec24840a3b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5db85228176e149205db852d8176e14ee05db85498176e155a05db855c8176e15b205db85728176e161605db868c8176e171a05db85a38176e16c205db849c8176e040205db83ec8176e0c8e05db847c8176e1b4205db80838176e04b205db85a58176e1d6a05db85b28176e081205db80a08176e02a605db80ee8176e023e05db86fe8072204b3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5db84778176e03f205db84118176e104205db810d8176e1dd605db84a08176e0d3a05db810c8176e0d3605db846b8176e11b205db84328176e10ce05db810e8176e0d3e) (ReplayFast.packedGroup 0 0x176e121e))))))
def a9 : List (Nat × Nat) := [(7,0x7c03c81c00c806002f81740b804f02700c0040), (120,0x38a0f907903c41c00c005f02a413c09c030012408003b), (282,0x1b68d5e0f907903c41c80e006a033c19a0c005f02a013c09004201800a804f024810007601d), (287,0x1700b0054829011e087), (300,0x5d02b8150067027812407c03c01d80c005e02a014809003400e), (511,0xf106783341520a20500248122084), (533,0x38a0f2078833c19a0be05782a4144092), (539,0x1c00c005602400c005002000ec06002f010007403400e), (559,0x7903c41d00e4070033c19a0c506002a414409e04e0248122084), (571,0x1f20f107703b01a00b0), (654,0x1e40f1077839019e0a2), (715,0x1f20f107703801a00cd062830016009e04e024411c020), (749,0x3ab03c41c00c005d02c415c0a8048818009204001f00f003400e), (757,0x3c41d80e7068033c1600a9)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15185a8805461652015185898054615de0151856e80546157a0151855780546152e0151853d8054614be01518526805461192015184878054603e2015180b08054600820151811e80546097e015183e580546016e015182be805461116015183da805460a7a015181078054601c6015180798054602a2013e825fc24e4097f01f9025fc3bac097f0941025fc22b4097f0dd5025fc0804097f0823025fc2084097f021b025fc1a74097f0219025fc1a6c097f08d7025fc2364097f0865025fc219c097f021d025fc1a7c097f0a45025fc2924097f0a5b025fc29dc097f0a93025fc2ab4097f0ab9025fc2b64097f0ae5025fc2c2c097f0d19025fc2e34097f0945025fc0fec097f08ef025fc2324097f090f025fc07c4097f0161025fc0104097f023d025fc080c097f00f5025fc1b74097f03bd025fc099c097f007f025fc2d1c097f0b61025fc2d44097f0b29025fc2c4c097f0aef025fc2b74097f0abd025fc2abc097f0a97025fc29ec097f0a5f025fc2934097f0947025fc0954097f0177025fc194c097f04bf0299c1f4c0a67010f0299c04440a67026b0299c2d940a6706ab0299c15540a6707310299c1af40a670ead02d3412fe102604bf80fc812fe040204bf8020812fe03e204bf80a0812fe029e04bf8219812fe03ba04bf8051812fe083e04bf80e4812fe065204bf8192812fe064204bf825f814ce096a0532811ec243c047b07b9011ec1594047b08f9011ec041c047b0f27011ec054c0281017783de805de0af2017782bd805de0aa205d4807bc251401ef08ef007bc0ef401ef0947007bc207401ef03fb007bc099c01ef08c9007bc219c01ef08d9007bc210c01ef00b9007bc05dc01ef000d007bc00cc01ef0615007bc012401ef07d7007bc3dcc01ef0f6f007bc040401ef00f3007bc1f3c01ef0fad007bc18a401ef06170328403ce01e600f786d8803da020b01f90082c0804020b08230082c2084020b021b0082c251c020b081d0082c3bac020b09410082c1a74020b02190082c1a6c020b08d70082c2364020b08650082c219c020b021d0082c1a7c020b0a450082c2924020b0a5b0082c29dc020b0a930082c2ab4020b0ab90082c2b64020b0ae50082c2c2c020b0d190082c2e34020b00f10082c2514020b03fb0082c22b4020b0b470082c2d84020b0b510082c2ca4020b0b130082c2bbc020b0add0082c2af4020b0aaf0082c2a5c020b0a7b0082c297c020b0a4d0082c080c020b023d0082c1ef4020b06dd0082c03d4020b05970082c18dc020b01050311c3d9c0c4705470311c1f2c0ba9059780fc8165e04060597846c8165e10ce059784108165e1046059784a08165e0d3e0597807a8165e0dba059783de8165e1272059784568165e1baa059784648165e00fe059781008165e121e059780f88165e0082059782cb8188e0fb2062382a98188e0c820623847c8188e020e062380a08188e029a062380a98188e03ba062380e68188e1b5e062386d68188e023e062380908188e0ffe062381f38188e0f72062385b28188e0afa062383548188e0f960623835e8188e0fe200ca82cbc23240b2f090f02cbc01040b2f01f102cbc23640b2f086702cbc03d40b2f06dd02cbc1ef40b2f08ad02cbc01fc0b2f0f6702cbc1f2c0b2f05d502cbc15440b2f057b02cbc1ee40b2f056502cbc15640b2f08f902cbc09ac0b2f015b02cbc041c0b2f014102cbc053c0b2f014902cbc09440145023d80fc808f60402023d8411808f61042023d810d808f6128e023d840e808f61dd6023d84a0808f60d3a023d810c808f60d36023d846b808f611b2023d8432808f610ce023d810e808f60d3e023d8522808f61492023d852d808f614ee023d8549808f6155a023d855c808f615b2023d8572808f61616023d868c808f6171a023d81fd808f604ce023d849c808f61baa023d8464808f600fe023d85a3808f616c2023d85a8808f61652023d8589808f615de023d856e808f6157a023d8557808f6152e023d853d808f614be023d8526808f60406023d8421808f60172023d8019808f60206023d82cb808f60c2a023d83eb808f61ee6023d87b7808f60c5e023d811e8188e04ae0623847c8188e1242062383e98188e004e062380f68188e1b4e062380258188e03a201cc830ac23240c2b0843030ac00cc0c2b007f030ac2d1c0c2b0b61030ac21940c2b08d7030ac251c0c2b090f030ac07c40c2b0607030ac05040c2b013f030ac043c0c2b0111030ac09ac0c2b0b65030ac382c0c2b0eb5030ac083c0c2b00eb05a54181e00660607805c8181e029e060780a58181e0146060780248181e0096060781928181e0642060780028181e003a027a82cbc08040b2f084302cbc00cc0b2f082102cbc208c0b2f069f02cbc1a740b2f086702cbc23640b2f020302cbc165c0c0f07d70303c3dcc0c0f0f6f0303c18ac0c0f0fad0303c17740c0f05df07df4165e10860597805c8165e00fe059784a38165e103a0597846c8165e121e059780f88165e086e059783ea8165e1c96059782cb8181e0c2a0607875e8181e0e62060783118181e0fa606078303818e6028206398135818e602960639800e8012a0c2b07d1030ac3ad40c2b0717030ac2d940c2b05f3030ac04440c2b07b5030ac05040c2b014b00244165e0f72059782ae8165e0096059781358165e02960597808780502046b07d1011ac1fec046b0233011ac17e4046b0049011ac1f3c046b014b009f403c6127200f18456803c61baa00f18464803c600fe00f1846b803c611b200f18432803c610ce00f180fc803c6104600f18410803c6043a00f18775803c6128200f1834f803c6148a00f18524803c614b600f1853b803c6152600f18556803c6157200f1856c803c615ca00f1810d803c60d3a00f184a3803c6103a00f185b0803c616a200f18594803c60d3600f1810c803c6040600f18100803c60db600f18078808d6046a0597807a8165e0a3a059782cb818560c7a061584878185603e2061580208176a0b2f07bd02cbc11dc0b2f0597030ac1f2c1e45) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x53380bb814ce0fa6053383dc814ce0aca053382ac814ce0d620533847c814ce1df605338135814ce1b42053382f2814ce1c520533801c814ce024205338490814ce0daa05338096814ce03da053383f98028a097f07d9025fc05b4097f0177025fc159411f1015180fc8054604060151846c8054610ce01518410805461046015187758054612820151834f8054601ea0151836e805460f7a015184a28054611de015181de8054604020151810d805460d3a0151810c805460d360151846b8054610ca0151810e80546148a015185248054614b60151853b805461526015185568054615720151856c8054615ca01518585805461a32015185c68054607f60151849c80546115a015186ea8054616c2) (ReplayFast.packedGroup 2 0x59786ea8165e0242059780958165e03b6059787a08165e1b5e01cc82a8c1ee40aa3055902a8c09ac0aa3010b02a8c04840aa3012d02a8c049c0aa302510051414ce0fae0533846c814ce10ce0533807a814ce0dba05338456814ce1baa05338464814ce00fe05338315814ce1f5a))))
def a10 : List (Nat × Nat) := [(120,0x7c83c81e20e006002f817409e04e0180092040), (121,0x4a015006801800a404c008), (123,0xe0655407903c01c80e0067830017c0a804f0240108064030015009e04902000ec03a004), (130,0xf907903801800be05d02e015209e04e0180092040), (168,0xeac0f007003001740ae054027813809103c0180092040), (187,0x1c00d006002c013c09c0488238118020), (282,0xb805802b81520a404801b80d2050024811407c030017808002200e), (286,0x38019a0c0057024411a06e030010007c03c01d80c005200e), (607,0x1c00d0066830013c09c04882380e206002000c4052020), (665,0xaa80ee070033c19a0c506002f81600af04f0270122084030013c08003b01800a4040004), (680,0x2aa033c19a0ac04f024411a08402780f807803b01800b404802000f806801c004), (715,0x5d02b007c03b01800b4054024010007403400c), (771,0x12f04f02400e4054028013c09203e018008803e01d00d0048022004)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7510075c1ffc01d7072f0075c2cb401d70f2f0075c2d9401d700830075c090c01d704a90075c0f4c1f35004783db8011e01660047803c8011e1f36004780758011e0f8a004785a58011e0aaa0047875a8184a007b0939001ec243c007b01f1001ec07e4007b0203001ec3bac007b0941001ec1b6c007b0201001ec208c007b0821001ec0874007b069f001ec2194007b0867001ec235c007b08d9001ec0864007b069b001ec086c007b069d001ec2d44007b0b29001ec2c4c007b0aef001ec2b74007b0abd001ec2abc007b0a97001ec29ec007b0a5f001ec2934007b0039001ec2914007b0a49001ec296c007b0a77001ec2a4c007b0aad001ec2ae4007b0ad9001ec2b94007b0b0b001ec210c007b0269001ec00f4008f004700b6c190c02db08f900b6c374c02db010700b6c050402db014b00b6c054c02db01dd00b6c03dc02db07cb00b6c02fc02db088b00b6c38f402db010d00b6c054402db01c900b6c073402db0dad00b6c048402db011f00b6c007c02db07ff00b6c09ac02db06ab00b6c1af402db06f900b6c1bf402db0b2d00b6c12a41299015183e3805460f8a01518041805460b660151837c82cb2021b0dd30086c07e4021b08210086c208c021b069f0086c1ee4021b055b0086c0484021b026b0086c36b4021b008100e64011e03f2004787758011e1282004784878011e10860047801e8011e0402004781348011e1272004780f88011e04060047836d8011e0f8e004784118011e10420047810e8011e0d3e004784328011e10ce0047846b8011e11b20047810c8011e0d360047810d8011e0d3a004785a88011e1652004785898011e15de0047856e8011e157a004785578011e152e0047853d8011e14be004785268011e0072004785228011e14920047852d8011e14ee004785498011e155a0047855c8011e15b2004785728011e16160047868c8011e171a004780788011e11f2004786e98011e020e004780a08011e0296004780ee8011e01ee004783e58011e017e004784458011e1c7a0047802380436039a010d83e2804360106010d804080436165a010d8135804360df2010d82ad816ca008f01530023c041c008f0dd30023c200c008f0dad0023c1f6c008f0da70023c0484008f011f0023c14c4008f001f0023c011c021b07ff0086c09ac021b05eb0086c1d54021b0e0b0086c2d2c021b07fb0086c083c021b02270086c03ac021b039f0086c051c021b08090086c1f040cb9010585a38041616c201058205804160812010585a5804161d6a0b64807bc012401ef004b007bc001401ef001f007bc083c01ef0e0b0135403c60faa00f18725803c60ad600f1839b803c61cfe061c801ec1f64007b0159001ec23e4007b0e4b001ec15ac007b0737001ec39fc0c39000f80fc8003e1046000f84108003e127a000f810d8003e1dd6000f84a08003e0d3a000f810c8003e0d36000f846b8003e11b2000f84328003e10ce000f810e8003e0d3e000f85228003e1492000f852d8003e14ee000f85498003e155a000f855c8003e15b2000f85728003e1616000f868c8003e171a000f85a38003e128e000f840e8003e16c2000f85a88003e1652000f85898003e15de000f856e8003e157a000f85578003e152e000f853d8003e14be000f85268003e1272000f84648003e0406000f81008003e115a000f803f8003e1baa000f8007800f61016003d8078800f6128a003d8133800f607f6003d8082800f611de003d81de800f601ee003d83de800f60dba003d807a800f602a2003d87b9800f6007a010d83e580436016e010d84458043602da010d825f804360c62010d847c8043603b2010d86d0804360a66010d82be804360a7a010d877d804360f6e010d8355804360b4e010d85b28043607ce010d808681546083e055182188047a0a6708f90299c36840a6709450299c0ef40a6701f90299c08040a6702670299c20840a6708230299c3bac0a6709410299c1a7c0a67021d0299c24e40a6707b90299c15640a6706bb0299c1ae40a67026b0299c042c0a670fd50299c04840a6703ed0299c10c40a6701db0299c25340a670f570299c07240a670edb0299c204c0a67080d03c5412fe0f7a04bf87d6812fe0af204bf82bb812fe0ab204bf871183bea02db07bd00b6c1f6402db016d025fc15e4097f0565047c400f611b2003d80fc800f61046003d8410800f6127a003d8775800f61282003d834e800f60406003d84a3800f6103a003d8405800f601e2003d8100800f61272003d810d800f60432003d810e800f60d3e003d8432800f610ce003d846b800f60d36003d85b0800f616a2003d8594800f61626003d8577800f615ba003d855e800f6155e003d854b800f614f6003d852f800f6149a003d8522800f61492003d852d800f614ee003d8549800f6155a003d855c800f615b2003d8572800f61616003d868c800f6171a003d8456800f601ee003d80a8800f61ee6003d807a800f60dba003d84a2800f611de003d81de800f607f6003d8133800f61baa003d8464800f60072003d85a3800f6097e003d8299800f60c62003d847c800f603b2003d86d0815420073003d001cc00e40bcb020f02f2c382c04d501d984778076611f201d986d08076611b201d987b980766128a01d981de80766128e01d9840e8076607f601d981338076616c201d984338076603e601d980f680766129e01d98298807661f8601d983ae807660f2201d983c780766102601d983cd80766101a01d987ab80766129a01d982188076607da01d9808f8076620b201d983e9807661b6a01d882a8c07e40aa3020302a8c1b740aa30dd502a8c01fc0aa3082102a8c208c0aa3069f02a8c08040aa3055102f2c17940c2b010d030ac042c0c2b0b65030ac09ac0c2b06a902d3417961baa05e580fc81796104205e58411817960d3e05e582cb81796004205e58135817960d5605e582d38179616ca05e581f381796083e05e582188047a0b4f0e0b02d3c3ad40b4f060b02d3c15540b4f05a702f2c3a640bcb0eb102f2c3f840da9) (ReplayFast.packedGroup 3 0xb61001ec2d44007b0b29001ec2c4c007b0aef001ec2b74007b0abd001ec2abc007b0a97001ec29ec007b0a5f001ec2934007b0039001ec2914007b0a49001ec296c007b0a77001ec2a4c007b0aad001ec2ae4007b0ad9001ec2b94007b0b0b001ec3464007b0b8d001ec2d1c007b0939001ec080c007b0803001ec1b6c007b051d001ec10ac007b090f001ec07c4007b0105001ec00f4008f07bd0023c03d4008f064d0023c0ffc008f05630023c03c4008f07cb0023c1714008f057b0023c23e4008f088b0023c1ed4008f053f0023c041c008f0efb0023c083c008f06ab0023c08a4008f00630023c011c01d70f870075c0b6401d702cd0075c252c01d70b0d0075c1c7c01d704770075c3a6401d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4780028011e083e004787ab8011e041e004783ff8011e1026004781f88011e1c160047830f8011e129a004783078011e1da20047837e81e12007b01f9001ec0804007b0823001ec2084007b021d001ec3bac007b0941001ec1a7c007b0865001ec219c007b08d7001ec2364007b0219001ec1a6c007b021b001ec1a74007b0947001ec2074007b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4783ea8011e121e004784218011e0402004784a28011e04ce004784108011e10460047834f8011e043a0047846c8011e0282004780a58011e0866004780248011e0466) (ReplayFast.packedGroup 0 0x11e1cfe004780fc8011e1dd6004784a08011e0ad6))))))
def a11 : List (Nat × Nat) := [(7,0x3c81c00c806002f81740b804f02700c0040), (28,0xaa8084027807c01e004), (30,0xf207883801800be05d02e015209d030012408001f), (35,0x15501e00e006002e815c0ad052027412006e030012408003e01800a804000e), (120,0x1e20cd05802b415209d), (123,0x2aa0440120084028012406002d010004401c004), (130,0x1d58e060e4037819009e02f), (134,0x155027412c06682e815809d04680f807603001680a803e004), (168,0x3821b641c00cd050027412808c03000ec03e01b), (236,0x1c0cc685f707c83c81e00e4070035019e0c005f02bc1580a804882380c8060027812408003f01e00ec06001f), (607,0x77034019a0be05802bc1440a0049024411c084)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb6500e5c25340397006300e5c375c039704a700e5c040c0397008300e5c2cb403970e9900e5c2c34039702cd00e5c0c9403970f8700e5c02cc0141010387cd8040e03ae01c88023c2324008f003d0023c2514008f07c70023c07e4008f08210023c208c008f02190023c3bac008f09410023c1a6c008f021b0023c1a74008f09470023c2074008f0b610023c2d44008f0b290023c2c4c008f0aef0023c2b74008f0abd0023c235c008f08d90023c2194008f08670023c0874008f069f0023c2914008f0a490023c296c008f0a770023c2a4c008f09390023c080c008f08430023c040c008f004700e5c1f5c03970f7300e5c3dbc0397025700e5c04340397016d00e5c072c03a307cb00e8c02fc03a3088b00e8c38f403a301d10121c07cc048701ed0121c253c048705310121c08cc04870efb0121c3efc0487055b0121c38c4048707630121c16d404870e53032f408ce0a82023382c183ce203a3088b00e8c38f403a3093900e8c23e403a30dd300e8c1f4c03a307c700e8c07e403a3082300e8c208403a3021b00e8c3bac03a3094100e8c1a7403a3021900e8c1a6c03a308d700e8c236403a3086500e8c219c03a3021d00e8c1a7c03a30a4500e8c292403a30a5b00e8c29dc03a30a9300e8c2ab403a30ab900e8c2b6403a30ae500e8c2c2c03a30d1900e8c2e3403a30b4700e8c2d8403a30b5100e8c232403a3020100e8c07440467055b0119c182c04670e310119c0544046705b50119c2d94046705b30119c3a0c046707f10119c1be40467094d0119c2cb4046704a70119c0c84046702430119c0bdc039101d18445807461c7a01d180fc80746040201d1846480746104601d1841080746043a01d1877580746128201d1834f8074610ca01d184338074611ae01d1846c80746043201d1834d80746043601d1834e8074616a201d1859480746162601d185778074615ba01d1855e80746155e01d1854b8074614f601d1852f80746149a01d1801c80746148a01d185248074614b601d1853b80746152601d1855680746157201d1856c8074615ca01d18585807461a3201d185c680746127201d1877d8074604d601d187b6807460a8201d18040807461d6a01d1879c807460b2a01d185a5807460f8201d182c1807460b0a01d183f780746044e01d1849080746161a01d181928074608ce01d1815c8027a039708f900e5c2364039701f900e5c208c0397082100e5c3bac0397094100e5c1a740397020300e5c3dcc0397084300e5c08040397021b00e5c251c0397081d00e5c08640397069b00e5c235c0397086500e5c219c0397021d00e5c1a7c03970a4500e5c292403970a5b00e5c29dc03970a9300e5c2ab403970ab900e5c2b6403970ae500e5c2c2c03970d1900e5c2e340397094500e5c0fec0397026700e5c232403970b6100e5c2d4403970b2900e5c2c4c03970aef00e5c2b7403970abd00e5c2abc03970a9700e5c29ec03970a5f00e5c29340397003900e5c2d1c0397093900e5c03dc0397042900e5c072c03a301f300e8c07b403a3094f00e8c14c403a30fc300e8c074404670ebd0119c2d94046707630119c0f9c046707910119c204c083901d1875a807461da201d185a5807460f2601d181d98074610260f5680e5c10a4039701d100e5c04a40397093900e5c23e403970dd300e5c1f4c039701f900e5c08040397082300e5c20840397021b00e5c3bac0397094100e5c1a740397021900e5c1a6c039708d700e5c23640397086500e5c219c0397021d00e5c1a7c03970a4500e5c292403970a5b00e5c29dc03970a9300e5c2ab403970ab900e5c2b6403970ae500e5c2c2c03970d1900e5c2e340397094500e5c0fec0397026700e5c2d1c03970b6100e5c2d4403970b2900e5c2c4c03970aef00e5c2b7403970abd00e5c2abc03970a9700e5c29ec03970a5f00e5c2934039708c900e5c080c0397023300e5c182c03970b6500e5c0f9c0397041d00e5c107c0397011f00e5c204c039703b900e5c36b40397094b00e5c0734039701cb0128c020c04a3080d0128c129c04a30b2d0128c253404a306f90128c3a0c04a30edb03c3408ce01620233801c808ce04d602338040808ce003e0233802c808ce04a200a280b6c177402db05df07df404360fae010d812b804360c5e010d82ff804361f5a010d82ee83bea008f08430023c07e4008f02010023c208c008f08210023c086c008f0eeb0023c2504008f069d0023c0864008f069b0023c235c008f08d90023c2194008f08670023c0874008f069f0023c2914008f0a490023c296c008f0a770023c2a4c008f0aad0023c2ae4008f0ad90023c2b94008f0b0b0023c3464008f0b8d0023c2514008f03fb0023c099c008f07c70023c2324008f0b610023c2d44008f0b290023c2c4c008f0aef0023c2b74008f0abd0023c2abc008f0a970023c29ec008f0a5f0023c2934008f00390023c24e4008f090f0023c07c4008f00470086c23e4021b0dd30086c041c021b01410086c052c021b01530086c0774021b00f70086c043402db07cb00b6c02fc02db088b00b6c38f402db015100b6c073402db0dad00b6c3e0402db03ed00b6c253402db0e8300b6c1bf40b55004784648011e1272004784878011e03e2004784218011e03f2004781008011e1046004784108011e0436004787758011e12820047834e8011e04320047834d8011e11ae0047846c8011e10ca004784338011e043a0047834f8011e148a004785248011e14b60047853b8011e1526004785568011e15720047856c8011e15ca004785858011e1a32004785c68011e128a004781fd8011e0f8e004785b08011e16a2004785948011e1626004785778011e15ba0047855e8011e155e0047854b8011e14f60047852f8011e149a0047801c8011e168e004783ea8011e1c96004782b58011e1cfe004780758011e008e016d83e5805b6017e016d8445805b61c7a016d82d5805b60b6a016d837c805b60d6e016d8283805b61c62061e8075c1f5401d707d30075c044401d7061f0075c1cc416c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1f100e5c07e403970eeb00e5c25040397056300e5c080c039708d900e5c219c0397082100e5c208c0397069f00e5c03d4039706dd00e5c1ef40397020100e5c08740397086500e5c235c0397021900e5c1a6c0397021b00e5c1a7403970b6100e5c2d4403970b2900e5c2c4c03970aef00e5c2b7403970abd00e5c2abc03970a9700e5c29ec03970a5f00e5c29340397003900e5c291403970a4900e5c296c03970a7700e5c2a4c03970aad00e5c2ae403970ad900e5c2b9403970b0b00e5c346403970b8d00e5c2d1c039707d500e5c190403970e4b00e5c39fc03970f6700e5c15ec039700eb00e5c1874039707cb00e5c1714039707b500e5c14fc0397073100e5c1cec0397088b00e5c083c0397) (ReplayFast.packedGroup 2 0x90e0f7a024387b38090e0aa6057c8050c2c2c01430b290050c0284048700a30121c020c048700810121c2cb40487026b0121c3a6404870e0b0121c2c3404870069010740746161601d1859480746064a01d1819080746161a01d1874c82cb2039708c900e5c24e40397))))
def a12 : List (Nat × Nat) := [(35,0xf2070030017c0ba05c02a413c09d0480180092040), (80,0x704357955023c0e006a027810806002f015007c03b010007c01c004), (117,0xeac72d06682f015a0a404600ec05e02b), (129,0x2e80f404f01f00f007602a010007c034016), (134,0xee05f02bc15a0a9051024811c084), (182,0x1c5079033415e0ab054829c144092), (229,0x75607003001740ad054827813a091030012408002f), (232,0x70435783801a806002f815009e01f), (281,0x5c02dc1520a004e826410e018), (289,0xd006682a41440a0049024411c08c)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x155847780556127a015580aa805ae128a016b81de805ae01e6016b83e7805ae1f5a016b830b818a202ab080300aac1b6c02ab063300aac1cdc02ab0fad00aac11dc02ab075500aac179c02ab07fb03924038e127a00e380078038e007a00e384778038e03f200e381008038e119200e384108038e104600e3810c8038e1dd600e384a08038e0d3600e3810d8038e0d3a00e384a38038e103a00e385b08038e16a200e3846b8038e11b200e384328038e10ce00e3810e8038e0d3e00e385228038e149200e3852d8038e14ee00e385498038e155a00e3855c8038e15b200e385728038e03a200e385948038e162600e385778038e15ba00e3855e8038e155e00e3854b8038e14f600e3852f8038e149a00e3801c8038e161600e3868c8038e171a00e385a38038e127200e381018038e01c6015583eb805561ee6015587b78055602aa016b83de805ae0dba016b82b1805ae02be016b83ec805ae0c7a016b8318805ae128a016b847c805ae04ce016b81fd805ae077a016b86e9805ae1b42016b80b0805ae083e016b8216805ae085e016b8218805ae0142016b808f805ae0f96016b83e9805ae0afa016b8314805ae0f6a016b83e7803ca02c3094100b0c1ffc02c303ed00b0c0f9c02c3094d00b0c2d9402c306fd00b0c1aa40d79015f82b18057e0f7a015f87d68057e097e015f82bd8057e0b8a015f83da8057e1c46054c80aac219c02ab08d900aac07e402ab020300aac208402ab082300aac24f402ab0eeb00aac250402ab069f00aac251c02ab081d00aac003c02ab003d00aac038c02ab0f6f00aac1a7402ab0f7300aac23bc02ab020100aac232402ab021900aac1a6c02ab021b00aac2d8402ab0b5100aac235c02ab086500aac087402ab0a4500aac292402ab0a5b00aac29dc02ab0a9300aac2ab402ab0ab900aac2b6402ab0ae500aac074402ab07c700aac2ca402ab0b1300aac2bbc02ab0add00aac2af402ab0aaf00aac2a5c02ab0a7b00aac297c02ab0a4d00aac00e402ab093900aac210c02ab026900aac003402ab00e500aac011c02ab07cb00aac02fc02ab088b00aac38f402ab00ed00aac23e402ab0da100aac054402ab004d00aac09ac02ab0e0b00aac153c02ab0f3900aac165402ab0eab00aac3a8402ab06f900aac16840b65004d86e980136003e004d808580136009a015580948048202a30dd300a8c1ee402a3055b00a8c013402a3026b00a8c04a402a3010b0090403b61c7a00ed83e3803b603f200ed8410803b6104600ed834f803b60d3600ed82b5803b61cfe00ed82da803b60b5600ed837c803b61d4200ed8283803b61c1600ed82a7803b61e7200ed87558165201cb07d70072c219c01cb08d90072c1f6401cb016b0072c18ac01cb0fad0072c23e401cb06010072c17fc01cb0ebd0072c17a41df500e384778038e03f200e381008038e119200e384108038e104600e3849e8038e043200e387758038e128200e3834d8038e043600e3834e8038e16c200e385a88038e11ae00e3846c8038e10ca00e384338038e043a00e3834f8038e148a00e385248038e14b600e3853b8038e152600e385568038e157200e3856c8038e15ca00e380e88038e0f8e00e385948038e162600e385778038e15ba00e3855e8038e155e00e3854b8038e14f600e3852f8038e149a00e3801c8038e161600e3868c8038e171a00e3849c8038e040600e384878038e020a00e380af8038e0f7a00e3836e8038e01ea00e382b18038e01c600e580a780396086600e58050803960f9600e582bc803960fb200e58072803b611f200ed8329803b61ba600ed82ed803b60f8a00ed8041803b602a200ed8596803b61cb600ed837c816ba01cb07d90072c158c01cb07c70072c191c01cb0e7f0072c251401cb02670072c0ef401cb041f0072c3d5c01cb08130072c0fc401cb094d0072c1bf401cb0f310072c398c0b5500e384878038e10ca00e3846b8038e128e00e380768038e028200e3809f8038e021e00e380888038e01c600e5807280d2a01db090f0076c1f6401db01610076c03b402ab015500b6c251402db013d00b6c23e402db07d300b6c1cdc02db0e7f03104057e121e015f84778057e03f2015f81008057e1192015f84108057e1046015f849e8057e0432015f87758057e1282015f834d8057e11ae015f846c8057e10ca015f84338057e043a015f834f8057e148a015f85248057e14b6015f853b8057e1526015f85568057e1572015f856c8057e15ca015f80e88057e0f8e015f85948057e1626015f85778057e15ba015f855e8057e155e015f854b8057e14f6015f852f8057e149a015f801c8057e1272015f84218057e04d2015f80068057e02be016d8023805b60f96016d805f805b61116016d871e805b602da01cb87058072e04d601cb80878072e028201cb80a58072e009a01cb83dc8072e003e01cb847c8072e1cfe01cb82da8072e0b5601cb837c8141a02db020f00b6c153c02db022900b6c038c02db0f3900b6c04fc02db07c100a34011e01420047805880122007b01f9001ec3bac007b0941001ec251c007b081d001ec24e4007b08c9001ec219c007b08d9001ec080c007b003d0023c2514008f004700b6c05b40397090f00e5c07c40395016d8410805b61046016d834f805b601ea016d834e805b60fae016d87b9805b61f6a016d80b68095a039708c900e5c24e4039701f900e5c20840397082300e5c08640397021d00e5c3bac0397094100e5c1a6c0397069f00e5c086c0397069d00e5c2d8403970b5100e5c235c039708d900e5c21940397086700e5c291403970a4900e5c296c03970a7700e5c2a4c03970aad00e5c2ae403970ad900e5c2b9403970b2900e5c2c4c03970aef00e5c2b7403970abd00e5c2abc03970a9700e5c29ec03970a5f00e5c29340397020100e5c00e4039701d100e5c080c039706dd00e5c03d40397056300e5c090c039707cb00e5c02840397014f00e5c2c2c03970d1900e5c2e34039703fb00e5c243c039701cb0128c23e404a3015b0128c041c0281) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xd8410800361046000d849e800361dd6000d84a0800360d3e000d8464800361272000d80718003603e2000d8487800361ede000d834e800361ee6000d810c800360d36000d810d80036128e000d840e8003616c2000d85a8800361652000d85898003615de000d856e80036157a000d846b8003610ca000d810e80036148a000d85248003614b6000d853b800361526000d80f6800360a62000d804280036001e000d801e8003611de000d810080036155a000d855c8003615b2000d85728003603a2000d83e380036155e000d854b8003614f6000d852f80036149a000d801c800361086000d813480036001a00a780728029e014e00bf83e5802fe017e01018445804061c7a010180768040611f2010186d08040602a2010180268040604d601018705804060a9e0101879c804060b0e01018750804060df2010182d0816ca014f08ef0053c24f4014f08430053c0034014f08670053c2364014f090f0053c3dbc014f08650053c235c014f0b130053c2bbc014f0add0053c2af4014f0aaf0053c2a5c014f0a7b0053c297c014f0a4d0053c2914014f0a490053c296c014f0a770053c2a4c014f0aad0053c2ae4014f0ad90053c2b94014f08c90053c0124014f00b10053c0404014f00a700aac1f0402ab015500b5c23e402d70da100b5c013402d7026b00b5c382c02d7020f00b5c153c02d7006300b5c366402d7006900b5c222c02d700f300b5c2c3402d70f4b00b5c0efc02d706ef04a540556121e) (ReplayFast.packedGroup 0 0xd84338003611b2000d80fc800360406))))
def a13 : List (Nat × Nat) := [(6,0x3c81c00c806002f81740b804f02400c0040), (30,0x7903801800be05d02e015209e04e8180092040), (35,0x70435795501c00d404f024010806002f01500a003e01d80c004001f0088038010004), (38,0x2b012005001d80c005a0240088038016008), (113,0x3c81c00c806002f81740b804f018008003e), (118,0x3c819a0c805d02e015a0a8050027813a0990490240030008), (168,0x2aa033415809d048023410805001d80c005a0240088038010004), (175,0x1dc0d0066832017c0b005782a014409d049024411c084), (176,0xeac72d070034019e0c004e82300e206d030013008002d)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14f007cc075c01f30105007cc04f401f301c9007cc073401f307cf007cc36bc01f307db007cc369c01f300cb007cc023c01f30f8f007cc168c01f307f1007cc1ee401f30b2d007cc198401f306a7007cc163c01f306bd007cc17d401f3072f007cc1c541d7900e583ec8039602ce00e580ac80396120200e58468803960db600e5828e80396017e00e583a9803960ea200e58397803960e2a0ebc805fc059c017f0159005fc2404017f07ab005f4038e0fb200e3834a8038e0d1a00e383ef8038e1cfa00e384098038e017e00e3841a8038e107a00e384298038e02b600e384258038e0f4a00e3842a8038e065200e382068038e0a0600e382808407a017f0813005fc059c017f0159005fc2404017f08a7005fc2424017f07a5005fc01fc017f090b005fc0ca4017f040d005fc128c017f04f9080f400f60fb2003d80fc800f61046003d8410800f60d3a003d8006800f61cf2003d8725800f61f4a003d834a800f60d26003d83e5800f60bae003d801e802fe1c6a00bf871d802fe106600bf8431802fe1cca00bf80b3802fe10de00bf83d5802fe0f5a0fa0801ec392c007b0e79001ec1f54007b07d9001ec07e4007b0823001ec2084007b021d001ec1a7c007b0a45001ec1a74007b069b001ec0864007b021b001ec0804007b003d005fc2184017f08d3005fc2354017f08a9005fc245c017f083f005fc2924017f007f005fc3754017f081d005fc00cc017f0a5b005fc2d84017f0a77005fc2d44017f0a93005fc2a9c017f0abb005fc2b64017f0ae5005fc2c2c017f01d1005fc3464017f00a3005fc2e34017f00b5005fc075c017f0b47005fc358c017f0b71005fc02fc01c70f7f0071c189c01c707310071c1cec01c707d30071c2d9401c70b750071c129c1f7500bf86ea802fe0faa00bf80fc802fe104600bf83dc802fe0d7600bf87a0802fe0c4a00bf86d7802fe0fa601cc801ec392c007b0e79001ec1f64007b01f9001ec208c007b0821001ec0874007b069f001ec2914007b069d001ec1a6c007b0219001ec086c007b0201001ec0104007b0081001ec059c007b0839001ec20dc007b0835001ec2134007b0831001ec01fc007b0dd5001ec2074007b0a4f001ec2d84007b0a5f001ec2d44007b0a7b001ec2ca4007b0a97001ec2c4c007b0aaf001ec2bbc007b0abb001ec2b74007b0ad9001ec2b14007b0ae5001ec2acc007b0b0b001ec0744007b0a9f001ec3464007b00a3001ec2a04007b0b8d001ec075c007b0a67001ec2d1c007b0a51001ec02fc007b055d001ec00f401c7023f077d402fe1c9600bf873c802fe0faa00bf87bf802fe01d600bf8398802fe0e7600bf87dd802fe16ca00bf82538214a01030e4b0040c39e4010307d50040c07e4010308210040c208c0103069f0040c029c01030081005fc08fc017f0efb005fc1574017f0e2f03134029e0faa00a787248029e11c200a7839b81892010307d50040c07e4010308230040c20840103069d0040c1a6c010302190040c086c010300810053c029c017f0f7f005fc1cdc017f08df005fc21b4017f096b005fc2934017f081d005fc297c017f0b87005fc29ec017f0d63005fc2a5c017f0b47005fc2abc017f0b8d005fc2aec017f0d19005fc2b64017f0b0b05724029e03f200a781008029e008200a787258029e1cf200a783ea8029e0fa200a784108029e104600a7834f8029e0d3a00a7834d8029e043a00a7810d8029e040600a783dc8029e0d7600a7835a8029e0d6200a782ae8029e0c4a00a7877d8029e0fa600a783d98029e0a8200a783078029e1fa200a782f98029e1d6a00a783fe8029e1d9e00a783e78029e1c5200a783fd8029e0daa00a783f98029e1f8600a78053802fe010a00bf83d4802fe0f5607288053c0104014f040d0053c102c014f02530053c23a4014f097b0053c22f4014f08770053c0d2c014f007f0053c02bc01450085809e80216029e0085827d8021601460085803f8021611760085880f822f201030e790040c1f54010301f90040c208c010308210040c0874010302010040c00f401030f7f0040c0204010b07370042c25ac1039003d8725800f60faa003d80fc800f61042003d8411800f60d3e003d8101800f60402003d835d800f60aba003d801e802160c4a00858767802160fa6060e8040c010401030e4b0040c39e4010307d50040c07e4010308230040c20840103021d0040c1a7c01030a450040c1a740103069b0040c08640103021b0040c3dfc010306270040c1cc4010307370040c1cec010307d30040c183c010308df0040c22cc01030b870040c21b4010309710040c382c0103007f0040c375401030a490040c083c01030a5b0040c29dc01030a930040c2ab401030ab70040c2b4c01030cc70040c2c0c01030b1d0040c2d0401030b5b0040c1024010304a70040c0724010301030040c077401030d99009e400f60082003d8725800f60faa003d83dc800f60d76003d835a800f60d62003d82ae800f60c4a003d877d800f604d6003d83e9800f60a82003d8040800f61fa2003d83e7800f61c52003d836a800f60fe6003d8051800f6029e003d8057800f604a6013c8006c07e4001b02030006c0804001b08230006c2084001b08d90006c24f4001b08670006c2324001b09470006c235c001b09390006c2194001b0eeb0006c086c001b02190006c0874001b081d0006c2504001b0b610006c1a6c001b069d0006c1a7c001b0b510006c2914001b0b290006c2924001b0b130006c296c001b0aef0006c29dc001b0add0006c2a4c001b0abd0006c2ab4001b0ab90006c2b64001b0ae50006c2c2c001b0d190006c2e34001b0b470006c003c001b003d0006c23bc001b00e30006c07c4001b090f0006c3dcc001b0f6f0006c0034010b06dd0042c158c010b015f0042c1f64010b063d0042c18c4010b09450042c23e4010b02670042c0fec010b03bd0042c0584010b0dd30042c3684010b041f0042c0764010b042f0042c10c4010b094b0042c047c010b0dcd0042c1f4c010b00f90042c1f3c0c51) (ReplayFast.packedGroup 3 0x4f87a08013e009e00e5852f803961b5e00e5800280396149a00e580e680396041e00e58085803961c16026a8071c1f6401c707d10071c07e401c708230071c208401c7021d0071c1a7c01c70a450071c1a7401c7069b0071c086401c7021b0071c3bac01c702030071c080401c700410071c038c01cb05d70072c039401f30839007cc20dc01f30835007cc213401f30831007cc20f401f3007f007cc375401f3081d007cc293c01f3015b007cc041c01f30b61007cc297c01f3084b007cc2d4401f30a7b007cc1b6c01f30b29007cc2a5c01f30b13007cc2abc01f30aef007cc2aec01f30add007cc2b6401f30ac5007cc2b9401f30b0b007cc074401f30d19007cc028c01f30b8d007cc02d401f3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f848b8013e107e004f847a8013e1492004f803f8013e1baa004f840e8013e04d2004f80198013e004e004f852d8013e16c2004f853b8013e16a2004f85498013e1652004f85538013e1626004f855d8013e15de004f856c8013e15ba004f85728013e158a004f80e88013e1556004f80518013e152e004f805a8013e0162004f80eb8013e14f6) (ReplayFast.packedGroup 1 0x4f80fc8013e1046004f84108013e043a004f834f8013e148a004f834e8013e0d36004f810c8013e0436004f81008013e01c6004f84308013e11a6004f846a8013e1152))))
def a14 : List (Nat × Nat) := [(6,0x1e40e0064030017c0ba05c02780c0040), (30,0x79038019a0c805f02e81700ae05682a413c09c048018009204001f00ec06201f), (39,0x1e40e0066830417c0ba05c02b81580a904f0270124090030012408003e01d80c404001f), (64,0x2020f207003341900c105d02e01600ae05682a413c09c04c8248100070030012408003e01d80bc04001f), (66,0x1fc0fc07002b813c09c04001b80c005e01f00ec05e02a013008003e00e), (83,0xe006682f01600ad052028c0e0060), (95,0x4041c00c1056027813806002780f8076031017808003e011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x698107801a6044e00698034805ae073e016b8586805ae076a016b83af8214202ab004100aac1f2c02ab00b900aac09a402ab08a100aac216402ab08b500aac216c02ab08a300aac229c02ab0a4900aac207402ab010700aac297402ab0b6100aac29ec02ab0b5100aac2a5c02ab0aaf00aac2aec02ab0ad900aac2b9402ab0b0b00aac074402ab0d1900aac2e3402ab0b4700aac041402ab0d6300aac050402ab0b7100aac13ec02ab043300aac055402d7064b00b5c22cc02d7016b00b6c1a4402db0e5d00b6c39f402db0b7500b6c0fb402db041f00b6c107402db07fb00b6c0f0402db03b300b6c145c02db08b900b6c2d2c02db08bd00b6c1d640ee5016b8459805ae1026016b820e805ae1eae016b81f6805ae0772016b85ba805ae0f5208b880aac1a5402ab068d00aac39f402ab081300aac2dd402ab101f00aac22f402ab07a500aac22cc02ab03ed020e400ce03f200338411800ce10420033810e800ce0d3e00338522800ce0d3a0033834d800ce04320033810d800ce02aa00338430800ce11a60033846a800ce115200338431800ce122e0033841f800ce11ea00338524800ce00fe00338013800ce103a00338134800ce0066016b852d805ae0096016b85b0805ae14ee016b8058805ae16a2016b8549805ae0146016b8553805ae03a2016b855d805ae15ca0ad880aac07e402ab082300aac208402ab021d00aac1a7c02ab0a4500aac1a7402ab069b00aac086402ab021b00aac010402ab015500b5c20e402d7083700b5c20d402d7084d00b5c20c402d7083300b5c20f402d7007f00b5c207402d70a4f00b5c041c02d70b6100b5c297c02d70b5100b5c29ec02d70a9700b5c2abc02d70abb00b5c2b6402d70ae500b5c2c2c02d701d100b5c346402d700a300b5c2e3402d7014f00b5c04140281015580208055604d2015580aa805ae10b6016b842f805ae1baa016b80838040202ab026900aac010402ab01f900aac208c02ab082100aac087402ab069f00aac291402ab069d00aac1a6c02ab021900aac086c02ab015500b5c374c02d7010700b5c040402d708a100b5c216402d708b500b5c228c02d70a4900b5c207402d70a5d00b5c2d8402d70a7b00b5c2d4402d70a9700b5c2ca402d70aaf00b5c2c4c02d70abb00b5c2bbc02d70ad900b5c2b7402d70ae500b5c2b1402d70b0b00b5c074402d70ab300b5c346402d70a9f00b5c2e3402d70a8100b5c041402d70a6100b5c050402d70a4d00b5c053c01410155813480556148a015584538055610ba0155848180556119e015584688055600fe0155852480556103a0155852d8055616c20155853b8055616a20155854a805561652015585578055616260155855d8055615de0155856c8055615ba0155857280556158a015580e880556156601558051805561532015580588055614f6015580248055600960155852f80556000a0155800e80556149a01558135805561c16020e8080c01fc020300270080c012c020305970080c025c02030db707a0403e6102600f98480803e6114e00f98484803e60f4a00f9803f803e6121600f98194803e6081a00f98251803e609f2101e8072c00f401cb01f90072c208c01cb08210072c087401cb069f0072c291401cb069d0072c1a6c01cb02190072c086c01cb000d0072c080401cb0e790072c18fc01cb06950072c1a4c01cb07cb0072c175c01cb00810072c218401cb08d30072c235401cb08a90072c218c01cb09170072c20fc01cb0a490072c01fc01cb081d0072c09a401cb00330072c296c01cb0b610072c29dc01cb0b510072c2a4c01cb0b290072c2a9c01cb0b130072c2aec01cb0aef0072c2b6401cb0add0072c2b9401cb0ac50072c074401cb0aab0072c028c01cb0a970072c02c401cb0a7b0072c012401cb004b0072c297c01cb00050072c007401cb0a4d0072c09ac01cb0e0b01074020610260081831f802061c96008183e88020603f2008184118020610420081810e802060432008181008020600820081804080396080e00e5807180396106e00e5841a80396109a00e584188039600fe00e5812a803960ff600e581dc803960bf200e58428803960f9e00e583d4803960f4600e5809f8039610a600e5842a8039609f6100e8040c204c0103063f0040c392c01030e790040c07e4010308230040c20840103069d0040c1a6c010300810072c38d401cb0e3b0072c21bc01cb0e650072c1eac01cb07ad0072c201c0ead00e381348038e0fa200e382038038e046a00e387b58038e085200e382198038e009200e3809f8038e0f6a00e383e7817ea007b01f9001ec208c007b0821001ec0874007b069f001ec2914007b069d001ec1a6c007b0219001ec086c007b000d001ec080c007b0201001ec1f64007b003d0071c07c401c701f30071c07b401c708610071c234c01c708d50071c22a401c708630071c245c01c7083f0071c247c01c7090d0071c292401c7081d0071c02e401c70fcb0071c296c01c70a770071c2a4c01c70aa70071c2aec01c70ad90071c2b9401c70b0b0071c346401c70b8d0071c038c01cb08f50072c05cc01cb09150072c1b6c01cb07a50072c3f0401cb07530072c1cbc1d7900e385a38038e107e00e381348038e115200e386ea8038e123e00e384318038e11aa00e383ec8038e0faa00e3873c8038e1c9600e387d28038e0d2a00e383498038e0bae00e387a98038e0f3e00e383d18038e0f4a00e3848d8038e122a00e381dc8038e1c0200e381fd8038e009e00e3877d8038e0aba00e387bf8038e0ffe00e383988038e20b200e3825382d92009f07d10027c1504009f05e102fd400f6001a003d80fc800f60402003d801e8013e01c6004f80278039610be00e584198039602b208628071c1f6401c707cb0071c1a5401c7068d0071c1f7c01c70e7d0071c038c01cb08a90072c02e4107d00e384098038e01c600e5841a80396107a00e584298039602b600e58425803960f4a00e5842a80396065200e58206803960a0600e582808407a01c700b90071c0564114d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x698019801a6104600698410801a6043a0069834f801a6148a0069834e801a60d360069810c801a6043600698020801a602aa0069841c801a6106e0069841a801a6109a00698418801a610660069841e801a600fe006986ea801a6103a00698527801a6020e006985b0801a614be006985a8801a614f600698594801a6152e00698589801a6155e00698577801a615760069856e801a615b200698562801a615ca00698559801a61616006980e8801a6153e0069868c801a61502006985c6801a614ce00698082801a614a2006980a0801a6029e006980ee801a6013e006980e6801a60f82006983ed801a61b4e00698420801a60cc20069832e801a60bc6006982f0801a60f9e00698404801a61696) (ReplayFast.packedGroup 2 0x9f87398027e1c96009f80538027e0faa009f83e88027e02e2009f84338027e128a009f840b8027e0e6e009f83128027e0c3a009f83028027e0c06009f82b48027e1df6009f82f08027e0bf2009f838a8027e0e360ebc8019c00f40067000d0019c07e4006702010019c039400670033004fc01a4013f08a9004fc02e4107d006980fc801a60402))))
def a15 : List (Nat × Nat) := [(25,0x1e40e0066832017c0ba05c02b815209e04e02400c004902000f807601f), (30,0x1e40e0066832017c0ba05c02b815209e04e02400c004902000ec06201f), (39,0x2e016e0b00548290132087), (52,0xf207003341820be05d02e015c0ac0548278138090030012408003e01d80c005e01f), (64,0x8083c81c00cd06403041740b805702b415209e04e0264120060024810007c03b01800bc04001f), (79,0xf207003341800bb05c02c015a0a9038018008003b), (113,0xb805802b81520a404802000e204f024811407c030017808002200e), (124,0x10107e03801820ac04f02700e006002780f807602f016008003e011), (128,0x2e815809002800f807803b01800b405402000f807402200e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x235836d808d60e42023582f9808d60bea02358727808d60bc60235828e808d61d7a0235839781d52026709110099c211402670159047d4045e014e011780a28045e0fb2011783f28045e007a011780728045e1ce20117840a8045e1f4a011783498045e022e0133841a804ce107e0133841e804ce1baa013380ad804ce1096013383d2804ce0f56013383d6804ce10aa01338429804ce10a20133822e804ce0a0601338700804ce1b8a01338248808da022f0133008bc374c022f0159008bc05cc022f08a9008bc2454022f0f5b008bc01fc022f07a5008bc1eac022f07ad008bc3714022f091f008bc2474022f0795008bc1294022f0e01008bc1244022f04e3008bc3eec022f01170264404ce114e0133847a804ce00fe013386ea804ce02ce01338480804ce0f4a013383d5804ce0f5a01338485804ce121201338483804ce094a0133822e804ce1c02013386e2804ce046e01338289804ce092201338278804ce02660fba80a2c243c028b084300a2c056411f100a783ec8029e0fa200a783f48029e0faa00a787258029e014e014583de805160aca014580a2808d61d2e0235874e808d61d7202358769808d61daa0235876b808d61db2023584a4808d6116e0235873c808d61f4a02358349808d61efe0235834a808d600fe023586ea808d60c4e02358732808d60e6e0235839d808d60f96023582e6808d60fa6023583df808d60dfe0235844a808d6114a023582d6808d60afe0235805d808d61c12023582a1808d60bf6023582f9808d60f9e0235811a80946205a02518372809460e4602518360809460af6025183d8809460a6a02518362809460d8e0251840881e3a046b0895011ac370c046b0da7011ac1f94046b0015011ac40d4046b00b3011ac06e4046b01d3011ac1c2c046b00a5011ac06d4046b0fbb011ac139412f901458053805160aca01458725805160faa014583ec8051602da014580fc80516028a02358410808d6104602358100808d60406023587ce808d61ef60235834f808d61eca0235836e808d6122202358434808d6115e0235846d808d6127a02358020808d601ea0235803f808d61cf2023587d2808d61efe0235834a808d60c4e02358398808d60e6e0235839d808d60d5e023583e5808d61d7a023584aa808d612b2023580ec808d6044e0235836a808d60fe6023587e1808d60146023584ad808d609f2100e80b6c159402db0e4b00b6c1f5402db07d100b6c39cc02db00e500b6c189c02db061d00b6c205c02db0e4900b6c3b2c02db060300b6c1ce402db0ebd00b6c178c02db0fd100b6c17e402db054300b6c14fc02db0fab077d405160fca01458053805160aca014583de805161c96014583ea805160fb2014583e88051603f2014580068051610420145841180516040201458101805161f3a0145873c805161f4a01458349805160a72014587bf805161eca0145810d80516043a0145836e805160d2a01458313805160e620145839b805160e7601458357805160f96014582e6805160fa60145875e805160c1e014583fc805160f6e01458706805160ade014580b68051603b201458113805160daa014583f9805161f86014583d8805160e2e014582fc805160f9e014582f180516028a02358454808d6123a02358442808d6123e02358486808d6094a0fcc80a2c0104028b014500424089e0fa2022787bc8089e1d8e05f880ecc1f4403b30ec900ecc3b0c0bf101c9844d8072600ca092e80bdc1f4402f7014f00bdc10b402f7013d00bdc108c02f707cf00bdc1fec0bf1016d80fc805b60402016d83ec805b602f6016d846f805b61166016d8436805b612d6016d84b8805b61126016d81b0805b600fe016d86ea805b602fe016d8253805b600c601028053c1f64014f00a700b6c1f2c02db016d00e4c252403930e79034a405b60f96016d80b68072603f201c987bd80726007a01c98457807260172084480b6c1f6402db0e7300b6c1a54039100a783ec8029e03b200a780b68029e044e00a7840b8029e03f200a787398029e039200a7834a8029e0bae00a780e58029e014e023580b3808d611aa02358431805aa014f0e730053c392c014f07d10053c029c046b016b011ac21a4046b086f011ac152c1e8d022783ec8089e0402022787bd8089e108a022784888089e115e0227849e8089e02ce0227803f8089e1cf2022787d28089e0d26022784aa8089e0f4a022783d58089e12b6022784ac8089e0652022782068089e09460227827c8407a03b30e4b00ecc1f5403b307d900ecc3b4c03b30ed900ecc252403b308b700ecc246403b3084f00ecc39e403b3069300ecc01fc03b30dd500ecc059c03b30e6500ecc25b403b307bf00ecc0cf403b3073700ecc1eac03b3097d00ecc3dfc03b3062500ecc25e403b304a500ecc1ee403b307d300ecc3eec03b301d50047405b60fca016d83ec805b6007a016d8739805b601ca016d840b805b60392016d834a805b60bae016d80e5805b602da01d9846a8076610c6016a80b6c059c02d901cb841c8072e1066016a80e4c1f640393090f00e4c210c03930167004f4039601ca020080b6c39cc02db0e4b00b6c1f5402db07d900b6c029c02db009f00b6c3e9402db069500b6c1a4c02db05d700b6c05b40393020100e4c20540393081700e4c05ac0393085b00e4c21bc0393007f00e4c37540393073700e4c1e94039307ab00e4c1eb40393062500e4c21e403930faf00e4c21cc039307d300e4c129403930dc500e4c3eec0393049103ca405b6013e016d8739805b61c96016d8053805b601ca016d840a805b6102e016d80b5805b61c6a016d8437805b61eea016d83d2805b60f56016d83d6805b6100e016d843c805b61f5e016d8439805b60652016d8206805b6203e016d822e805b61b8a016d8289808da02d70e4b00b5c013c02d70e7300b5c1f5402d7015500b5c3dfc02d7062700b5c1cc402d7060300b5c3bec02d7054500b5c3f4402d7073900b5c178c1d79015582b4805560aba0efa8072c208401cb08230072c20bc0405) (ReplayFast.packedGroup 3 0xbf805f8059e106a0167841f8059e107a016786ea8059e02b6016784258059e0f4a016783d58059e0f5a016783908059e10aa016784298059e10a2016787b08059e08ba016782818059e1c02016786e28059e0fde01678248811ea017f054b005fc1f0c017f0f7b005fc07e4017f0e71005fc205c017f0e51005fc2054017f07d9005fc1f44017f00bf00b3c056402cf017300b3c235402cf086300b3c245402cf072100b3c17cc02cf05f500b3c3d8402cf0e4f00b3c393402cf05e300b3c178402cf06f100b3c1bb402cf0ebd00b3c3bec02cf0ea100b3c183402cf05a500b3c1dfc0cdd00bf87bd802fe102e00bf83ec802fe0fa200bf847a802fe11a200bf80b3802fe017e02358480808d611fe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11782a38045e1f46011782af8045e0ab20117877d8045e047e011782c18045e1cbe0f20805fc029c017f00bf008bc2464022f084f008bc0564120900bf8053802fe028a00bf83ec802fe0fa200bf808b802fe026600bf87bd802fe102a00bf840b802fe03f200bf8738802fe1f4a00bf8349802fe0d2a00bf83e5802fe0bae00bf83e1802fe0a96) (ReplayFast.packedGroup 0 0x11783de8045e1ece))))
def a16 : List (Nat × Nat) := [(83,0x38019a0be05c02b815a0a904f02700c004001f00ec06201f), (95,0x38019a0be05c02b815209e04e02400c004001f00ec06201f), (114,0xe282ec08003b), (139,0x34019a0b805b82c01520a20500264124091), (153,0x70032015c0ac0480180090031), (162,0x70030015c0ac0480180080031), (170,0x19a0ad051024811a086), (181,0x7903341820bb05c02dc1600ad0548288132092), (182,0x3c819a0be05d82e01600ad054824408003b), (189,0x8f83c01700b005702a414808003881b80d805001f00bc05400e), (228,0x7f038016c09803f018003e017), (229,0x1e40e006683041760b805b82c015a0a904c82400c0010), (236,0x1ce0c705c02c01520a4), (275,0x1e40ef07383901700b005582a41480a2)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25180ea8094602320f408114c01fc04530dd30114c24b40453092f0114c140c045301d70166404c603f201318410804c61b4e013187e9804c6039a013180eb804c61f360131816680722025f07e50097c1f64025f07d10097c229c025f09030097c2074025f0b610097c04bc026307cb0098c02dc026306950098c1a34026308810098c396402630e5b0098c39c4026305470098c17cc02630f210098c1654026301f90098c1fbc02630eab0098c1dac026308210098c208c0263069b037a404be114e012f86ea804be00fe012f8481804be10ba012f83ec804be025e01318072804c61ce20131840a804c60d260131834a804c61b4e013182e6804c61102013186cd804c600ca013186e1804c6002a0131804c804c60166013180dc804c603a601318065804c6014a013187cd804c60152013183f9804c61bde0131809a804c60262022980da808a61f76022986f5808a609ca022987cc808a6121602298198808a60f3e0229818382422025f0dd50097c01fc025f08d10097c233c025f085f0097c2174025f07bd0097c1f64025f01f90097c2084025f08230097c0804025f02030097c3e74025f069f0097c1a6c025f021b0097c0864025f021d0097c0104025f06dd0097c03d4025f0b510097c2914025f0f670097c2ca4025f0a490097c1734025f0b130097c296c025f08810097c2bbc025f0a770097c366c025f0add0097c2a54025f0ac50097c2abc025f0ab30097c2aec025f0a990097c2b64025f0a7b0097c2b94025f0a5f0097c0744025f0a4d0097c028c025f00b50097c02cc025f01d70097c3d04025f07b90097c15ec025f07b50097c14fc025f020f0097c08a4025f00630097c02b4025f00150097c04bc04a30da900e6405660fca0159805f80566014e015983ec805660fa20159846c80566001e0159845680566121e0159847c8056601ca0159803f8056602b60159840a80566102e015984a2805660dd2015980ed8056602b2025180b9809460baa0251872c809461cb602518333809461cee02518332809460f86025182a3809460bf6025182f980946129a025182f1809460cae0251832c809460e3e0251838d809461d7a025182cc809461296025183fe809460e5e0251812780946129e025187e2809460f1e02518396809461d4e02518757809460d52070e8127c3804049f0dc50127c3754049f05030127c1174049f05150127c1244046d01db84338076e11b201db83e58076e016e01db808b8222a02e7094500b9c1ba402e707e500b9c003c02e700e500b9c205c02e70e5100b9c205402e708ad00b9c01fc02e708f900b9c236402e7015900b9c175402e7017300edc397c03b70e6100edc1f3403b70e4f00edc393403b701db0127c3f14049f024f0128c1d4c04a307510128c1cbc04a30715075e4093e115a024f803f8093e0fca024f80078093e01ca024f840a8093e102e024f83748093e02b2024f82ea8093e0a8e024f87288093e1b4e024f84878093e11f2024f80838093e1baa024f84328093e11ae024f84a38093e10ce024f846c8093e0fa2024f84098093e0f42024f83ce8093e1296024f84a68093e1c02024f81288093e049e032184a180c8601ea032180bb80c860ab20321877d80c860b06032182f080c860cc6032187a780c860f1a0321835481b32049f0dc50127c0104049f0f9b0127c028c049f00670127c01ac049f01ad0127c06a4049f03210127c08dc049f048b0127c1234049f013d0127c402c049f024f0192c1edc064b0021023f409461c02025186e2809461b4e025186ea80946025a025180eb80946090e02518266809460332025187dd80946046e025187cb809461b3e025182538094608c60251823080946030a025181f7809460236025180448131203b7094500edc1ba403b7090f00edc23e403b7010700edc22b403b70dd500edc01fc03b7086700edc236403b7094f00edc094403b7025300edc075c03b701db0192c0b34064b09430192c1474064b00f50192c1d4c064b01770192c1ffc064b07b9008d40b36008202cd81948028a04a701070129c375404a7007f0129c3eec04a705030129c203404a7094d0129c1ccc0f11025184a7809460a8e025183e180946121e025184338094611b2025183e88094610260251811a8094612860251807a8094602ee025182ac809461df6025182c1809460bc2025187a7809460b32025182fa809460cc60251875a809461d52025183b5813da046b0041011ac0ca4046b040d011ac059c046b00a3011ac06ac046b014f009e405ce0a8e017383e1805ce01ca0173840b805ce1ca2017384a2805ce102a01738487805ce020e0173803f805ce10ca0173846b805ce128e01738433805ce11b2017383e8805ce009e017382fd805ce0be6017383e7805ce0bc60173832b805ce0cb2017383fd805ce0e3e0173838d805ce1d7a017384a5805ce0ffa017380b9808d61022023587e2808d60efa023583cb808d60f1e02358409808d60f3a023583f9808d6129a0235811a809461286025187e1809461c8202518732809461d460598811ac3804046b0dc5011ac1f0c046b0da7011ac041c046b0dd5011ac01fc046b0041011ac028c046b014f011ac121c046b04cd011ac04f4046b047d011ac11d4046b0f97011ac102c046b0463011ac1fbc046b02d1011ac1664046b0185011ac1efc046b0da500cc405ce128a01738397805ce129601738374805ce121e0173846c805ce129e0173822e805ce02e6023583a9808d610020235828e808d6128602358020808d606520235809e808d6029e00a280b9c253c02e7072f00b9c1ff402e706e900b9c219c02e708d900b9c1fa402e7081300b9c1d2c02e707af00b9c1de402e7016700b9c250c02e706a900b9c1cb402e7060d00b9c3bec02e70e3f00b9c157c02e70e6500b9c1e040d79016780208059e0652016782068059e01460167827c813aa02b3086700acc236402b307bd00acc3d9c02b307bb00acc045c02b3088b00acc366c02b3006500acc370c02b3001500acc02cc0151) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2030128c080404a3015b0128c041c04a30dd30128c1f6404a30fa50128c1a4c04a306950128c173404a303290128c238404a308df0128c21b404a3096b0128c21bc04a308930128c207404a30d9b0128c2e1c04a30d630128c2d1c04a30b8d0128c346404a30b0b0128c2b9404a30ad90128c2aec04a30aaf0128c2a5c04a30a7b0128c297c04a30a4d0128c0d8404a30f930128c1e7c04a3096f0128c25c404a30dcf0128c380404a3025101d9c1f6c07670da701d9c24a40767032101d9c3e6c076700b3000a40d860082036184b980d8602620361820680d86059a036180b380d861252036180a780d8603ae0361840480d86027a036180e680d860f9e036183ed8197a0653007f0194c0104065301070194c374c065307a50194c1eac065307ad0194c04c4065302290194c0c940653032901b0c103406c302cd01b0c059c06c3008501b0c075c06c3080901b0c1f3c06c301cd01b0c1f6c0cbd0325803f80c9603f20325841080c9610460325810e80c9604320325810d80c9611d60325843c80c961136032585bc80c9611d20325843b80c9612f6032584c180c961302032586cd80c9616e2032586e780c961c02032586b180c96168e032585c680c961a320325858580c9615ca0325856c80c9615760325855780c96152e0325853d80c9614be0325852680c9604a2032583ed80c960642032587cd80c96016600148190c1f04064300630190c1984064305e10107409461ba6025180e68094603be) (ReplayFast.packedGroup 0 0x128c01fc04a301f90128c208404a308230128c087404a302190128c086c04a3))))
def a17 : List (Nat × Nat) := [(151,0x79038019a0c105f02e01580a904f0270122060024810007c03b01880bc05801f), (152,0xfe070033c17409e04c018009e03e01e00ec06e02f015008003e01a), (172,0xf207003341800be05c02b815209e04e018009204001f00ec06201f), (179,0x3f813c08003f81d809e03e017808003e01a), (185,0x1e40e0066830017c0bc05c02c015c0ac0548278138091038018009204001f00ec04001f), (237,0x1c00d006683001700b705802a4122060020008403e01d), (276,0x3f81f80e005b02780c004f01f00ec06c02f016808003e01d), (282,0x1fc0b7057027810007f02780f806e02f015008003e01a), (295,0x7c01fc0fa07902480f807603701780b403e01d), (296,0x1e40e407003501820be05e02e81700ae0548278138091042018009204001f00ec06202f016808003e01d), (297,0x13a08003d01e20e0066830017807f030010007c03b01780b403e01d), (358,0x11e04f01fc09e03e017808003e01a), (400,0x2aa02f81700b705902a410803600f806402e004), (402,0x3f81f80f807903901c00d405f02e81700b7054826010807e030013c09203e01d80d806202d015008003e01d), (404,0x10107903c41c80e006a033c1820be05d02e015c0a904f0270130084040018009e04901f00ec06202f016808003e01d)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d10031c1f9400c701590031c01c400c708a90031c245c00c7081d0031c2d8400c70063004cc1f2c013300b7004cc1a540133068d004cc221401330e59004cc396c01330e71004cc151c01330f21004cc1654013301f9004cc17cc013307ef004cc3aac0133076b004cc208401330823004cc1a6c0de9006384548018e1baa0063803f8018e014e0063847a8018e122e006384308018e017e006383ec8018e00c600998072802661ce20099840a802661f4a00998349802660d2a009986d3802660b9a00998442802661b36009986e18026600ca0099800a802660132011580598045603a60115824180456011e0115806580456014a0115808c80456022a012f83f8804be1bde012f80ca804be1f76012f8261804be123a012f87aa804be1ea6012f83d4804be08ba012f81938402200c708a90031c375400c7007f0031c218c00c708d50031c234c00c708610031c1ef400c707d90031c07e400c708210031c208c00c702010031c080c00c70f9d0031c1a7c00c7069b0031c086c00c702190031c087400c706dd0031c291400c700f50031c2d4400c70a490031c3d9c00c70b290031c296c00c705cd0031c2c4c00c70a770031c221400c70aef0031c2a4c00c70d9b0031c2b7400c70aa70031c2b1400c70abb0031c2aac00c70ad90031c2a5c00c70ae50031c29ec00c701d10031c297c00c70a4d0031c00e400c700a10031c02d400c700b30031c075c00c7008f0031c1ee400c701150031c15ec00c701cd0031c14fc00c70da90031c083c00c70063000a401c602b20071805f801c6014e007183ec801c6025e007180ad801c600e2013783e5804de0d2a01378738804de03f201378410804de104601378101804de0d3e013781b0804de026e01b9805b806e610b601b98451806e607fe08b2809bc215c026f0893009bc21f407fd00718053801c6017e007180ac801c6025e007180ad801c60fb2007183f4801c600e201378072804de1ce20137840a804de1f4a01378349804de0d2a013786d3804de0b9a013780dc804de11660137843d804de0f4a013783d5804de0f5a01378032804de1b860137845e804de11760137845c804de094a0137822e804de0f2a01378289804de091e01378278804de026e01b480dcc369c0373015b00dcc041c03730dd300dcc01fc0373013d00dcc237c0373086d00dcc224c03730d9b00dcc019403730dc300dcc00540373009900dcc02cc037301d300dcc023c037300cb00dcc0294037300a900dcc3eec0373002b00dcc04640373002100dcc1fc403730def00dcc00ec0373019500dcc0c34037304c300dcc37a40615013d803f804f61b4e013d86e9804f60f4a013d83d5804f60f5a013d809e806e604a201b9844c806e612fe01b986cd806e600ca01b986e1806e608ba01b9800a806e6016601b980dc80c9601520325809a806d204a30dd30128c140c04a3024f0128c074c04a308970128c366c04a300650128c370c0029013d844d804f61306013d84c0804f61b36013d8032804f61b86013d8700804f6002a013d804c804f6032a013d808c8023a00e300a70038c02fc00e301590038c04bc00e3015b0038c041c00e307d90038c1f4400e301f90038c208400e308230038c080400e302030038c3e7400e3069f0038c1a6c00e3021b0038c086400e3021d0038c010400e306dd0038c291400e30071009ec2284027b0859009ec22d4027b085b009ec228c027b08b3009ec2924027b081d009ec1474027b03ff009ec2974027b0b61009ec29ec027b0b51009ec2a5c027b0b29009ec2abc027b0b13009ec2aec027b0aef009ec2b64027b0add009ec2b94027b0ac5009ec2c2c027b01d1009ec2acc027b0d19009ec2a7c027b0b8d009ec2a04027b0b47009ec0414027b0a61009ec358c027b0a4d009ec2dc4027b00a1009ec053c027b04f9009ec04f404a307cf0128c0944064b0e590192c1a24064b05f90192c1d4c064b07150192c1cbc1d79025183ec809461f4a02518349809460f4a025183d58094616f20251845d80946094a04ec8038c02fc00e301f90038c080c00e306dd0038c208400e308230038c087400e302190038c086c00e3069b0038c1a7c00e30f9d0038c080400e300a70038c056400e3012f0038c056c00e301070038c374c00e307d90038c01fc00e302510038c394c00e30e590038c39f400e303610038c0ca400e306890038c01c4064b08e10192c237c064b086d0192c25ac064b086f0192c224c064b09710192c2074064b0b870192c358c064b0b470192c2e34064b0d190192c2c2c064b0ae50192c2b64064b0abb0192c2abc064b0a970192c29ec064b0a5f0192c2934064b02290192c25cc064b0fcb0192c3f0c064b07930192c2034064b0fcd0192c040c064b03210494408a600fe022986e9808a6059a022980eb8140a00e301f90038c208400e308230038c1a6c00e3069f0038c3e7400e3015b0038c1f6400e302290038c204400e307430038c1d4c00e307510038c1cbc00e307fb0038c1c5400e3071f0038c3af400e30e110038c391c00e3087d0038c239c00e308e50038c3f0c00e30fd10038c366c00e30dcf0038c0b6400e30e010038c1e4400e307b50038c202400e300710192c120c08f10229803f808a60082022980ad808a6020e022986e9808a602620229811480c96064a03b3820680ece059a03b3805980ece029e03b380eb80ece027a03b3828180ece039a03b383e780ece113203b386d480ece1b5e03b3833080ece0f8200148192c1f64064b08eb0192c0c940767051d01d9c1c7c0ea1032983ec80ca6017e032980ac80ca603f20329810180ca610420329841180ca60d3e0329805380ca6025e032987ce80ca60d360329812880ca606c20329836e80ca60402032980ad80ca60f7a0329834680ca610260329819480ece11c203b3843780ece01ea0f6681b0c396c06c30e5901b0c1b7406c307bd01b0c1f4406c3054701b0c173406c30fa301b0c15dc06c305fb01b0c3c8406c3055901b0c15cc06c30e4701b0c38dc1df5) (ReplayFast.packedGroup 3 0x7ef008ac1564022b0073008ac15ec022b00b3008ac1eec0151009983ec80266040200998101802661f3a009987bd802660dba0099846d8026611f6009980ad8026612aa0099828e802660132011583a9804560ea201158397804560e2a0ebc804cc1e94013307ab004cc256c0133022904ac401c60fb2007183e8801c611b20071849e801c610ce00718456801c6121e0071847c801c61ef600718372801c60a92007180ad801c6102e007180fc801c6128a00718728801c603b600718390801c60be6007182fa801c61cb200718727801c61c9a007182f0801c60bc60071877d801c61d7a007182ac801c60e5e00718306801c602ee007183aa801c61c5a00718766819ba00c700bf0031c1f6400c7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7b9009ac15ec026b07bb009ac03d4026b00a9009ac3934026b01bd009ac17ec026b07cf00da404be00ca012f86e1804be016a012f80dd804be0152012f809a806d2022b0065008ac370c022b0549008ac1b94022b07bd008ac1f44022b080b008ac1c8c022b05f3008ac17d4022b0e61008ac3934022b05e1008ac1964022b076f008ac3bec022b) (ReplayFast.packedGroup 1 0x26b0065009ac370c026b0d9b009ac2344026b085f009ac1ef4026b07d9009ac1f44026b090b009ac1174026b0167009ac23fc026b012f009ac023c026b))))
def a18 : List (Nat × Nat) := [(49,0x79038019a0be05c02b815209e04e018009204001f00ec06201f), (56,0xf207003341800be05c02b81580a904f0270122060024010006201f), (76,0x7141e40e006683041580a904f02440c004802000f8076031017808003e01d), (138,0x3e419a0c905c02dc1600a9051027813009204880f806e02000f8068032014), (151,0x8e82780ec03e01b80c806202f010007c034019), (154,0xfe07003401700ac054827813809104402000f206001f00f006e03201880bc05802000f8074034019), (158,0x2020f1070030413c09c04c018009203e01d80dc06202f016808003e01d), (276,0x2780fe07d02780f807602f016808003e01d), (432,0x19e0cd06082f41700b00548264122084)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x821001ec208c007b0201001ec080c007b0f9d001ec3dec007b00e5001ec1a7c007b069b001ec3f2c007b0911001ec00f400e300f50038c3f0c00e3021b0038c086400e3021d0038c1ef400e306dd0038c3d9c00e30a450038c1f2c00e305cd0038c292400e30a5b0038c29dc00e30a930038c2a9c00e30abb0038c2b6400e30ae50038c2c2c00e30d190038c2e3400e300430038c23d400e300630038c1a2400e307910038c3d3400e307650038c1d8c00e30ea10038c1dec1d79006384428018e12320063848b8018e103a0063848f8018e121e006383ec8018e1f4a006383498018e1f26006387a98018e0f4a0063848d8018e122a0063816c8018e0772006386e78018e0246006381338018e07f60063807d8018e094204228021c1b74008707d50021c392c008705650021c3dfc008707310021c1abc00870ebd0021c07640da9001183ec80046014e0011805f800460f7a001180088010e1d760043874f8010e1d36004384a48010e116e0043848c8010e120a004380ad8010e12da004383748010e0086006383e58018e016e0063834a8018e1ece0063844a8018e1cb20063872d8018e1e420063808b8018e047e006383e08162a0087015b0021c25b4008701070021c22dc00870dd50021c01fc008709490021c1f64008700430031c205400c708170031c07e400c70e710031c3fec00c706950031c173400c708950031c04f400e5004384a48010e067a0043874f8010e1d76004384108010e1046004381008010e0406004380728010e0d3e004381ff8010e0b9a0043809882292002300bf0008c1ef4002300a70008c1f64002300630008c01c4002300990008c2184002308d30008c2354002309110008c22a4002308630008c245c002308f50008c3dec002306e50008c15240023007f0008c3754002308150008c205c002301f90008c369c00230e710008c1a4c002306950008c1f2c002305cd0008c221400230d9b0008c370c002300650008c04540023091b0008c04d4002309150008c048c002300110021c3d4c00870e010021c04dc0087057b0021c1eec008700a90021c02d4008701990021c0464011d00118032800461b86001186cd800461b4e001186ea8004600fe001183de800460fa20011822e8004600860011805a800460166001180de80046011e0011803a80046036a00118015800460042001186cb80046003200108021c019400870dc30021c366c00870da70021c37540087007f0021c1ef400870f9b0021c0294008700a90021c0c8c008703270021c1eec0087057b0021c1ee40087055f0021c1564008701370021c3d0400870efb0021c36e400870e050021c04ac008707b30021c0a040087011b0021c042c0085013583e8804d60f4a013583d5804d60e420135848f804d6123a013582f9804d60bea0135822e804d61c02013583e6804d60f9e013580e0806d2013300a7004cc02fc01330063004cc01c4013307d9004cc04d40133009900e9c1f2c03a700b700e9c1a5403a70e7100e9c07e403a7082100e9c208c03a7020300e9c3dec03a7069f00e9c0d841119013583de804d60fb2013583e8804d610b601358451804d6114e01358457804d602b6013587bd804d60dca013582a4804d611660135840b804d603f201358390804d61ca201358738804d60be6013582fa804d61c9e01358726804d60bc2013582f1804d61df60135875e804d60ab201358397804d60c1a013582bd804d60eaa01358716804d61d9a066e804cc029c013300bf004cc018c01330071004cc1ef4013307d9004cc01fc01330dd5004cc0264026b0815009ac205c026b01f9009ac369c026b0e71009ac3e94026b0693009ac1a54026b05cd009ac04d403a7010700e9c056c03a7015900e9c366c03a70dc300e9c019403a7007300e9c238403a7095500e9c21bc03a706e500e9c152403a7011500e9c25bc03a701d30128c1e7c04a309710128c380404a301370128c15ec04a307bb0128c02a404a300b50128c066404a3011900474074e10de01d384708074e00ca01d386e18074e1b3601d383de8074e0fb201d383e88074e12e601d3811a8074e08ba01d384b48074e025e01d380478074e0f7201d382bd8074e0f7601d3807a8074e015201d387268074e037a01d382fd8074e0f9e01b48039c019400e70dc30039c366c00e701070039c369c00e70dd50039c01fc00e707d90039c1fa400e706e90039c1e9400e707ab0039c1eb400e701b90039c074c00e700b50039c02cc00e701d70039c032c00e700730128c140c04a30fbb0128c1fc404a30de50128c21d404a309770128c25fc04a30f8f0128c0c2c04a302cf018a4074e00ca01d386e18074e1b3601d380838074e1b4e01d386ea8074e00fe01d383de8074e0fb201d380528074e015201d383dd8074e037601d382818074e1f7601d384ac8074e09ca01d382a48074e025e01d382bd8074e0f72008e80ddc366c037707bd00ddc0754037701d300ddc023c0377007500ddc1ee4037707b502bd406e60dd201b983de806e60fa201b98475806e610f201b984ad806e6130601b984c0806e60a9201b98390806e61c0201b982f9806e6026e01b983e6806e60af601b980cc806e60f7600a880acc1ef402b307d100acc223402b3085700acc224c02b3087d00acc1b9402b3054900acc1c8402b307a500acc17cc02b305f500acc226c02b30e4d00acc178402b3023500acc3bec02b3089100acc156402b3056f02bd404d60f7a013583ec804d60fa2013583f4804d610ba01358481804d610be01358468804d611f601358440804d60dca013582a4804d61b36013586e1804d600ca0135808a804d6120e0135809a805660f3e01598484805661c020159809b805660af6015983dd805661f22015980548056606020159818380566016a01598059805660332015980478056600e60159803a805661b2a015981678056604fe0159813e80566005a015986c880042026f07b9009bc157c026f0559009bc3d04026f0efb009bc065c026f05e1009bc1f341fa1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8430039c02e400e7090f0039c00c400e701f10039c01fc00e70073004cc23e401330437004cc041c01330027004cc004c01330051004cc3ecc0133014b004cc06a4028500738421801ce10ce007384a4801ce11b20073804f801ce04e200738038801ce111600738005801ce00ca00738024801ce016200a88038c39cc00e30e4b0038c1f5400e3004f0038c055400e3061d0038c189c00e307310038c1ce400e306030038c3af400e30efb0038c178c00e3054507e8400f6121e003d80f8800f61292003d87bd800f602e2003d8019824f2002307d90008c0044007b01f1001ec07cc007b01ed001ec2184007b08d3001ec2354007b090f001ec2464007b0863001ec247c007b0815001ec2434007b) (ReplayFast.packedGroup 2 0x9984568026610ce009984a48026611b2009983e8802660faa00998725802661ce600998038802661116009986cd802661b86009980328026601520099805a802660166009980478026600ea009983dc802660f6a0099830e802660be600998398802660e720099838c83af200e7))))
def a19 : List (Nat × Nat) := [(8,0xe006682f81700ae054827813806002000ec06201f), (30,0x7141c00cd06002f81700ae0548278138090030010007601f), (33,0x3c81dc0e406f033c19a0c506082e01600ad054828812208e), (49,0x38183901c00be05e02e015c09e04e02600fc064030013c09204001880b805a020), (56,0x3c819a0bb05c02dc1600ad0548288132092), (57,0x38019a0c005d82e016e0b005702a413c090030012408003b01b80c003e01d), (76,0xe006683241800bb05c02dc1600ad054827813806002000f8078037010007c03400e), (154,0x8083c41c00c906082e01600ae05482200f206001f00f007003701900b802c014), (155,0x19a0b805b82c01520a2049024411a08803a00f00700320100074034014), (172,0x80838019a0c105c02dc1600ae054827813009104001c00c004801f00dc05e02a010007c034018), (220,0xfe07e03e01e20e006682e016e0b0054827812207e030012007c03c01c00c804001f00e806802c014), (221,0x2760d0058027013009104700f007002000e8068032016)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8170039c07e400e70073003ac22b400eb0843003ac02e400eb090f003ac00c400eb01f1003ac375400eb007f003ac392c00eb0643003ac251400eb011b003ac222c00eb0d9b003ac370c00eb0065003ac3e4400eb00a9003ac02d400eb00b3003ac053c00eb01d7003ac10b400eb0487003ac133400eb0f41003ac3ec400eb00750091c1ee40247001d0091c008c024707b50091c04c40245011b80088046e007a011b840a8046e102e011b80fc8046e00e6011b83218046e128a011b87398046e1c96011b83ea8046e0016011b849e8046e115a011b84218046e0172011b82e98046e121e011b80188046e03e2011b86ea8046e00fe011b84a48046e11b2011b83e88046e0a96011b808d804f60152013d805a804f60162013d80a7804f6027a01d383dc8074e02b601d3808c8074e0c3e01d383e98074e0c0a01d380a18074e1d7a01d383e78074e0e3a05f680adc1f4402b7071900adc178c0bed012384a28048e115a012386ea8048e121e012384328048e11ae012384a38048e0fa2012380a18048e0282012387dd8048e0f9e012380738048e0342012380d58048e07fa012382028048e101a012387c78048e0bee012382348048e0246015b82578056e0ff6015b83918056e082e015b82618056e08fa094a809ec152c027b07c3009ec392c027b0843009ec22b4027b0867009ec2524027b08d9009ec1f44027b07e9009ec012c027b008f009ec022c027b07eb009ec09b4027b07bf009ec1fc4027b0943009ec1654027b059d009ec3aac027b06f1009ec160c027b0657009ec3a84027b0155009ec17dc027b06a7009ec1a940d81011b80058046e127a011b82a58046e0f86011b80088046e007a011b840a8046e102e011b80fc8046e00e6011b83218046e128a011b87398046e1c96011b83ea8046e115a011b84218046e0172011b82e98046e121e011b80188046e03e2011b86ea8046e00fe011b84338046e1292011b846c8046e0fd2011b83e08046e0236013d82ce804f61e96013d8085804f60fd6013d8136804f61c82013d8376804f60232013d84a1804f61d42013d8353804f6027a015b83dc8056e0c3e015b835f8056e0c0a015b834c83af2027b07c3009ec1f04027b059d009ec1efc027b07d5009ec029c027b008f009ec1f4c027b00b5009ec0534027b061f009ec028c027b1003009ec0554027b07f3009ec2004027b06a103694002e007a000b840b8002e102a000b84568002e1086000b805c8002e121e000b80188002e03e2000b803f8002e0022000b8005804f611f2013d821b804f6020e013d8013804f60026013d87d9804f600a2013d80d4804f6029601428005c00440017003d0005c2054001708170005c07e4001700730005c22b4001708430005c02e40017090f0005c00c4001701f10005c01fc001706430005c2514001702710005c04f40017088b0005c002c02b7006500adc012402b700b10054404f61086013d8008804f6007a013d840a804f6102e013d80fc804f600e6013d8321804f6128a013d8138804f61ce6013d8725804f60fca013d8728804f6115a013d805c804f60ba6013d8487804f60062013d80f8804f61baa013d803f804f610ca013d846b804f6128e013d83e8804f60f86013d808d804f60152013d805a804f60162013d80a7804f603ae013d8216804f6099a013d8024804f60096013d83da804f61b26013d8002804f60f72013d800e804f60262013d80a1804f60f9e013d82fb804f6027a015b83df8056e1cca015b82ca8056e0b3a015b83f78056e1d56015b83b48056e1d4606f4809ec07c4027b0dd5009ec01fc027b01230065404c61ce601318725804c60faa01318432804c611ae013184a3804c612920131846c804c60fa2013183e9804c6038a01318088804c60c3e013183ff804c60e760131808c804c6129a013183fc804c60bc6013181a5804c60bee01318703804c60e2e01318264804c60a4e094a8091c11a402470dd50091c1f44024701430091c050402470fbb0091c1f3c024700e90091c0ff4024704050091c203402470f8f0091c17dc0247034b0091c12bc024707fb0091c0fa4024704c1020c4046e0022011b801e8046e102a011b840b8046e03f2011b80398046e0c86011b84a28046e1ce6011b87258046e0faa011b87288046e115a011b84218046e0172011b84878046e0062011b80f88046e00fe011b84338046e1292011b846c8046e0f82011b808d8048e0f6a012382a28048e0a82012382f68048e0092012380aa8048e1df6012383318048e0162012380a58048e0c06012388018048e0c3e012382028048e0232012383b18253a0237003d008dc205c02370815008dc06a4023707c1008dc1f0c023701f9008dc39cc02370e4b008dc1f54023708ad008dc210c023700b9008dc174c0237090f008dc00c4023701f1008dc37540237007f008dc2524023708d9008dc00440237059d008dc1efc023700bf008dc1ee40237010b008dc04640237061f008dc1f4c02370143008dc02640237014f0051404660e620119839c83af2021701f90085c205c02170e510085c1f44021705e30085c17dc02170ec10331402fe009600bf804b83d02013307c1004cc1f0c0133059d004cc398c013307bf004cc06a40133006b004cc019c013308ad004cc02e40133090f004cc00c4013301f1004cc37540133007f004cc2194013308d7004cc251c01330143004cc029c0133014d004cc07740133001d004cc008c013300cb004cc3eec013307f1004cc37bc0133080d004cc09ec01330307004cc25340133073b03c1401ce115a00738421801ce0172007382e9801ce121e00738018801ce03e2007386ea801ce00fe0073803980266127a0099804c802fe11f200bf8083802fe004e00bf805b802fe015200bf8032802fe111600bf82a58029a016f00b5005bc04b4016f008f005bc36dc024100a783e18029e0f8200a780d48029e0b3a00a780a18029e0f7e00a780a683d02013f07c3004fc1f44013f05f3004fc17d4013f0e5f004fc195c0b39) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x41001ec0394007b0f7b001ec208c007b0821001ec002c007b063f001ec39e4007b0695001ec1f2c007b0693001ec204c007b0e4b001ec1f54007b0011001ec0864007b021d001ec00cc007b0805001ec3b4c007b0ed9001ec21c4007b08e3001ec22dc007b084f001ec3994007b0255001ec3754007b0269001ec1efc007b096d001ec02fc007b0737001ec1ee41efd000b80088002e115a000b84878002e1086000b803f8002e1baa000b80f88002e0062000b805c8002e0ba6000b801e8002e102a000b840b8002e00160065849e8019600e60065847c80196020e0065801380196016e006580548019600ca00758445801d60a9600a68039c002c00e7093d0039c004400e7003d0039c205400e7) (ReplayFast.packedGroup 2 0x65810080196008200658072801961ef600658005801960c7e0065873c801960d2a006583e5801961c96006583ea801960022006583e8801960be6006582fd801960ff600658723801960f9e0065876280196007a0065881680196115e0065808c801961baa00658312801960fa6006580a18019603ba01cc801ec0804007b))))
def a20 : List (Nat × Nat) := [(5,0x1c00cd06002f81700ae0548278138090030010007601f), (30,0xe2838019a0be05c02b815a0a904f0270120068030012408003e01d80bc03e01a), (50,0xe2838019a0be05c02b815a0a904f0270120088030010007c03b01900bc03e01a), (76,0x1c00cd06002f01700b705702b414009c04c82200c005f02000ec06e030015007c02e011), (79,0xe805c02dc1600a90500264110037), (91,0x47c15809c01e00c005a02a010007403400c), (95,0x2400a003c018008003a01a00a004401c00c), (133,0xe2039c17c0b8054829012c088), (140,0x1e40ed073033415a0a2), (173,0x39c1920b805b82a4148088)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x698409801a6102a006986d3801a603f20069840b801a6114e0069841e801a610ba00698481801a6119e006986ea801a6006200698025801a6003a00698011801a600a200698088801a600d2008d80a780236037a008d824380236099a008d809f80236011a009784838025e1b8a009780408025e036a009782318025e08ba009782308025e1216009783d28025e0f3e009784808025e0e52009784848025e0fee009787008025e1f2e0097807d8025e05a201848040c2054010309070040c3714010308170040c019c010301ad0045401a61026006983fd801a600a200698088801a6114e006986ea801a600fe00698467801a612060069842e801a61b4e006983e8801a6015200698051801a600ce006980d1801a600d6006980d6801a60fe600698040801a6027e00698400801a6011a00698045801a6090a00698271801a600d2009786dd8025e2016009787cb8025e0646009784848025e1f92090a8034c229c00d30dd50034c01a40195008d838f802360f46008d848080236080a090a8045c233c011709030045c2174011708130045c241c0117047d0045c380401170e030045c24240117034b0045c1eac011704010480401a6119e00698481801a610ba006983fd801a61bde006980348022e04f6008b81838022e1bd2008b84848022e091a008b83d58022e0f52008b806a8022e0fee07288040c229c010307fb0040c1f0c010308130040c05340103048b0040c01a40103008d0040c1efc010305990040c1fbc0103076b0040c3ca4120d00698467801a612060069842e801a61026006986f7801a604f600698183801a61bca00698484801a61e52006983d48241a00a308a70028c375400a3007f0028c233c00a309030028c217400a301430028c053400a3014f0028c077400a3048b0028c02a400a300a30028c3eec00a300670028c068c00a3006b0028c06b400a3080d0028c37c400a3027b0028c402c00a300cb0028c1fc400a303070028c379400a309090028c3ca400a30f8904834012e0062004b86ea8012e00fe004b80098012e012e004b80588012e0296004b87a08012e0116004b80548012e0146004b80a18012e1b3a004b86cf8012e1bde004b80338012e00d6004b8087809ea002700510009c004c00950033801e800ce001600338008800ce040200338101800ce1ef600338072800ce006600698020801a600ca0069803480206116e0081842780206120a008186ea8020601720081813480206020e01008032c010400cb08fb0032c211400cb08af0032c374c00cb01070032c009c00cb00b90032c01fc00cb01010032c02dc00cb024d0051400f60016003d83ea800f61c96003d831f800f61cf2003d834a800f60f96003d82eb800f6007a006580f88019603e6006580f68019611aa0065848c8019610c60065848f80196102a0065848680196104200658411801960406006587ce80196009e0065834f801960d36006587e58019602aa0065877d801961f86006587bf801960c4e0065835580196023200658359801961c5e006580ec81b52007b000b001ec18fc007b0e79001ec1a54007b07cb001ec175c007b003d0032c235400cb09190032c218c00cb00330032c205c00cb007100fc400ce1232003387bd800ce01ca0033801982442007b000b001ec18fc007b0e79001ec1a54007b07cb001ec175c007b0e4b001ec1f54007b0011001ec0194007b004f001ec00f4010307b50040c1514010305910040c152c010300730040c0204016701f90059c3dd4016701cb0059c00c4016700b3005ac383c016b0e11005ac3924016b0fbd005ac15b40c4900b3873c802ce0c7e00b38725802ce0faa00b383e8802ce02d600b38059802d60bf200b583e7802d60bc600b5808c802d61efe00b58312802d60f7200b583e9802d600a200b580a58050a01670ebf0059c3eac014d008187258020600160081873c802060c7e0081834a802060f96008182eb80206007a008182c88020600e6008182a5802060b1e0081803280206009e008183e88020610420081810080206040600818072802061fa6008180198020611b600818040802ce0bc600b382fc802ce1d82065a801ec002c007b063f001ec39e4007b0695001ec1f2c007b05d7001ec392c007b0065001ec013c007b07d5001ec1f44007b05f3001ec17ec007b0e47001ec3b14007b003d0059c020401670f7b0059c1c74016701f90059c029c01670e9f0059c0474016701550059c180c0c4d00a783ea8029e023200a7875e8029e0c0a06248040c1f540103102d0040c21a4010301190040c05541efd003d8725800f60016003d831f800f60fa2003d82fd800f61c8e003d82f9800f60ff6003d873c800f60d2a003d83e5800f60bae003d8032800f6009e003d8349800f60faa003d83f2800f6007a0081840a8020603f20081832b8020600ea008180aa8020600e200818313802060c06011c803ac1f0c00eb0e35003ac3ea400eb076b02cc400f60016003d831f800f61cf2003d834a800f60f96003d82eb800f60d26003d8008800f6014e003d803f800f200cb000b0032c18fc00cb0e790032c1a5400cb07cb0032c175c00cb06930032c392c00cb00110032c205c00cb0f7b0032c039400cb0065003ac164400eb00750040c01cc01030da70040c02041245006580088019600160065831f801961cf200658349801960d2a006583e5801960bae0065840b80196014e0065803f801961ef600658725801960fa2006582f98019600ca00b383fd802ce1b4e00b3801e8248a014f00e50053c3dec014f08b70053c0204115d0075840b801d6104200758411801d60d3600758072801d61ef6007587ce801d60402007583e5801d60bae00758409801d61cf200758725801d60faa007582a0801d60b2200758039801d6010200758434801d6115e0075846d801d602aa0075832a801d61baa007587bf801d61cca007583ff801d60e6e0075839d801d6100e007584aa801d612b2007583ab801d62066007583d18256a00e70ed30039c3b641cc9) (ReplayFast.packedGroup 3 0x838041802d6013600b58059802d6117a00b5805a802e6117200b986e2802e608ba01b4805ac1fec016b00b3005ac22f4016b0813005ac1ea4016b071f005ac22ec016b08b3005ac09c41ebd00b38409802ce0f4a00b383cf802ce116600b3845d802ce04e200b381f681062013708b5004dc2164013708a1004dc122c013704fb004dc204c0137009b0059c019c016701a30059c01ac016701ad0059c09ec01670f2b0059c0234016707a3045e4025e116a0097842c8025e1142009784098025e0152009780518025e1f76009780338025e0346009780358025e035a009786f88025e04f6009780468025e0f52009783d18025e117600978252822f2011b08b90046c381408f9006983fd801a60fca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb980d6802e61be200b9805a802e6004200b98015802e6201600b9813d802e6019600b98183802e61bca00b98429802e61e5200b983d482142016b0f41005ac36dc0241008382458020e03ba008380df8020e0866008380a58020e029e008380838020e1ba6008383fd8020e1b4e008380098020e004a008380138020e003e0083804b8020e038e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8380a78020e02a6008380ee8020e091600838041802e6106e00b9841a802e6109a00b98418802e600fe00b98054802e6014600b987dd802e600ce00b980d1802e600d6) (ReplayFast.packedGroup 0 0x8380838020e1ba6008383fd8020e1026008380a18020e029a))))))
def a21 : List (Nat × Nat) := [(9,0x880240092030010004401c00c), (25,0x7141c00cd05f02e015c0a904f027012006002000f807601f), (30,0x1c00cd05f02e015c0ad0548278138090030010007601f), (37,0x2b813c09c04801c809203e01d80dc06002f013008804001f00e804802200c), (40,0x3801820b705702b013c09c04001a00c003e01d80dc06002f01600a804c02000f8038014004), (50,0x70033c1900ba0560278138090030013c09003e01d80c005e01f), (52,0xe204041d20e6070030417c0b805702b01520a404f027013209604802200c004901f00ec06002f016009804001f), (57,0xf305e02e0148094), (58,0x8083a41900b804c8258126088), (64,0x1c40bc04041f00e006082b00de06a034018005e02c00f805c014004), (65,0x8083a41c00c105d82dc15c0ac0548278138090030012407c03b01b80c005e02d013008003e00e), (69,0x17808083e01c00c105601d80de06a034018007002f016002800c004), (70,0x5e01f00e004e02000ec068030015407001c), (75,0x5e027411e08083801820b704f02700d006001f00f0076037015008003e01c00d0038014004), (77,0x25e101070030416e09c03d01a00c005a01f00dc03e01c00d805c014004), (83,0x1e40e607203341780bb05802b41480a2), (89,0x17008083fc1c00c104e01a00c004901800b4038011), (90,0x4b02380ac01e00c005a02a010007403400c)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d380478074e10a601d380158074e0f5601d380988074e109601d380358074e059601d381dc8074e036a01d3824783ca200eb0851003ac371400eb007f003ac20c400eb084d003ac20dc00eb0813003ac369c00eb0237003ac123c00eb0491003ac123400eb01b5003ac3eec00eb0d9d003ac367c00eb006b003ac09ec00eb04a9003ac12b400eb0853003ac1e7c10a9006983f2801a60bae0069840b801a603f200698728801a61ce20069840a801a6009e00698034801d60f6a007582a2801d60b1e007582c8801d61cca00758403801d603a6007583e7801d60bde0075803a80756114e01d5841e8075600fe01d586ea80756006201d5804e807560f4601d583d680756121601d584808075604e201d5820280756009201d580a5804fa013b083d004ec00c4013b0813004ec241c013b0dc5004ec06fc013b01c5004ec027403ab023700eac06b403ab045d00eac02a403ab090b00eac02c403ab07a500eac012403ab0271048040276107a009d8409802760902009d82458027609c6009d802480276027e009d83f58027604e2009d8400802761202009d83d5802760eaa009d8484802760ffe04c8803ac1ed400eb0107003ac01d4013b0031004ec027403ab01cd00a14074e100e01d3840b8074e03f201d387288074e0fa201d382fc8074e0cc601d383fd8074e1d7e01d383b38074e1d8201d383948074e0f4a01d383d58074e09ee01d3874a81d5a039b081300e6c052c039b048b00e6c0124039b027100e6c22cc039b07ad00e6c1e94039b07ab00e6c22e4039b08bd00e6c22ec039b0dc503ca402760062009d8083802761ba6009d803f80276004e009d87d9802760172009d80d48050a00eb0107003ac374c00eb0807003ac1f9400eb0813003ac369c00eb07d1003ac20e400eb0835003ac213400eb0833003ac01fc00eb081d003ac3bec00eb0b61003ac01d4013b05f9004ec1f3c013b05e3004ec1964013b01bd004ec2144013b0dc5004ec06fc013b009d00e6c3674039b002b00e6c368c039b019d0090406fe1b8a01bf80a1806fe029e01bf8245806fe015201bf80d6808da013b01bd004ec2144013b0b4d004ec20cc013b0831004ec20dc013b0839004ec0104013b003b004ec2124013b020f004ec2944013b0a67004ec2a04013b0a9f004ec2acc013b0ac5004ec2b74013b0aef004ec2c1c013b009d00dfc118c037f046100dfc2d14037f0b2900dfc2c24037f0e9500dfc3a64037f0b1300dfc3784165901bd86e9806f6102601bd83d4806f60f4601bd83d6806f610a601bd842a806f6109601bd8281806f6094a01bd81f6806f609a604c8804ec01fc013b0107004ec374c013b0813004ec369c013b0851004ec3714013b0237004ec122c013b048f004ec1244013b04e3004ec3cd4013b01b5004ec3eec013b0801004ec01ac013b080d004ec0274037b050300dec1014037b085300dec1eac1095009d84098027610aa009d83cf802760f1e009d8429802760e12009d8383802761f2e009d859982c2200eb0839003ac201c00eb0813003ac394400eb07fb003ac17bc00eb0ebf003ac1d9c00eb0663003ac214400eb0809003ac3b0400eb0dc5003ac046c00eb0ebd003ac1ca400eb0491003ac1ff400eb072f003ac1ab400eb060d003ac1d2c00eb0fbb003ac20340e59006983f2801a603f20069840b801a6102a006983e8801a60be6006982fd801a60f9e00698762801a60cb20069832b801a600ea00698034802761ba6009d8083802760106009d802080276006e009d8018802760076009d842480276106a009d8091802760056009d804e806f6037a01bf80df807360f5201cd838f807360f4601cd842980736109601cd842a807360a0601cd82028073603ba0f3480dfc20c4037f084d00dfc20dc037f010700dfc374c037f07fb00dfc204c037f085100dfc1174037f046100dfc2154037f07a500dfc1e7c037f072900dfc212c037f085300dfc1fdc037f03ed00dfc0d2c037f03fd00dfc129c037f0ef1079a406f61ba601bd8409806f6037a01bf83d4806fe0e3e01bf83d1806fe10a601bf8425806fe10aa01bf8281806fe094a01bf8202806fe0a0204f080dec01fc037b07fb00dec204c037b0da700dec2144037b0dc500dec06d4037b01bf00dec06f4039b048f00e6c3e541e51009d8018802760082009d8424802760076009d801b802761ba6009d80d18027600d6009d80d680276013a01cd80df807360f5201cd838f807360f4601cd842980736109601cd842a807360a0601cd8252807360a020ff080dfc01fc037f010700dfc374c037f07fb00dfc204c037f085100dfc04c4037f011b00dfc122c037f049100dfc138c037f0f3500dfc3eec037f080d00dfc37fc037f01bf00e6c140c039b040500e6c214c039b07ab0425406fe020e01bf879a806fe100201bf8418806fe109a01bf841b806fe1ba601bf83fd806fe102601bf842a806fe0f4a01bf83cf806fe0f1e01bf8394806fe109601bf8429806fe1f8601bf83fb806fe1f8e01bf87cb806fe0fda01848098c20c40263084d0098c20dc02630e010098c3814026308530098c09ec026307ab0098c1e7c0263084b0098c2154026304ad0098c101402630fbb0098c07741e690123841a8048e00fe012380838048e1ba6012383fd8048e1026012380fc8048e102a0123805b8048e01720123879a8048e011e012380808048e0246013187ac804c6026201bf809e806fe0e3e01bf83d1806fe109601bf820282152027b0851009ec37140235013183f9804c6100201318418804c6109a0131841b804c609d2013186f5804c610aa013187e4804c60f1e01318429804c6101a013187f9804c603aa0fba8091c01fc024708310091c2134024708370091c1fec024708130091c205c024708150091c068c0247006b0091c06b40247011b0091c1ea40247071f0091c1e8c024708530091c212c02470ff5042a4046e08fa08508080c121402030489005a4023e1b76008f86dc8023e011e01018095804820173014d005cc054c0169) (ReplayFast.packedGroup 3 0x14d00e9c054c03a701dd00e9c214c03a700cb00e9c047c03a70fbb00e9c1fc403a707ff00e9c20340f05012b841a804ae03aa012b8428804ae1b8a012b803f804ae1062012b8426804ae106e012b8083804ae1ba6012b8409804ae1b4e012b801b804ae0076012b80e9804ae08ba012b8231804ae10aa012b83d2804ae0f3e012b8425804ae10a6012b81f6804ae1c02012b808f804ae025601ed8267807b6033a01ed87f9807b6011204c480eac041c03ab0dd300eac1ea403ab07a300eac1eb403ab085300eac215403ab084b00eac140c03ab040500eac07741e6901d3801d8074e006e01d3841a8074e00fe01d380838074e1ba601d384098074e1b4e01d384288074e1b8a01d3803a8074e1c02))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1ed841a807b6106e01ed86e9807b6102601ed8700807b61c0601ed8047807b610a601ed8015807b60f5601ed83cf807b6069601ed8425807b610aa01ed81f3807b6095601ed81dc807b609e201ed82888108203a7083500e9c01fc03a7010700e9c374c03a7081300e9c075403a7085100e9c04ac03a701bf00e9c050c03a70dbb00e9c380403a7) (ReplayFast.packedGroup 0 0x1ed8418807b6109a))))
def a22 : List (Nat × Nat) := [(52,0x1c408083c81c00cd06082f81700b005702b01520a40508278138090030012407c03b01800bc04001f), (58,0x10107c038018209003b01d00c004901f00f0076037015009804801f00e8040014006), (71,0x2b013807501e00c005a02a010007403400c), (78,0x4041f00e807003041760b705802b815809e04801d00c004901f00f007603701800bc058026010007c034008), (92,0x25e0ac01e00c005a02a010007403400c), (128,0x2f20ac01e00c005a02a010007403400c), (141,0x5e01f00e004802000ec0740340180070010), (145,0xe204041ec0e9070030417c0ac054827012006001f00ec06002f016809804001f0080030014006), (149,0x8083801820ac04e02400c004901f00ec06e03001780b404c024010007c02000f), (152,0x80838018209003c81d40c005601f00f007603001780a804c01a008002800c004), (158,0x5e01f00e004802000ec074034018006e010), (222,0x2020f9070030412007403000f807602f016807c03a010), (223,0x1f00b7057027810007903a012407c03701800bc054026010007c03400e), (230,0x4bc2020e0060827012006002480dc06002000e004401c008), (233,0x8083d01c00c105e02dc15c0ac04f027012006002480f807603701800bc05a026012008003e010), (234,0x4041f20e006082400c003e01d80c005e02d013007c03a010), (246,0x4041c00c1056027012007903b01d40dc066030012407c03b01800b405402000d0040014006)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xda7000fc1f04003f006b000fc1664003f0021000fc1bc4003f06ed000fc214c003f0783000fc1bdc1d41001d801880076108a001d82a5800760082001d8424800760dae001d841880076106e001d841c800760076001d801b800760f76001d8083800761026001d840b80076102a001d83e8800760fd2001d80ad800760be6001d82fd800760ff6001d838e800760e42001d83e7800760cb2001d832b800761d7a001d8425800760246001d8354800760056001d813b8007604ea001d800e8007e1e6a001f82198106a003b0833000ec2124003b07c3000ec2004003b0405000ec1b34003b06cf000ec2154003b0fc3000ec1a8c003b0e4102cc400160bae000584098001603f20005840b80016102a00058034800160f9a0005800280076114e001d841e8007610ba001d848180076119e001d803f800760062001d800e8007e038a001f80878007e0222001f800f8008e0272002380738008e0342002380d48008e01d2002380d58008e0152002380588008e090e0023827c8008e002600238011801260696004980248019e0f46006782788242a009309070024c380c046d001f840a8007e102e001f83e68007e003a001f80888007e021e001f80fc8007e038a001f841e8007e0062001f84538007e00fe001f84678007e1206001f842e8007e1026001f80258007e003e004983d1801260f5a004984858012612020049820280126027e004980a78012609f60049805480126035a04f0800fc20f4003f0023000fc00c4003f0dd5000fc01fc003f08cf000fc240c003f085d000fc1f34003f0e5f000fc1f0c003f0813000fc07e4003f0817000fc2054003f0907000fc3714003f0049000fc04fc003f014f000fc052c003f048b000fc02a4003f001f0033c1f0400cf00670040c06b4010305990040c04a4010307ef079440126102a00498483801261b8a004986ea8012600fe00498409801261b4e00498012801261212004987008012600920081803380206015200818266802060332008180448131a009309070024c0094009309090024c3804009308150024c371400930dd50024c01fc009308cf0024c240c0093085d0024c204c009301290024c009c009302370024c11d4009300810024c118c009302d10024c02a40093027b0024c13341f2d002786e28009e00fe002786d38009e090e002780108009e00d600a88012c1eac004b079f0012c2404004b040504854008609c6002186ea800861c02002187cb800862016048c800fc241c003f083d000fc00c4003f07b5000fc17c4003f0049000fc0274003f0271000fc3804003f0901000fc1eac1211001d841e800760062001d8453800761baa001d803f80076119e001d84818007610ba001d800f8007601ce001d80d0800760352001d8074800760356001d8054800760162001d80a78007603ae001d8243800760026001d80a0800761f76001d800e800860046002186ff80086069600218010800960f52002583d1800961212002582528242a004309070010c0edc0115001f80188007e1baa001f803f8007e1b4e001f80258007e0286001f800e8007e0046001f80a68007e029e001f80ee8007e0152001f80518007e1f76001f80338007e0346001f80358007e1be2001f88058007e04f6001f80cf8007e1bd200ca8002c393c000b07cd0002c3984000b0e450002c204c000b0e710002c374c000b01070002c0084000b00310002c0484000b00270002c0014003f07cf000fc039c003f01a1000fc06a4003f00e9000fc06ac003f001f0012c1ea4004b07a30012c1eb4004b08bb0012c22f4004b08b30012c1294004b03ed0012c1014004b0ef100a04007e0f9a001f86e98007e020e001f80188007e0242001f800f80096004e002580128020e1026008383e88020e010600b382fa802ce0ff600b38096802ce028200b380a7802ce09f600b38219802ce015200b380598054e038e01538278822f2025b08b90096c22d4025b08590096c2284025b08130096c04b402a7023700a9c380402a70e0300a9c22ec02a7034b00a9c1eac02a703fd0459404b6116a012d842c804b61142012d8250804b60912012d8059804b6023e012d845e804b61bf6012d8202804b60696012d8459804b607de012d83d5822ea010707cd0041c0484010700270041c22e4010708b50041c2164010708a10041c007c010700250041c204c010707b50041c17c4010701cd0041c0504010708010041c020c025b02370096c3804025b0e030096c22ec025b034b0096c1eac025b03fd04594020e0242008380138020e0902008382448020e00920083808f8020e0fd6008381388020e0ffe008383aa822ca000b0dd30002c041c000b00310002c0484000b001f0002c009c000b00250002c1f0c000b07d10002c050c000b00830002c10cc000b01530002c122c000b01cd0002c047c000b07b50002c0014025b0f610096c17d4025b07ef0096c178c025b0ebd0096c1ff4025b012d00e9c22e403a707a900e9c1eb403a708bb00e9c0fb41165012d845a804b610b2012d8450804b61026012d86e2804b60252012d8059804b61e52012d822e822f2025303b70094c0ed406950121800980486025201208010c041c00430dd30010c204c00430da70010c20dc004308350010c2134004308310010c01fc004301d30010c039c004301a10010c06a4004300e90010c06ac0043013b0010c02a40043012d0010c075c004304870010c02dc0043011f0010c3eec0043002100f6c00ac03db0dfd00f6c0d2c03db0df700f6c37e403db01bd008d404ee106a013b8083804ee1ba6013b8409804ee006e013b809d807b603da01f183d4807c60f4601f18429807c610aa01f18281807c6094a01f18280813c203db083500f6c01fc03db083100f6c213403db083700f6c374c03db081300f6c214403db01ed00f8c08dc03e3048700f8c122403e3049100f8c123403e30f5900f8c047c03e30fbb00f8c367403e30dfd00f8c203403e30df100f8c11a403e3034b00f8c402c03e303ef00f8c0c9c095d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8130011c1f040047006b0011c1664004701310011c1fbc08f5001f86e28007e00fe001f86e98007e1b4e001f82438007e0912001f82478007e0922001f808f8007e1f76001f83ff8007e101a001f800f8008e1eb2002380da8008e0fe6002386f58008e1be20023827380caa003f0dc5000fc20cc003f0831000fc2134003f0837000fc1f0c003f) (ReplayFast.packedGroup 1 0xae1f76002b83f9800ae1be2002b8273800ae1bf6002b8406800ae0656002b8257800ae1c0210048011c214400470dc50011c041c00470dd30011c1f0c0047))))
def a23 : List (Nat × Nat) := [(2,0xe204041e40e0066830417c0b805802b81580a90508278138090030012407c03b01800bc04001f), (14,0x388101079038019a0c105f02e01600ac0548290138099048018009003e01d80c005e02d010007c03a00f), (15,0x1790af03d01e40e006683241780b8056026412809004402000f206f030013807c03b01b80c005a02a013009004001f00e8040014006), (16,0x5e410007d03c81c80ac03b01c00c804802200e8048014006), (17,0x2f010107c03801820b804c825012008803b018007c03b01b80c005e02d013007c034017008002800c004), (18,0x10107e83801820ac037818005e02c), (19,0x2f209e04001f40f207201f00ec06e024011008003e01d0090038014006), (21,0x5e82f015e09d03e010007903901bc0da06002f813807c03c01d80e005401a), (144,0x56024009203c01800b4054024010004401c00c), (148,0xf207203501a4092022009002800c004), (157,0x101070030415809c04801d80cc06002480f807603801900c005e02d013809004001f00b004001e006)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2130 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2130 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2130 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2130 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2130 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2130 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2130 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2130 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2130 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2130 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2130 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2130 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2130 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2130 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2130 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2130 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 47, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2130 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<1071) : outRef i%2≠0 → outRef i/2<2130 ∧ newAt (outRef i/2)=i := by
  by_cases he0_8 : i<512
  · by_cases he0_4 : i<256
    · by_cases he0_2 : i<128
      · by_cases he0_1 : i<64
        · have h := routePg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · have h := routePg1 ⟨i-64,by omega⟩
          rw [show 64+(i-64)=i by omega] at h
          exact h
      · by_cases he2_3 : i<192
        · have h := routePg2 ⟨i-128,by omega⟩
          rw [show 128+(i-128)=i by omega] at h
          exact h
        · have h := routePg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
    · by_cases he4_6 : i<384
      · by_cases he4_5 : i<320
        · have h := routePg4 ⟨i-256,by omega⟩
          rw [show 256+(i-256)=i by omega] at h
          exact h
        · have h := routePg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
      · by_cases he6_7 : i<448
        · have h := routePg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
        · have h := routePg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
  · by_cases he8_12 : i<768
    · by_cases he8_10 : i<640
      · by_cases he8_9 : i<576
        · have h := routePg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · have h := routePg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
      · by_cases he10_11 : i<704
        · have h := routePg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
        · have h := routePg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
    · by_cases he12_14 : i<896
      · by_cases he12_13 : i<832
        · have h := routePg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · have h := routePg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
      · by_cases he14_15 : i<960
        · have h := routePg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · by_cases he15_16 : i<1024
          · have h := routePg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := routePg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<1071 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<1071 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<1071 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<1071 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<1071 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<1071 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<1071 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<1071 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<1071 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<1071 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<1071 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<1071 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<1071 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<1071 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<1071 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<1071 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<1071 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<1071 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<1071 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<1071 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<1071 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<1071 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<1071 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<1071 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<1071 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<1071 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<1071 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<1071 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<1071 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<1071 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<1071 → wantedMask (newAt (1920+i.val))=get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<1071 → wantedMask (newAt (1984+i.val))=get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<1071 → wantedMask (newAt (2048+i.val))=get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 18, newAt (2112+i.val)<1071 → wantedMask (newAt (2112+i.val))=get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2130) : newAt i<1071 → wantedMask (newAt i)=get4 s24 i := by
  by_cases he0_17 : i<1088
  · by_cases he0_8 : i<512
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
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
        · by_cases he10_11 : i<704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
      · by_cases he12_14 : i<896
        · by_cases he12_13 : i<832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
        · by_cases he14_15 : i<960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · by_cases he15_16 : i<1024
            · have h := newPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := newPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases he17_25 : i<1600
    · by_cases he17_21 : i<1344
      · by_cases he17_19 : i<1216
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
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
    · by_cases he25_29 : i<1856
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
      · by_cases he29_31 : i<1984
        · by_cases he29_30 : i<1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases he31_32 : i<2048
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases he32_33 : i<2112
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<6083 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<6083 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 64, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<6083 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg3 : ∀ i : Fin 64, outRef (192+i.val)%2=0 → outRef (192+i.val)/2<6083 ∧ wantedMask (192+i.val)=rootMask (outRef (192+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg4 : ∀ i : Fin 64, outRef (256+i.val)%2=0 → outRef (256+i.val)/2<6083 ∧ wantedMask (256+i.val)=rootMask (outRef (256+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg5 : ∀ i : Fin 64, outRef (320+i.val)%2=0 → outRef (320+i.val)/2<6083 ∧ wantedMask (320+i.val)=rootMask (outRef (320+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg6 : ∀ i : Fin 64, outRef (384+i.val)%2=0 → outRef (384+i.val)/2<6083 ∧ wantedMask (384+i.val)=rootMask (outRef (384+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg7 : ∀ i : Fin 64, outRef (448+i.val)%2=0 → outRef (448+i.val)/2<6083 ∧ wantedMask (448+i.val)=rootMask (outRef (448+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg8 : ∀ i : Fin 64, outRef (512+i.val)%2=0 → outRef (512+i.val)/2<6083 ∧ wantedMask (512+i.val)=rootMask (outRef (512+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg9 : ∀ i : Fin 64, outRef (576+i.val)%2=0 → outRef (576+i.val)/2<6083 ∧ wantedMask (576+i.val)=rootMask (outRef (576+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg10 : ∀ i : Fin 64, outRef (640+i.val)%2=0 → outRef (640+i.val)/2<6083 ∧ wantedMask (640+i.val)=rootMask (outRef (640+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg11 : ∀ i : Fin 64, outRef (704+i.val)%2=0 → outRef (704+i.val)/2<6083 ∧ wantedMask (704+i.val)=rootMask (outRef (704+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg12 : ∀ i : Fin 64, outRef (768+i.val)%2=0 → outRef (768+i.val)/2<6083 ∧ wantedMask (768+i.val)=rootMask (outRef (768+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg13 : ∀ i : Fin 64, outRef (832+i.val)%2=0 → outRef (832+i.val)/2<6083 ∧ wantedMask (832+i.val)=rootMask (outRef (832+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg14 : ∀ i : Fin 64, outRef (896+i.val)%2=0 → outRef (896+i.val)/2<6083 ∧ wantedMask (896+i.val)=rootMask (outRef (896+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg15 : ∀ i : Fin 64, outRef (960+i.val)%2=0 → outRef (960+i.val)/2<6083 ∧ wantedMask (960+i.val)=rootMask (outRef (960+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg16 : ∀ i : Fin 47, outRef (1024+i.val)%2=0 → outRef (1024+i.val)/2<6083 ∧ wantedMask (1024+i.val)=rootMask (outRef (1024+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<1071) : outRef i%2=0 → outRef i/2<6083 ∧ wantedMask i=rootMask (outRef i/2) := by
  by_cases he0_8 : i<512
  · by_cases he0_4 : i<256
    · by_cases he0_2 : i<128
      · by_cases he0_1 : i<64
        · have h := oldPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · have h := oldPg1 ⟨i-64,by omega⟩
          rw [show 64+(i-64)=i by omega] at h
          exact h
      · by_cases he2_3 : i<192
        · have h := oldPg2 ⟨i-128,by omega⟩
          rw [show 128+(i-128)=i by omega] at h
          exact h
        · have h := oldPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
    · by_cases he4_6 : i<384
      · by_cases he4_5 : i<320
        · have h := oldPg4 ⟨i-256,by omega⟩
          rw [show 256+(i-256)=i by omega] at h
          exact h
        · have h := oldPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
      · by_cases he6_7 : i<448
        · have h := oldPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
        · have h := oldPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
  · by_cases he8_12 : i<768
    · by_cases he8_10 : i<640
      · by_cases he8_9 : i<576
        · have h := oldPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · have h := oldPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
      · by_cases he10_11 : i<704
        · have h := oldPg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
        · have h := oldPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
    · by_cases he12_14 : i<896
      · by_cases he12_13 : i<832
        · have h := oldPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · have h := oldPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
      · by_cases he14_15 : i<960
        · have h := oldPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · by_cases he15_16 : i<1024
          · have h := oldPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := oldPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.H2 := by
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
