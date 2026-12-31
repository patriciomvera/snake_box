import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x93828f0a4857b0a5457d0a2c7045bf16df07b020207bc22e08c453608b470607246ff04e04fb04e80db160011415c811104b412f078c13604c8166058421f087815b0a000c10a6010a04241bf06f82820a0410506e8045024422102341b306bc167000c17305a0163021c10103f80fb else 0x5d057255c5d7005b8cc6009a026e09b026a0a842a30a70b270a7ca425d017245c596e2081020527bc20c082423706481d52ca41d32c941d12c897235c556fe5b84aef05189e9052014905e017705eca3d292011d0470a41046ca3f0468a3e0f9c3f01aa57145bf56e0093024d096c251) else (if page < 3 then 0x1b10f633c643811054f5b5cac27809dd0124020f7d06141803b7817f3c1c1233c100ae3b7cedd23a08df23897725d9575a5d0d7275c646db2c186e31b7c7102cc470b2cb070d2cb97645d657425c997185c045511548a1f1634a4e161858516283361008ae90ffcaeb1000bc92b9d758 else 0x5d2172d5c7cc8431f4c833200c7e410904344c904544c0fe1307cc2031b8c6b31c0c6c31c8c6d31ccc6f4484c71450d6b84554fa02df4b7f2f64bdc2f611102f6d14144d0f332be0af72bf4f6b2be8af92bf0afb44797bb3f588f223d08ef23d88f03e587a2203080e19186c01b08f61)) else (if page < 6 then (if page < 5 then 0x5c8970a3880e1c3868e19385d0c443150c745910c95f897df5e0576d5d8974a5cbd7215c24e043804e0037f8dff42b90b0455d0af42c515642cd7d04248de43798de33794de75f797805de176c5d857495cb97205c20d633584d5c357513741a4cf7350cd45351cd443518d485dad760 else 0x322cc8732253994e495194e44bba2f0cbbf2ef0bbd2c655034beca324a3092a24b892d4de86f74bdc6901a806921a646944fed3fc49f13840f383cf0f4c3d14ab827b4c612414b8019c4aac1574ab523a48d52694990072396918b463118d47397e45f8d7e05e0977a5db97635d2d730) else (if page < 7 then 0x5a5d15b5895693548551e5841520585160f547d61344ed5ec57bd67d441161b582960c50c143250b543450b93a14e6d5dd4e7d604576d33f3fecffe3ff4fbb3ef8fbc3ef55b94c055f33d315d13bd12593be95b23a38e993a4ce90524154050d8df037c93f4347cd2a3490d223535542 else (if page < 8 then 0x3f50f183850cbf32acbdd2cd8a53285c94e1b1859315004180ad4246077418804a40b5487d21c486d21a56915a5569d69b56995a85a715a95a756a6484d2124845210483d1fc47e91f85a9d57f560957e560d65b5a451cb47291c747251c85a9155c5579562591955d558d1884605184 else 0x19a4637186c60c17f45e916a50e543884e643790d4138c4c9398c4c030cc4a02e6849312147bd11943ac0ea43a70ec03a60e9439c0e1c3780d7434d0cb03af0c5c2f10b6c3ad0b10d3956aced2489121948011d8473d1b746b5193459d159451d138449511643290b44241079419d048)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x30b8c3530b0c2b3078c0c3000be42e64b982e5cb9c2e58b952dccb672d30b3d2b10ac32b00ac62af8abd2ad0a9f2a54a7c29b8a5e43989d1438c9d0437d0d52738e6626bcc34263cb9b2608ac525cc7bc1eec7ba1efc7b91ee07ae1e6478d1dc87621d4c7411ef873219c066f19b466a else 0x32eccb9283c0a8282c0a7282497914dc09d14c809c14c04a7112044707001b506b8116042c10804000f9024c07f040c09b0230073611183b60c90e143750dc43910e0434d0d243410d64338fdc3f6cfd83cc0f2f3cb8f2d3cb0e623984e60399ce5f3978e4f38f0cfc33e4cda30c8c31) else (if page < 12 then 0x49c926c49a9267498d26e48cd0624195114419111346accbd4675198465cb322cd11442ccd1424500a5229451223c5511d3bc51113bc110e443110b42710981648f1441d107114f90613bb105c41c905f416cf0201ac06c375c8042f346bc2bcc6b734d86b82bc053f285853814e4a10 else (if page < 13 then 0x47181eb30a8abf1528c812b08c2d30c05cc07b42062874d6047a51ee396d1f018e020b4894c7858e963d59ed63c59e96a258014e55a055d659f967c52a567f59d944c57f163f56fd3ac59096373b3551d562151c55e951b55e53dc4fc54cd4fa94c7554554d49514c649493e54925276 else 0x14246a713e83ef0fb8c792394d621638dda23980c835680a30960e022f080b902e8c662f0126035002661aa94a852a93ab0e4c6e004d014304b0e9232a929432151e847ad6112b8956b14285473f5c8031b40919094850b0710d1d15391c53d3d187140c9f057794a4316c66619ac081))) else (if page < 16 then (if page < 15 then 0x1458515145051f144c51114481a606941a403c40ee3164c58259c96625950cb42450f743e50491fbc7ee440511c44211074165058415c445111118a44f913d01191963a74e5855d955434bd84560e983460cd82f60b582c60a982960a18256091823608181f6079817605807100f8d3b else 0x24a014a09714a74a59013012522c01110211ac8d5935609e71fe944f4e2094f10ac020258c9622584960257895d256c95a2548951254001e110043f10f443910e043510c042f10b842d10f043700dc03400cc03200c403000bc02e00a0023008802100ac9fd27d055a147451e1460517) else (if page < 17 then 0x480c4e53508012062418c02dc1fa096818a02e01f615201ff2fbc039236854c02940d14e9d428026457955dc356005c018028826106e001a028001509ac24a27b81e42d180d0095036708001fb07894a252941de0f941fc15046a51fcc6cd1b2c6cc377d25c098804a23b8c6a012c26d else (if page < 18 then 0x29600bb001c96a09540d70058b7e0978008035920202f8256286d0cd02f0267286025d4344009025ca1a0260f7509c431f02f4195142000b1b642960314004007120523a5204093c76c1ae40c63990b9410686ca13f0cf8092d1ef0a3403b1514667003828c09fc25f04109cd1388668 else 0x1848000429403280c915405f817dc0ce034c0cb0330e871fc8a840a4c6de152ca5d0284568033c7f409207f106e515a0c786c9004c03d0cd450c03486e2)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0x7d80f0801d805306e0002c0168316003a0c4801b8085041005ac0d401230348026409981a2009225440cd0198004603dc0138045031c01c40c60188030c05b80a5002b028805080a00029026804c8097012c001e01e003b0038006800c8018002e00e600b001500260048007000d0018002806dc0040017 else 0x153c00444a48a98152c2a4054200071430010405480bf139427104e100eb10681fd007880a10eac1d503a806ac02fa18f009585c8015614a42ef80790a34146027104e000ba04c409f81a9032a05b425d0113096812b825604aa03ca128009d8139033a028c04b8490091c060c071802f08040ff81fa03f2) else (if page < 3 then 0x8ca5c9844997242df85b18b6216aa048a57f828f84832b0408aca8414ba007200080049436286850c803080f527b84e6898112d4090248488e900050006003409a80152368004c000819f034a03a476c00331b7805fc6d900e51b2800646b90cd0199c31b0635048517dc149457f01bb15e42b404a58aa0 else 0xabb9428284850789d3806a80c548149021202240247bc01ed0d11fb23dd4016ce871d0a3a100194e64008135586a10d341a5633e00294073985e007a5f78bca01050296251408a9728))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x39c0e70368060039c0e7002c022039c0e7039c0e7039c0d2039c0a9039c05b03580e7039c0e700f00e7039c0e7039c02b039c024039c076039c0c700f40af00d40e702500e70110039007001800940e7009c0e7039c037039c08e000009c026807e004c09e00e80ad01e00a0027c099 else 0x39c0e7039c0e700980a8039c06d039c0e701c0096032409001140e7039c0e7039c0e7039c0e1039c0e7039c0e7039c0e7039c0e0039c0e701d00e7039c0e7039c0e7039c0e7039c0e7018c075039c0ca012806c039c0e7039c02e01240e7039c0e7039c0e7039c0e7039c034039c0d0) else (if page < 3 then 0x248067039c0e7039c0e7039c0e7039c05600c80e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7030c0e7039c0e7039c0e701640e7013404c039c09d00b405a039c0e701940e7039c0e700c00e7039c0e7039c0e7039c0c101500e7039c0e7039c0e7039c0c4039c0e7 else 0x39c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c04f039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e702100e700080e7039c0e7039c0e7039c058039c097039c0e7026004b039c0e7039c057039c0e7039c0e7039c0e7039c0e701180e7)) else (if page < 6 then (if page < 5 then 0x39c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0b7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e702c80e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7 else 0x39c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7) else (if page < 7 then 0x39c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7 else (if page < 8 then 0x39c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7 else 0x39c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0bf039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x39c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c08802d00a3 else 0x39c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c062039c086039c0e702d40e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7) else (if page < 12 then 0x39c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e701840e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7 else (if page < 13 then 0x39c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7 else 0x39c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7))) else (if page < 16 then (if page < 15 then 0x39c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7 else 0x39c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7) else (if page < 17 then 0x39c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7 else (if page < 18 then 0x39c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e702f40e7039c0e7039c0e7039c0e7039c0e7 else 0x39c0e7039c02a039c0e7020407d039c0c2039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7039c0e7)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x11e04f017807c01f00d005801d7c03e017007df00f806c01f7c03e01b00bdf010807c01f7c04201f00bc201f00b803ef808403e01b8e84663a1118e027007802000e806802800c8e02700b803c010007403400c8e02700b803c00e806802800cba01d00a8036e808403a00dba02100e8056100e805401b6c07601f00df601f00d802fb00f80740371804c00e004001900b00500111804c016007002000c80580291804c016007002000c80500111604b015806c01800b804800d5c06e01f00bee01f00b801f700f806402ff00c805c00f1004800c00400110070030011100480140060011007003001110048014006002000880380191004801400600200088038011100480140060020008803001144042011004d1008803c0134402200f006e20110078036200f0068026100f804401f0e047013805c010007802800d3c05e01f007cf00f803c00f7807c01e0079e01f007802ef00f803c0173c03e011007de01f008803fe011007801fe011007802e1808c02600b003800d0050012d00e803400b6807402200de804401a005b403a00d005f402200d005e202900880261008802400600200090030012480a4032009920290088026900c80440134806401200592029004801e900c802400f48044012007,0xe910e2d0dff0dd10da30d750d470d1a0cec0cd60cc00c5c0bf80b940b660b380b0a0add0aaf0a820a5509f1098d092908c50897086a083d081107ad074906e50681061d05ef05c105930566053a050d04a9047b044d042003f203c50397036a033e031202ae02810254022801fb01cf01a2013e011000e200b50088005a002d0000) else (0x9784a65e11f9784765e119978447881bc06202f9702b807c03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00e9702b80dc03e01780a804c00ede02f015803f780c405e00fc405e027007ef01880bc057880bc05600fc405e02b013cb42532d08fcb423b2d088cb00d803c01800b40540240064b015803c01800b40540240064b015806c01e00c005a02a0124b015806c01e00c005a02a0064b015806c01e00c005a0240066202d0158036540aa03500b805802b011002b580ec05600bd603b01780afb01780ac017ac07602d015f602d015802fb01780b40572908fca423b2908cca4223c40d2031014ca015003801800a404c0240044a015006801c00c00520260124a015006801c00a404c0240044a015006801c00c0052024004690148094013880a404a009d20290138027101780a404f9c06e02f013ee02f013801f380a404e007ce037014809f7014809c00f9c05e029013de029013801f701780a404f0807c0320118403e01d008c201f00e80663e11d8f84663e1118f027807c02000f806802c00e8f02780bc02000f806802c00e8f02780bc03e010007c03400e8f02780bc03e010007c02c00e,0xdbc0da60d900d7a0d640d4e0d200cbc0c580bf40b900b620b340b070ad90aac0a7f0a690a530a3d0a2709c3095f08fb08970833080607a207740746071906eb06be0691067b0665064f0639060b05a7054304df047b044d042003f203c50397036a033c030e02e102b302860259022c01ff01d201bc01a60190012c00c800640000)) else (if page < 3 then (0x1e40b205700cf902c815c0935006801c00c005102701300915006801800a204e0260120021c40a204f008f1028813c0934f08fd3819c06e02f014009e04a00753819c06e02f014009e0460076781bc0be04fcf02f814409f7c0a204f025d9028812401364092045004e902c812408b44092045004e9028812408f3c092047003d7027812408f8a0490228017140ca049022e28154092045fe03f01d807ff01d80bc03ff80ec06e01f9d84de7612f9d84b6761299d847e7611d9d02e807c03c01d80c805401a9d02e80f403e01e00ec06402a9d02e80f403e01e00ec06401a9d02e80f403e01e00ec05401abb03d80ec0377607b01d80aeec07602b00dfb01d80cc0577603d01d806eec07a03b015cdc25f37096cdc2533708fcdc23b3708ccd80ec03e01c00dc06402600b4d816c03e01c00dc06402600b4d816c07601f00e006e0320135b81dc06e017b703b80dc04f6e037013805fb80dc04e017b701c80dc02f3005801c008003101700b0021c4062029008f101880b4053880b4052011e203101780a7101780a4023c406202f016e202f01680a65e12d,0xcc10c930c650c010b9d0b6f0b410b2b0ac70a630a340a0509d709a9097b094d091f08f108c3089508660837080807da07ad0780076a0754073e0728071206fc0698063405d0056c053d050e04df04b104820453043d0427041103fb03e503cf036b030702a302740245021601e801b90155012700f900cc009e0071004300160000) else (0x5c42537108fdc423b7007802000e206e03601a00617007801c40dc06c03401400617007802000e206e03601400617007802000e206e03401400617007802000e206c0340140061c40da069028f103781a40a30207103781a7881bc0da051e206f03681a6dc0ee03f01c00de06a033013adc0ee03801bc0d406602700badc0ee03f01bc0d406602700bbf81bc09e02fde06702780bff81bc0ce02fde06b02780bff81bc0d602fe206f02780bff81c40de02fe206f03380bff81c40de067e206f03580bff81c40de06bb68426040fa071036db01d807c03801b40d40640265b01d807003681a80c804c0165b01d807c03681a80c804c0167d036819405bf40e206d016f1036819405bf40e206d032fd03681ac05bf40e206d035c081e40e2069b403a00f007003481980c8048f206902480a7881a4092029f207103480a7c81c40d2049f206903280a7881a40ca029f206903380a7881a40ce029f2071034819ebe151af03780fc06002f81680ac04efe05f027807ff817c0ae01fbe057027807ff817c0b601fbe05b027807eb80dc03e01800ba05a02a0132b80dc03001740b40540260073e81740aa01dfa05d02d8076b00d803001640ac0540240063c8164092019f205902a8067c81640aa049,0xe6b0e550e3f0e290dc50d610cfd0c990c350c070bd90baa0b7c0b4e0aea0a860a2209f409c60998096a093c090e08e008b2088408560828081207e3077f071b06b70689065b062d05ff05d105a30574051004e204b404860458042a03fc03ce03a00372035c02f802ca029c026e0240021201ae014a011c00ee008a005c002e0000))) else (if page < 6 then (if page < 5 then (0x5fc23b7f08cdf81fc08003f81e80ec06e01f5f81fc08003f81e80ec05e01f5f81fc08003f81e80dc05e01f5f81fc08003f81d80dc05e01f5f81fc07f03d01d80dc05e01f7f03b81bc0bffc0f606f02fff03d81dc0bffc0f6077037c081fc0f605fbe85e6fa171be84eefa12fbe84b6fa129be847efa11dbe8466f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc03e81e80e806c02e00f2f80fc04001f40e806c02e00f3e81d40da05d8103e81b40bb0207d03a81b7e81ec0da05dfa07b03a8177e81ec0ea06d8103e81ec0bb7b0afde81f407e03e01ec0e406a02d7f03d816c077fc0f606b01dfd03d816c077f40f606b01dff03e81ec077790b8de42777909bde425f79096de42537908fde423b7908cde01f008003c81d80e806801c5e01f008003c81d80e805801c5e01f007903b01d00d005801c5e01f008003c81d00d005801c4081e40ee069bb03d80fc07803b81c80cc056bb03d80fc07703901980ac036ee06702b80dff81dc0ae037fe07703380dfc81dc0ae037f207703380dff81e40ee037b884bee212d,0xcf30cdd0cc70c630bff0b9b0b370ad30aa50a770a490a1b09ec09d609c009aa0994097e09680952093c092608c2085e07fa07960732070406d506a60678064a061c05ed05d705730545051704e904bb048d04770461044b0435041f040903f303dd03c7036302ff029b0237020801a40140011200e400b60088005a002c00160000) else (0x1e00c005882b81580a80187802c415c0ac0540240061e00c005882b8150090018788304162091f105882b4123e20c105882b7041620ad048de02c015a0aa0520230059d80bc05802b41540a40167602f01600ad0550230059d80bc05682a814808c0167602f01600ad0520230059d40ba05702ac14408a0157582ec15a0abbb05682ac117cc0ae054029c1440860137382dc14e087e005082781380980480083801800a104f0270130020e0060028413c09c048008304142099048ed027813809b0490228035b60bb04d822ee014009904b0250110018d805c028013209604a00636017009904b0250110018d805c02801320960440063601700a004c8250110018d9050826412fae0b704c825edc132097043e082c4142091d0050024411c08c0440043401600910470230110010d0058028012208e0460043401600a00488238110010b105082441139c0ae04f023c1140860076682b412208dcd048823410b9a091046822f2815409a047023011600aa104c8244113900a804c022410c084004648264122089c904c822410b32091044821724132089043cc8244112087c4052025011808804280130010004081f00f00700300102040fa079038c081fc0f20718103f81f40e30207f03e81e6fe17dbf85e6fe171bf84eefe137bf84befe12dbf84a6fe11f,0xf310edb0e850e2f0e000dd10da20d730d1d0cc70c710c1b0bc50b6f0b400b110abb0a8c0a3609e0098a095b090508d60880082a07d4077e072806f906ca069b066c061605c0056a051404e5048f04600431040203ac037d032702f802c9029a026b023c01e601820153012400f500c600b0009a0084006e00580042002c00160000)) else (if page < 7 then (0x2020ff07883bfc01de0ea073033815c06eff07883bc19f0107e83c41dbfa0ed06682b7b41ca0cd056fe83b41ca0cdf1076833415bfa0f10768337c41da0e5066f683ac19a0adfd07683ac19bf40ee07603ac1940aa0357c83a41ca0c9f9074839c193f20f1074839fd01d80e80728310148064ff06f835c19ffa0dd06a8337f41ba0db066fc8364192099f906c8354133b20d50648267e41b20d704cec835c192099f10688334123a20cd0648247c41a20cd064e8833c19a091f1068833c19ba20cf0668327b81bc0d0067832818c08eee068033c1940c6047013bb81bc0d0067832811c04eee06f034019e0c6047013bb01a00cd065031011804cec06e034019a0ca0460133b01b80cd065031011804cec06e034019a0c40460133b419a0cb062e7833419608bdb0678334197d00d8068032418808802473835c19e0c7cd062821408bca0cd06282175419a0c5022f283341920c5c105f02f01700b00500102000c105f02f01700b00204001820be05e02e014004080030417c0b805802800810106082c41430106082f4163f40be05e02ec1640aa04d7d82ec15603bfb05e82ec077ec0be05c02dc1640a604b5f02e016e0b2053025806dec0be05c02dc1640a601b7b02f81700b7059025806dec0be05c02dc14c09601b7b82dc12e0378083c41820b1,0xf220ef20e9c0e6d0e3d0e0e0ddf0db00d810d520d230cf40cc50c6f0c400c110be20b8c0b5d0b2e0aff0ad00aa10a720a430a1409e509b609870958092908fa08a4084e07f807a2074c06f606a0064a061b05ec05bd05670538050904da04ab047c042603cf0378032102f102c1026b023c020d01b70161010b00b5005f00300000) else (if page < 8 then (0xcd026e3811ef407b66033b1018d680b6ac0574e027a5012d08086640332e0179500ac880463c01f1a00d8b005c480261c00f0a0058083f81f80f807803801010107f03f01e00e00600202020fe07c03c01c00c00404041f80f807803801800808083e41e20c18083f41e20c18083f41f20c18083f41f20f18083fc1e20c18083fc1f20c18083fc1f20f18083fc1fa0c18083fc1fa0f18083fc1fa0f98003fc1f40f607702f80fd0007f83e81ec0de05f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07eff07d03d81dc0de05f01fa000fd07d03d01d80bc03e4001fa0fa076037017807cfd07d03d01d80dc05e01f2020ff07e83effc1f60db05dff83ec1d60bbfd07d836c177fe0fd07d82effc1fa0fb06dff83f41f60eb8003e41ec0f407402e00f10007c83d81e80d805c01e3e41ec0f407403601700788003e41ec0e806c02e00f10007c83d01d00d805c01e2020ff07c83dfdc1ce0d705bff83dc1ae0b7ff07b839c16ffe0f7073835fe41ee0d705bff83e41ee0b78003c41dc0ec07403400e1e20ee07603a01a00b00384001e20ee0760340160070,0xce00ccb0cb60ca10c8c0c770c620c4d0c380c230c0e0bf90be40bcf0bba0ba50b900b7b0b660b510b3c0ae50a8e0a3709e009b009800950092008f008c0089008600830080007a9075206fb06a4064e05f705a0054a051a04eb04bc048d045e042f040003a9035202fc02a5024e021e01ef01c0019101620133010400ad00570000) else (0x1e00e004c01c00c0018e006002600c004000c7002d813006001b00638015c09803000b8031c00ac04c0180058018e005402600c002800c70027013006000e0063f81c009303f0183f01c009303e0183f01c007c030004fe01c009303c0183c01c00930380183c01c0070030004f80190060024004f80180093030010380180060020004f8015c09303000bb8015c060017004f8015809303000b380158060016004f80150060014004f8013809303000738013806000e004ff81c009003f0180021f80e004801f00c0010f807002400f00600087983801200600087002400e606000878038012007003000438019c0900300138021c00c80480180090010e006002400c00400087002d812006001b00438015c09003000b8021c00a80480180050010e005182400c0010e00480180046010e004e02400c001c00870026012006000c0043801260900300043801200600098043141760b702280ec06fc506271408901040ff81fff40fbf607bf903cfb81dfd40ebe2071ef037f681b7ac0d7d2069e7033f281977c0bfba05dd902ceb815f540aba2051,0xcad0c640c1b0bd20b890b400af70aae0a720a3609fa09be09820946090a08ce08920856081a07de07a20766072a06ee06a5065c061305d7059b0552050904c00477042e03e5039c0360032402db02920256021a01d101bb01a5018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x3e01c00ae03c018005de60e0057018005dc00ae039818005de00e005701c00c002ee006702b80c004e01770032015c06002400bb801800ae030010005dc00b6057018006c02efe07002b00fc0600167e038015807c03000b3e01c00ac03c0180059e60e00560180059c00ac0398180059e00e005601c00c002ce006402b00c004801670030015806002000b38016c0ac03000d8059c00ae056018005c02cfe07002a00fc0600147e038015007c03000a3e01c00a803c0180051e60e00540180051c00a80398180051e00e005401c00c0028e006702a00c004e01470032015006002400a3801800a80300100051c00b6054018006c028e005702a00c002e0147002b015006001600a3f81c00a303f0183f81c007e030008ff01c00a303e0183f01c007c030008fe01c00a303c0183c01c00a30380183c01c0070030008f801800a3030010380180060020008f8015c0a303000bb8015c060017008f801580a303000b380158060016008f801500a303000a380150060014008ff81c009c03f0180039f80e004e01f00c001cf807002700f006000e79838013806000e7002700e606000e78038013807003000738019c09c0300138039c00c804e018009001ce006002700c004000e7002d813806001b00738015c09c03000b8039c00ac04e018005801ce005402700c002800e70028c13806000e7002700c002300e7f038013007e0300063f01c009803e0180031f00e004c01e00c0018e004c01cc0c0018,0x10ee10a51069102d0fe40f9b0f520f090ec00e770e2e0de50da90d6d0d240cdb0c920c490c000bb70b6e0b250ae90aad0a640a1b09d20989094008f708ae0872083607fa07be07820746070a06ce06920656061a05de05a20566052a04e10498044f041303d7038e034502fc02b3026a022101d8018f0153011700ce0085003c0000) else (0x72033ec06e033ca02d012da025002e5014809690128016d0148096b011d500e8057a015002d500c80572015002f4032015cc0277009d40275803c01758034017e00d005ce017003ce00f003dc01e0079c012007f004801e500680174012005b003cc00b6005e005e8072ddd86d9d30685fe07e03800fc07c0307f03e01c007e03c0183f01f00e003e01e00c1f80f307001f00c1f00f307001e00c1fc0f007001f80e0060fc07803800f80700307c03c01c00780380183cc1e00e00380183c01c00730380183f01c00ce03e018009df00e006701e00c004ef007003380e00600277f038019007e0300123f01c00c803e0180091f00e006401e00c0048e006401cc0c0048f007003200e00600247f038018007e0300103f01c00c003e0180081f00e006001e00c0040f307003000c0040e006001cc0c0040f007003000e00600207003381800600270103801900c00300120081f80e005b01f00c0036f007002d80e006001b70032016c06002400dbf81c00ae03f018005df80e005701f00c002e,0xbff0bec0bcc0bab0b8b0b6a0b4a0b2a0b170af60ad70ab60a970a780a650a530a410a210a0109e309c309a30984096409460926090808f708e508d408c408ac0894087c083307ea07a10765072906e00697064e061205d6058d054404fb04b20469042003e4039b0352030902c00284024801ff01b6016d012400db009200490000)) else (if page < 12 then (0x25c11e087c7044821e9c11208797044821e3c1120878b043c38217a81940abf40ea055fa075032f903a8157c81d40cbf40f2075e6033f6073ee073ea073d604b015ef03580afd81bc0d7b40d602bf606d035ef03681afb819c04fbc0ce027ee06f033e9033811f781a40cfb40ca045ea06d032e90328117a81a40cbb40d2065ce065f605f02ddf02e816fb815c02fdc0ae047ee05f02bf702c815ee815402bd40ba055ba055022dd02c8156d815ed8156b81568c0c6033015809c048023d100c8054026012008a004a203100a804c0240114009f407a03bf407601df407602df203900cf901c80a790148067c80e406fc80dc033c80dc053d402bd404b28057300ae6025,0x81e07fc07da07b807960774075f074a0729070806e706c606a506840670065c06480634061305f205d105b0058f056e054d052c050b04ea04c904a80487046604450424041003ef03ce03ad038c036b034a0329030802e702c602b2029e028a023301dc0185016401440124010300e200c200a100810061004d0039002600130000) else (if page < 13 then (0x8003e41ec0f406482e00f17807c03b010007c03a01600a0032020c105701e00e00600174041820a803e01e00c00288f017807c02000f806802d7004001c40dc06802800c2020c105401f80f80600144041820ae03e01e00c002e80830415c07e03e018005dc00d806002e013c09904b024011002000c47007802000e806802800c9600f006002d01500900192e03700f806002f015009af007903b01d00e205801c4001fa0f406e03341780ad03e4001fa0f4078837019a0bb03e4041c00c003e01e00e00600204001fa0f4076037017607cf906c832418006002000625803c01d80c005e02d01480328812408a0430212e00f006782000e206c02f813c061ea0e506afe83d41abfa0f5072fc83d41abf20f5072fe83e41ebde0eb065f7839c14fee0ef073f4839c18fee0e9073f783a41cfe40ea0730390145d60e7eb072ee836c137ba0db065ef83641afba0d5062f903681ac0d40496d835f6c1abc80d40640314108044fd05e82b7f41820bdc105e82b7f417a0bbbd05d82b70417a0bbf405e02e01640a404a7a8257d414b4a095b3052de82ceec16e0b3e505282179415a0a5ad0528217541320959904a82169c11e087,0xd980d410cd20c7b0c240bcd0b760b1f0ac80a7109e70990093908e2088b082707c3075f070806b2064e061205a1057f055d053b051904f704d504b30491046f044d042b040903cd03b803a30381035f033d031b02df02ca02b5026c024a0228020601e401c201a001570142012d0118010300ee00cc00aa00880066004400220000) else (0x11c04e017007803b010007c03a0148f02780bc03e01b808003e01a00cc6013004901c008003201600a47813c07f02780f804001f00d0047f813c08003f81d80e204f01f008003e01a008dc01e008003881b00d004f0187e02000fe07d03a01c40d804f01e00ec03f7807c02000f207603881940717807c02000f207402b80e002f7e04001fc0fa06e02f00f80777e04001fc0fa07102780f807601fe405a02b008803a015009002800d7807c02000f207602e81540711c02280f004001d00d00165c11e05b82b80dc03e01b80c005e02000f806801d7c03f81f40f407902e00f3c419a0c105682a812202cac03f81f40e407102b00ec06002d011008003a01a00900300140068e01f40e405601e008804001d00d004801800a0035f80fe07d03d01c40bc03e017f883341820ad0550230059cc0d6064031c10d9e0b7027811406f2e03700f805e0230075d01e809e03e01d80dc03e01d00cff83c81de0e4067828bfc1e40f10778390145fe0f206f835019e092e283e01e00a804801a40980109d01e807c03c01d80a80353c09001f00ec06002d010007c03a01600880380112808c02dc15006801c00dc06002901000640115009001c00c0052026012008002200e0060022000c105f02f016e0a00206082f81780b804080c7401600a004882301110007883b81d00d006002b815009003800c2000fd07a03ac1760ad03e4001fe0fd07283341780bb03e7141ca0cda804980a2000f907b03c41ca0b88e02700fa05b01e00ec04001d00a47809e03e010007c034016af03780fc06002f81740ac04ebe02000fa07402d80f007601d8f01640ae03e010007c03500070030417c0bc05c027813809802000827813805c01f00f006e02000f807403401900747013807b02d80f004001d00a47013805c01e008003a014005df02e016e0ae054024c06d1e02f016c07c03b010007c02df20f607283601920b803c7c839c1b00d006783241100488003f41e20ee074033c19a0708c02600d204902280e004001900a4b00e206c01e00ec05e02d01271419a0c9f207783a41c80ab0515c0100071034013c092030017c0418209803c01c00c001880830413007e03c01800318202e008803c012005,0x192918b8184717e3177216db167715ed1589152514c1145013e1137d13261281122a11d410fc10570ff30f9d0f610f250edb0e6b0e220dd90d900d2c0cd50c310b990b020aab0a620a19098e093708d308b0088e084407d3077c071806b4065d05d2053b04d70473041d03b903630300029c022b01c701a4015b00f700a000490000)))) else (if page < 16 then (if page < 15 then (0x12f03a00f007003201200525a07401e00e006402400a4a40e803c01c00c8048014bf81d007803801900900291f03a00f007003201200523207401e00e006402400a4740e803c01c00c80480149d822809402a00d003801800b97822809402a00d003801800b96822809402a00d003801800b9b821808c02600b00380100078f821808c02600b0038010007c6c5f905700bb1a17dc15c02eba45a9051008ae8169c144022b9c5a5051008b8b1bac1c80e00320183821b641c00da030016b821b6c1c0060e046ed07001836d1abc1ac0d402b0152d415fc13801cb4c57d04e0073971c0c1cc0e40330193961c5c1cc066e5c7050720193961c0c1c8064db46b106a01536c1abc1a8054d8469906a0152bf1554124012af8553049004bab1d041e0070eac72d07501aba01c5c1d406aaa808a0420028009d5c1e4072e28338081c50270103880bae202db88036eac72fdd46c3d60689d5c687d1065fd0c65dd0865bcbc637cb8635cb4633c6c5fbc685f9c645f7bf45d3bf05d1bec5cfb4c57fb4857daa4084002554043021000c004bf02000fe07d0370178076037,0xcd10c7a0c230bcc0b750b1e0ac70a700a0c09a8094408e0087c084a081807e607b40782073606ea06b80686063a060805d6058a0558052604f404c20490045e042c03fa03c8039603640325030002dd02ba02a4028e02780260024802300218020001e801d001b801a001880170015801400128011000f800e000c800a300640000) else (0x7003401800b004f027012208e0460082500a803400c00520260045d02b8150067027812407c03c01d80c005e02a014809003400ef207883bc1c80cf05178834019a0ad0488238111d58e060e403881bc0c804f9e04001c80e206802a013c09203b01800bc04402000f806802400e00267828812409104782121804c016004001a00a00271019e0bb027de02300f805b826010007903401600700370100066f00f804001e40ec07402480e2f00f804001f40f207102c012407128054012407003001480980493a03f81f407c03c01d80bc05a01f00efe03801ba0da06a0273341820ad0518247d00f807803a81c80d40660320150045c80d406603201680ac054011004b901a80cc06401100480140060025ec0e406a03301900457703901a80cc0640115bc0e406a03301900456d03901a80cc06401157c0e406a03301900455d03901a80cc0640115440e406a03301900454b03901a80cc06401143c0e406a03301900450d03901a80cc0640114240e406a0330190045c80b405602a008802400a0030012de07202d01580a8012b681c80b405602a004abe07202d01580a8012a581c80b405602a004a8e07202d01580a80129881c80b405602a004a2e07202d01580a80128781c80b405602a004a1a07202d01580a80128481c80b405602a004aba07202d01580a8012a281c80b405602a004b02022009002800c004b7808802400a0030012da022009002800c004b4808802400a0030012be022009002800c004ae808802400a0030012b2022009002800c004a8808802400a003001256022009002800c00487808802400a00300121a022009002800c00484808802400a00300128a022009002800c004bc83900e806c03401940880249483900e806c03401940880248f83580ec05e02c015c08c016bc81d007803801900900297d03a00f007003201200527607401e00e006402400a4dc0e803c01c00c8048014,0x15e7156a1513144813ff13a91350126b122211cb119b10f6109210210fbd0f3f0ef60eba0e3d0dce0d5f0d150ccb0c810c370bed0ba30b590b0f0ac50a7b0a3109c20978092e08e4089a0850080607bc0772072806de0694064a060005b6056c052204d8048e044403fa03b00366031c02d20288022401c0015c010500ae00570000)) else (if page < 17 then (0x4001fe0fa07c83c819e0be05c02dc13209203f4041c00c103f01f00c0013bc02000fa07902f815c06f3808003e81c80d805a02b00f004402000e806802400a00300123807d03900f006e022010007c03a01a00b804801800afc04001fc0fa07a03b01d00e403e01e00e006e03201680ac04401f00e8068024011007802a000fe07d03d01d80e403e01e00dc04402000f8074034017009003c01800a0035601e807c03b01800b405402000e80680193c07f03d01d80e205e01f008003e01a0074001c00cd05f02f01760b705702b013c09c04801f80f407103000f807803701800b803e01a007002ab00fe07d03901c407c03b01800b404402000f807402c012006002800d5806c02f00f8076030016808003e01d00b0032000fe07a03b017807c02000f806802d3b05600f006002d015008003a01a0065e01f00e005702000ec074034018007002ebc04041c00c105701f00ec071037818007002e0050018009c00ac04e02400c002c010807e6c10107d03801bc0c105f02700e206f03000f806e03201780980380169602b007803001680a803a0059602b00e407103781b007803001780b405402200e8048014006e203fc1e40df06a02f81700a604d824a000ff07c83541700b704cc7013803c0100074034011002df816e07f03d01b807c03700f806c02f0007f83f41e80cd05e02eee015007802000e206e036018009c04c0180042580ac03901c40de03c01800bc05a02a01100480140060024b015807203881a80cc03c01800b4054022009002800c004ac01e00c005a02a01000740340058f84041c00c105702b00f407103781a80c003e01d80dc06002f016009803a00e978278120072038813007c03b01b80c005402000f8074024011007002f901c40da066016808802400a0030012b013803c01c00c806002d015008003a01a002cb80e407103200f807603001780b404c022009002800c004bc04041f00e006082b815807a03b01a00c003e01c00c005e02c013003a5e0f805c02dc13c09c04c825011008003c81c80c003e01d80dc05402000f807402400ef805602000f2076038819407803801800b4054024b705702b013c09c01f00f006e03001780b405402000f807403400e0064041fa0e006082b00de06001780b2f208003e81e40e405601d80e0064024011007402400a0037c02dc15c09e04001e40e804901f00dc06002f015009804001f00d003af00f8070024010007603a01a00c00380085e415803c01800b405402000e80680195809c03a80f006002d015008003a01a006440120049018008002200e0067903981c80cd05e02ec1600ad052028bc81da0e606682b41452005001e00c004001d00d005002200e0067003341800bc05c02dc15c0ad0500270132088030017c08003b01b80c005401f00b80463e0ac04e00f006002d015008003a01a0064ec1a00b004e026012208e01e00e004001d00d006402d1d04f01d807c03701900c405e02000f80680333c07f03e813c07c03b01780b404001f00ec7813c07f02780f805e02000f806bf816e0ae04f02000fe04f01f00dc05e02a010007c035fc09e04001fc0ec04f01f00bc04001f00d71417604001de682b4144092046821bf81f80e0057027813808003701800bc03e01d80bc054026010007c01dc10d5e55408f03801a809e04201800bc05401f00ec04001f0070013821abc1c00d4030017c0a804f00ff5638183900de06402780beaa021009e01f00780138019a0c0057024411a06e030010007c03c01d80c005200e,0x27db274326ec269525ca251823f222f3226921df209e1fb91f221ea51e271d9c1cdd1c7a1b941b301a6419e6198f192b18ad185617be16ff164015d014d013ea136e12d71218113210180f740e8f0e1e0d5f0c7a0bef0b710ae70a830a0609bd0933081a078f06dd064505bb054a0499040f03df039602b101d60163010a00be0000) else (if page < 18 then (0x2f80e006082f81780b805802a815008c03f01e80c004001e00b0051a00a804f027012007f03e81e80e407003781940c004e02600f807603701800a404c022010007c03a0120088038014006f805702a013c09c03f81e40e403b01b80c005e029011008003e01d009004401c00a0030012500f807002a00e206001c00c0052026011f1015c09e03f81f40e203b01800bc04c02000f806801d5c0a804f027012007e03e81e80e4071030013807603701800bc05202000f8074024011007001b901c40d4069014808802400a0030012d807003681a80c804c01657823c0a804f02700fc07d03d01d00d8068030013807c03b01b80c0052026010007c03a00e9782a013c09c03f01e40d406002700f807803701800a404c022010007c03a01a00900380140060025b82d80f805702a013c09c04001f80fa07a03c81c00c004e02600ec06e03001780b005202000f8074024011007001a000ff07c83c819e0be05d82e016e0a204c82480fd2904f02000fa07403900f807603801b809004402000f807402400e005001b880ae04f02000fe07a03700f806002f013008003e01a0077c02a010007903b0194070030014809a020e006081f00e60700307c02b813c09c04001fc0f203b01b80c005e02a013008804001f00e804802200e005001be015c0a804001fc0f207603880f807003001780a404c00eb603e015008003e81e80f207603801a80d004c01e00e006002c014809ab80f403e01e00ec06002f015009803400e80838018207e03e01c00c1c407c02b815009e04e02000fc07903881a80c004e01d80c005e029011008003e01d0090038014006002540240070030014809804001d008803800b5008003e81e80e206501e00e00600290134e01d007803801900a404001d00d004400b4a035016809c04c025cb815c07103580f8076030017803af812808083fc1c00c105e02a815009004601e80e206001e00e006002c0130042020fe07c038019a0c906082f01700b705682a814409e04c82480fa07903b01c807c03b01c00dc058022010007c03a0180090038014006f2074036019e0cd06482ec15a0aa051024811c0880420120015e00a804e02000fa07103701a007603801900c0052026012008003e01d00a5b82a013808003f81f40f407203881b80d404c01f00f006e03201800b0052026011008003e01d00d004802000f0050018009e80dc03e01e00ec06002f01500980353b05b82000fe07a03b00f8070037019009803e00f9782a013806802600f007003001600a404c0220100074034012008002800d0802400600200090030012000ff07903b819e0be05b82480fc07d03d81c80ac03b01100480140060024001fe0fd07903b819e0cd05f02f01760b704901fb8019a0be05c02b815209e04e018008003b00fc001fe0f2072035019e0be05b828812407e8083801820bb05702b013c09c03f81c40c003b01b80c005e02000f807002c00e8083f81f20e006082dc15809c03000f807603701800bc0397807c02000fa0790388124070019bc82b010007203881b00c004e02600f006002f01680a8044012008002800dc00cd06002f81740b804f02700c00408083801820ac03f01c00c002ccf05d02b813c09c03901c40c004f026011407603001780b404001f00e80500255c09e03f813c07c03001780a804001f00d5d02b813c09c03901c009e04c02280ec06002f016809004402000f807402c0148083801820b603f01c00c00368f82b813807b03901c009804501d80c005e02d012008804001f00e805001d0007e83e81f20cd05d81f2fc0b704001fc0f403e01b807c02e00f8c0420130038014008003201600a004000c0049701fc0f603e01c00dc06403001780a804c02000f806802d01070030413007c03801800310007203881b80d4066030013809803c01800b405402200900400140060025b82000fe06e01f00dc06002f015007c02e00f8083801800be05b82700fc07b038818009804001d80e006e03001780b404001f00e804001f740ae04f010007603201800bc05402000f807401d5c09e01f00dc06002f015008003e01a007001e020e006081f80e0060011c041c00c103f01c00c001380838018209803f01c00c0018,0x2fa62ecd2d4c2c262b9b2ae929b6293a28e327bc267b25062461236e22af223221db20c220041f1e1e941e3d1cef1c651bdb1b511b071a96199617e0171516231495141913741281122a113710920ffb0f700e700db10d400c4d0bd00b6c0a6d09e308e40880078d073606b80620056104fd040b0374024d01a9011200bb00640000) else (0xbc04a01fa0f807003341820bc05502a012208003b01c40c003801800b0052026bc04a01f00a804001e40ec07101c00c0052026e0066830417c0b8054027813809103f01c40c004e02000ec06002f014808003e01d007fc02a010007d03d01e40e407103500f807803701900c0052026011007402c012005001be015008003e81e40e4071035019007c03c01b80c8060029013008803a016009002800df008003c81d80e806801f00e006e032013005b880ff070030417c0b804881f00c00400160063880f8070030417c0b804881f80f006002000b0031f009c04001f40f207603901c40ac03b01c00c8052022010007c03a012005001a5011c05402700fa07b01d80dc060029013008804001f00e805c0140069b82a013807203881a807803801800a404c024011008003a01a009002800df00a804001f40f207603881a80cc03e01e00ec07003001500a404c02200d0048014006e204001820be05c02440810107003341820be05c02b813c09c030013808003b01800bc05002000f8076fc10106082a00fe06e030017807c03b01b80a23e101070034019e0c1054027012207e038818007603701780a004001f00e803e000fe07a03b01b807c03c01d80a80350106082a00fe06e030017c07c03c01d80dc06002f01500a004c01a00b72838019a0c105e02a012206001600a3c01800b405402000e806800bc407f83c81c80de06783341820be05c028813c092048823809c0168f82700fa07403901680ac03b01c00c804402000f807402400a0037003341820be05c02b813c09c048018008003b017808003e01d88024009e04901800a40400110075d02b813c04001d80c005e023010007c03b2f048017c09e03b01800bc04001d00d004401c00b8003fc1ec0f006f033817c0bb05c02dc15c09603f01baf012807c038015009004001d80e206001c00c00520260087101760ae04f02000fe04f01d80c005e026010007c0351c04e01f40e405a02b00ec04402000f807402400a0030013e016e0ae054027813808003e81e40e406f02780ec06e03001780a404402000f80740240110030012f0101070030412007e03b01c40c00380148042a00e806801e00e00640300148098048014e406a03300a404a022009002800df00f1076034010007a03c81d80e807003780f807803b01c00c405e01a,0x1a80198018e817cf16b6159d1506146e13c912ca11e410f10fd80f810e8e0df60cf60c790b930b160ab509dc0903083807c7073d069805e60527047503b6027601de015400e50000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1187 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<6216 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank) i else 0x10000000000000000000100000000002100000100002002100005000002000100420001000000000101124000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6217 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6217 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6217 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6217 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6217 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6217 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6217 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6217 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6217 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6217 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6217 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6217 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6217 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6217 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6217 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6217 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6217 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6217 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 35, refAt (1152+i.val)<6217 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1187) : refAt i<6217 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he9_14 : i<896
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
        · by_cases he12_13 : i<832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
    · by_cases he14_16 : i<1024
      · by_cases he14_15 : i<960
        · have h := seedPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<6217, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1187) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6217, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1187
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x957818f8255e057a095781788255e05ae095781ee8255e07de0957823f8255e0166095782b38255e017200568449c1394112703cf0275409c60afa0271802c809c602a202718075809c604e2089381358224e1126095780968048204e305990138c016404e306c50138c177c04e301450138c09c40ced05d984aa817660e6205d982b081766005605d980138176607c605d9839581766012a05d982c581766125a05d98397817660c3605d982be8176607ca05d982cc81766110605d984428176611ae05d982ec8255e12a6095781f98255e017e095784528255e0566095781798255e0dbe0957818f8255e057a095781788255e0a660957816b8255e07ba095781f78255e078a095784408255e0166095782978255e0ace095782f381dea12a7057d04a9c166412a7005904a9c054412a708bf04a9c199c12a705e304a9c08d412a700fb04a9c03f412a7012d04a9c19dc12a7012104a9c102c12a705b304a9c066c12a706e904a9c1eec12a7018b037f417660e6205d984968176611ae05d9844281766110605d9801581766004e05d981f1817660e5605d9804a817660b1605d98397817660c3605d982be817660b3205d9802c8176602a205d9807581766128205d984528176605e605d9818f8176605ae05d9844081766103605d982b381766129e05d9836281766024205d982f1817660bb2095382e68254a12ab034d04aac0d1c0a490953820b8254e03ca095384818254e0f4a095383e98254e000e095382f68254e0ef600b284a7c159c129f059904a7c0164129f012504a7c048c129f012704a7c0534129f06ab04a7c19ac129f06ff04a7c0154129f005704a7c1b14129f018b04a7c1a8c129f054d04a7c178c0f810941820b825060b16094182be825060b32094181fa825060ae60941848f825060f4a094184a08253e0242094f82e68253e03ca094f81198253e0ba6094f83628253e029200d284a0c15cc128303f504a0c105c1283012904a0c04ac128300b104a0c034c128305c904a0c174c03c90561801581586004e05618395815860b160561849681586084e05618397815860c36056182be815860e5a056180a8815860ac6056181f48158600960561802781586023605618236815860ac2094184468250607e60941805f8250611c20941823f8250609ca0941816b8250605e6031e8470c24b411c3072f0470c186c11c303010470c1b7c11c3031f0470c0b5c08ed056182be815860b1605618013815860056056182b18158607d20561802581586009e0561808d8158608da0561804a81586084e056180a88158601d6056182ef815860462056184488158605ae0561818f8158605e60561817c81586096e056182b0813920bbf057d02efc16640bbf005902efc22f40d8905618075815860afa056182c581586004e05618015815860ac6056181f481586009605618027815860236056182368158603b6056180eb81586012a05618213815860b320561802c81586123e056182948158611220561816b81586063e0561817c815860a62056181e5815860a5e056184718158611c207d88294c15f40a5305990294c05440a5302310294c22f40fc5046d8213811b6110a046d846b811b61102046d816b811b6063e046d817c811b605e6046d8295811b60a66046d8452811b6078a046d82b9811b60a5e046d8418811b60bce046d810d811b60fd2046d8203811b60a36046d815380b2a0457002b0115c009c045707310115c1cac045700950115c162c0457092d0115c1cbc0457072d0115c0544045709410115c074c045705df0115c2524045703f30115c04dc045700bf0115c031c045705710115c1cc40457072b0115c15f40457092d0115c109c0457058b0115c252c0457020d0115c082c045705e10115c1cbc0457061b0115c08ac08db03cb0236c0f8c08db072d0236c0f9408db00590236c0ffc08db094f0236c02ec08db00b90236c02f408db06770236c064c08db05490236c11b40a53052902b0c13b40ac3048502b0c1ba40ac3034702b0c0acc0ac302f302b0c0fac0ac302bd02b0c0f7400ad054982cc8152600b205498468815260f8a054984a8815260ac2054982a48254e0fde066a84a8c166412a306e904a8c1f6c12a3018b037f4253e0afa094f82c58253e1296094f81058253e0bc2094f81f18253e07ca094f84a78254608da095182948254609da0951848182546068e095181598254605e6095180598254607ba02bc84a7c15f4129f058b04a7c252c129f020b04a7c1784129f041904a7c0f94129f059904a7c0164129f03ff04a7c2344129f07c504a7c1f2c129f094d04a7c1584129f054904a7c1164129f07ef04a7c0acc129f02f304a7c0bb4129f006b04a7c1054129f01fb0426425360b32094d82c58253611a2094d82be825361296094d8106825360416094d82f08253600b2094d8481825361182094d8059825360ada094d82a68253600d6094d833e825360ee6094d80c9825360bde07da84a5c10941297012104a5c0a2404f5022b8212808ae0832022b82c5808ae084e022b81eb808ae128a022b8275808ae040a022b8090808ae0252022a84a2c0acc128b02f304a2c0ddc05d9022b82c5808ae0242022b8115825121293057d04a4c16641293005904a4c0544129308bf04a4c199c129300fd04a4c04b41293067704a4c09b4024105df80e98177e084a05df80158177e004e05df804a8177e0b1605df82138177e0c3605df82be8177e07ca05df82cc8177e00b205df80a88177e07fe05df80258177e00fa05df808d8177e111a05df813a8177e07e605df82b88177e026e05df805f8177e018e05df81418177e051e05df81488177e128a05df81e58177e090a05df84a38177e0bbe094982738252604aa094981598252605e60949820a80bb2090b048504a4c13b4129302d704a4c0bcc063d0947803e8251e084a0947808d8251e04ea094781418251e04fe094782b18251e0b160947843b8251e1182094782a68251e0aea00b284a2c1064128b042704a2c251407ad) (ReplayFast.packedGroup 3 0x68302ecc0f14126905618395815860e5a0561808d81586009e05618026815860096056182b1815860b160561849681586084e056182be8158609ce0561827781586078a0561849a824da047b0599011ec0164047b0151011ec03cc047b08d9011ec03ec047b00fd011ec178c047b0421011ec020c047b040b011ec16ec047b019b011ec08f40ac307bb02b0c08ec0ac3056f02b0c062c0dfd022b8398808ae0e56022b804a808ae0b16022b8496808ae084e022b8397808ae0c36022b82be808ae0e5a022b81f2808ae02a2022b81f1808ae0456056182b08176612aa05d982ec8255e04e2095784a48255e07e60957809b8255e017e095784a58255e040a095784498255e0566095781798255e0dbe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x487804a8121e0e5e0487830d8121e039a0487811e8121e07e6048782b88121e017e048780628121e0902048782428121e128a08328240c1cac0903072d0240c046c0903004f0240c01340903004b0240c158c0903058b0240c24b4090304270240c1cbc0903061b0240c15f4090305610240c0bcc0903031f0240c0b5c090304870240c12040bb3) (ReplayFast.packedGroup 1 0x48783988121e0e56048780278121e0096048782b18121e11660487848c8121e125a048784958121e0456))))
def a0 : List (Nat × Nat) := [(277,0x7003341820be05c02a013c09c048818009c04001d80c005e029010007c03a00f), (286,0x15c09e04e01f80d406002b013807603001780a804c02000f807402400e), (312,0x2dc10007f03780ec07003701800bc04c02000f807402c00f), (566,0x4041c00c105f02f017009604881f80ec070030015808003b01c00c805201d00c0048014006), (576,0x1c4070030417c0b804e02440fc07d038818008003b01600a404402000f807402e00a), (578,0x7e03801820be05e02e012207c0300100058018), (579,0xe0066830417c0b8057027813807e03881bc0c004e02000ec06002f010007c03a017), (660,0x16e08003f81f40ec03b01c00dc05e02d013007c03a00f), (676,0x2380a804e02000fa07a03901c40d406602d015809803b01c00c0058029013008804001f00e8040014006), (751,0x16e08003f81e80ec03e01d80e006e02a013007c03a00f), (1097,0x8083801820ac03c01c00c002c), (1136,0x1c4078838019a0c105f02e01540910300100058018), (1184,0x15007e03e81c00de04e01f00ec06e03001680a8052026011008003a01a00b0048014006), (1186,0x7e83341820bc05682a812202c), (1187,0x16e0a804e02000fe07d03d01c80e206e035013007c03c01b80c806002c014809804402000f8074034017008003c014006), (1188,0x7f03700ec07003701800bc054026010007c03a016), (1189,0x2000fe07a03b01b807c03801b80c804c016), (1190,0x12805b82a013808003f81f40f407103701a809803e01d80dc06002c014809804402000f807402c012008003c014006), (1191,0x13704e02600fa03e01d80e0054022010007c03a01900b0048014006), (1192,0x11c04e01f40e406a03301900b405601d808804001f00e8048014006), (1193,0x9c03f01f40dc06002700ec07003701800bc054026011008003e01d00b0048014006), (1194,0x3801a20cd04881c00c004e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22b826d808ae078e04d080b5c0fa402d7056300b5c109c02d7019d00b5c00bc02d7091900b5c0f9402d7059900b5c016402d7015100b5c22cc02d703ff00b5c106402d701d500b5c08ac02d7056100b5c0fcc02d7057100b5c02fc02d700c500b5c031c02d7011300b5c10a402d7042b00b5c1ccc02d7068b00b5c16c402d7051f00b5c05ac08f700ef023dc0fc408f70097023dc026408f705d9023dc188408f702b3023dc0bcc08f7031f023dc0bc408f702ed023dc0b5c08f70611023dc0fbc08f70415023dc0c2c08f706f5023dc141408f7047b032ac07fc0cab000d032ac1644015905d982738176609c605d980ab8176602b207d880b5c106402d700fd00b5c080c02d7008300b5c05ac03e5051f80d68147e0356051f82918147e078a051e82d8c158c0b63004d02d8c162c0b63009502d8c03bc0b6308bb02d8c03ec0b6301ad02d8c1b940b63051d04794044e0e56011383968044e00960113808b8044e022605b1808d816c60a4a00ee82b0c07540ac3041902b0c158c0ac3042702b0c00bc0ac3059902b0c01640ac3015102b0c03c40ac300fb02b0c03f40ac3020302b0c052c0ac3008302b0c1b140ac3019502b0c06440ac305e302b0c10840ac3056102d8c10a40b63073302d8c203c0b63016b02d8c19540b63091502d8c22240b63067502d8c17540b6305c702d8c160c0b6301a102d8c1f5c0b6306ff02d8c1f6c0b63018b011d4158600b2056180a8815860b32056180a5815860d8a056182f18158602020561807f815860ac605618395815860e5a0561802581586009a0561808b8158602260561808d815860a4a056182b981586123e056182dd815860906056183468158601620561824081586034208408292c1cbc0a4b061b0292c109c0a4b052502b0c107c0ac303c502b0c1a0c0ac304ef02b0c0b5c0ac302f3018f4149604520525807f81496128609368241c15cc090701bd0346408ae07d2022b8213808ae02a2022b826a808ae0952022b826d808ae0ce6022b81e2808ae09ae022b82f3808ae0456048381f98120e017e048382628120e0c42048381598120e05e60483818f8120e05e2048381768120e05ae048383088120e10460483823a8120e0096048382648120e071a03068115c135c045701d50115c00bc045700f10115c03f4045702030115c08a4045700830115c0794045707330115c1a2c0457016b0115c1334045701a9033a4079609ae01e581f4807960e5601e5839680796009601e5808b80796022601e5808d8079608ea01e5841780796043601e5816b80796099a01e5820380796054e02ca80cec2464033b03e500cec0164033b015100cec22cc033b073100cec1cac033b072f00cec15f4033b061b00cec24b4033b092b00cec162c033b009500cec08ac033b019d00f2c021c03cb00bd00f2c03f403cb012700f2c03cc03cb00ef00f2c048403cb03f300f2c02fc03cb01e50241c074c090702050241c2554090708930241c0acc090707df0241c0bcc090706df0241c0bc4090705250241c11a4090703ef0241c181c090707f10241c02cc090703dd015e407960e6201e5839580796012a01e5807e8079601de01e582be807960b1601e5809380796024201e582e6807960bc201e5820b8079601e601e5806380796017e01e5839780796026e01e582b88079607e601e5812d80796125a01e58213807960c3601e582cc80796090601e5846b80796114a01e580f2815860846056181598158605e6056183e98158605da056182f681586082a02548241c0254090700fd0241c03bc0907057d0241c162c090701270241c0484090705cd0241c1074090705e10241c03cc090700c70241c02fc090705710241c0fcc090700bd0241c022c090708450241c0acc090702f30241c0c7c090702f10241c0b5c090703ef0241c02c4090701a50241c06ac090707d50241c1a0c090702130241c159c090705b1002a406761166019d848c806760e62019d8496806761256019d8115806760e5e019d830d806760e5a019d83958067607fe019d82b1806760096019d802680676009e019d808d80676033a04838241815860ac205d981f981766017e05d984708176609ca05d9823f8176605e605d9816b80c7a0ac3009502b0c162c0ac303e502b0c16640ac3005902b0c05440ac300f302b0c23640ac300ff02b0c04040ac3023102b0c22440ac302d702b0c0c7c0ac302f902b0c0bcc0ac304b702b0c13940ac3085b02b0c15cc0ac305bb02b0c1e440ac300b302b0c1f941171048383958120e012a048382c58120e125a048382138120e0e5e0483830d8120e0e5a048381f28120e0b320483802c8120e02a20483847b8120e03a6048380778120e11ca0483807f8120e0bc60483809b8120e046e0483811c8120e0902048382b08120e0b76048382428120e07960483846e8120e09d6048382418176605e605d9816b80c7a0b7703f502ddc005410690561807f8158601f605618374815860cd605618243815861176056180d08158611e605618481815860a9a00b28243c15cc090f091f0243c23cc01610481847c81206079604bc80cec1cc4033b072b00cec1cb4033b011b00cec013c033b004d00cec012c033b03e900cec158c033b08b300cec2464033b092d00cec24ac033b022b00cec0254033b058b00cec1cbc033b061b00cec15f4033b059900cec0164033b015100cec06740903046d0240c235c090300c50240c236409030233011e406760e62019d839580676009e019d8026806760096019d82b1806761166019d848c80676125a019d8495806760456019d804a806760b16019d8213806760e5e019d830d8067607ca019d82cc8067600b2019d80a88067607fe019d82438067601de019d80ce812060ae20481805f81206018a0481845d812060902056180d581586090a0561849c815860796053a80cec0164033b015100cec03bc033b00fd00cec020c033b040b00cec080c033b041900cec1664033b08d900cec08f4033b05bb00cec1754033b019b00cec06741099) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x51b0024c0b5c009308230024c055c009301590024c22040093040f0024c01240fb1047b8115811ee11ae047b81f4811ee0ac6047b8017811ee0b32047b802c811ee02a2047b8444811ee0afe047b82c1811ee0b02047b82f2811ee07f2047b82be811ee113a047b8185811ee07e2047b8079811ee11b2047b807d811ee01fa047b807f811ee046a047b8372811ee0dfe047b8041811ee0162047b83f2811ee0316047b80ca811ee0b86047b83d48167a08db03e90236c158c08db05990236c016408db01510236c1cac08db072d0236c1cbc08db057d0236c012c08db004d0236c013c08db058b0236c046c08db061b0236c220408db046d023dc0b5c08f700c5023dc16ec08f7031f023dc0bcc1149) (ReplayFast.packedGroup 2 0x24c158c0093019d0024c00bc009309190024c22cc009303ff0024c05ac009308850024c08ac0093046d0024c10a40093042b0024c1a2c0093080f0024c11ec009303f30024c02fc009300c50024c031c009308a50024c1884009302b30024c1f7c009302f30024c1b7c0093031f0024c0bb40093052d0024c14ac0093))))
def a1 : List (Nat × Nat) := [(36,0x4041c00cd06082f81700ae04f02700fc06002000ec06002f010007c03a017), (137,0x388101070030417c0b805702a012207e03881b80c004001f00c005e02c014807c02e00e), (206,0xe0066830417c0b805702781380600270100076030017808003e01d), (242,0x7102f00f807003041700ae054027812208003a018007c03001780a805002000f806802e00e), (277,0x8083801820a803f01c00c0028), (576,0x12808083801820a803e01c40c003801800a404c023), (577,0x9601f40e203c01d80bc05a029), (579,0x4a015007203881a807803801800b4054029013008804001d00d0048014006), (655,0x101070032018207e03881a40c0029), (658,0xe204bc2020e006082f81700a804881f80ec071030010007003001600a404c018), (733,0xb7057027813803e01e00dc06002f01680a804001f00e806801c00b), (748,0xe0064031415806a033018008a02c0110048014006)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e50091c0164024702310091c2244024705670091c1194024702b30091c0af4024703dd0091c015c0247008b0091c048c08db06770236c09b402410465827281196079a04ec80cec109c033b059900cec0164033b004b00cec046c033b089100cec08c41249013b8073804ee07c6013b82be804ee07ee013b81f2804ee0b32013b802c804ee02a2013b8267804ee08ea013b81a3804ee0ace013b8025804ee0b1a013b840d804ee0d8a013b8118804ee0cf2013b8102804ee1032013b8090804ee0cd6013b8091804ee07c2013b802b804ee07ba02bc808ac1cac022b057d008ac0f94022b0599008ac0164022b0151008ac0454027700f5009dc04240277058b009dc235c02770881009dc159c0277004b009dc1a7c02770087009dc022c02770145009dc015c027706c5009dc02a40277024303bb403d608ae00f58269803d609b600f58339803d6045600f5823a803d6078a00f5807a804ee0ace013b8025804ee0b1a013b834f804ee09ae013b8043804ee0316013b80c4804ee0bce013b8046804ee0116013b807e804ee0eee013b8335804ee00ae013b802a804ee01da013b82a7804ee0aa6013b80bf804ee0f5a0894808ac0414022b072b008ac15f4022b03f7008ac0f94022b0599008ac0164022b0151008ac0f8c022b00e7008ac009c022b002b008ac045402770109009dc162c02770955009dc2214027708d7009dc220c027708a5009dc2204027702b3009dc159c0277004b009dc0af40277081b009dc253c027703dd009dc1b1402770121009dc015c027705e3009dc08d40277006f009dc022c027706ff009dc19dc0277018b009dc102c027705b3009dc1eec0335011581f1804560e5e0115830d804560e560115802c8045602a2011583578045609aa0115825480456099e0115826d804560456011584908045608ea011581a38045600960115849380456123a01158205819da020b01030082c041404550049848c8012600b2004980a8801261166004981ff80126033a004980178012600920115849680456085201158215804560d620115834580456101e0115819180456122a0115818280456022a013b80ef804ee1142013b840a804ee017e013b8062804ee018e013b807e804ee098a013b8077804ee0132013b804b805aa022b0305008ac24b4022b080f008ac1ccc022b0429008ac1664022b0059008ac0544022b0115009dc04ec08cb00bf0232c13bc08cb04e90232c116c08cb04ad0232c1b3408cb06c90232c22c408cb03b50232c091408cb03b70232c107408cb057d0232c162c08cb00950232c108408cb013d0232c05340239013b848a804ee005e013b8444804ee0b06013b82c0804ee0aca013b82f2804ee0afa013b809d8119608b602448182c1884060b02f3018e4091609de0245826f8091609d202458256822c20277002f009dc166402770059009dc0544027703f5009dc228c02770305009dc020c02770195009dc06440277016d009dc03c4027700fb009dc04040277014b009dc1bfc027700d3009dc04ec048b04090122c16ac048b02450232c1eac031d030582cc80c1600b2030580a880c16028a0305844d804ea022b092d008ac203c022b0733008ac00bc022b0151008ac1abc022b04d5008ac12a4022b04db008ac1b34022b06c9008ac22c4022b03b7008ac1324022b0421008ac15f4022b06cf008ac2224022b0475008ac02fc022b02d7008ac1314022b0621018d40126033a004980178012612320049802c8012602a20049845980126084e00498024804560d520115807e8045605020115808a80c16084a030580cc80c1603be0305845080c1610220305813b80c1601de0305836880c160dda030581f980c16017e0305806280c16018e0305820e80c160ba20305809b80c1607e20305839780c1608520305821580c160d160305809980c16012a0305804b80c1602d60305831080c1605660305817980c16128a0305817880c160a120305830880c2202d7045902ec404ce09b201338262804ce0c4a0944808ac0164022b0151008ac0674022b0049008ac1aa4022b025b008ac07f4022b00fd008ac0234022b0427008ac00bc022b0919008ac1664022b08b3008ac04540267016b0099c235c026704230099c0c14026703f30099c02fc026708a50099c1884026702b30099c0bcc026706df0099c0c7c026702f10099c0bb4026705330099c0b5c026703ef0099c1054026703c50099c22040267052f0099c159c026705910099c179c026707770099c04cc04a9030580a880c1600b2030580ce80c16005e0305802480c160d520305804680c1601fa030580fe80c1611660305848c80c16022a030580b580c16110a030580a280c1607ca030582cc80c1607fe0305807980c160d8a030581f880c16012a030582f180c160e560305844e80c1608520305821580c160e660305834580c16101e0305834c80c16064e030581a380c161112030582c180c160b02030581fc80c16113e0305833580c1606160305845280c1607c20305831080c160fbe0305817980c160fe20305818f80c16057a0305816b80c1607ba030582fc80aa202d7042700b5c166402d7041900b5c075402d708cb00b5c03c402d700ef00b5c1b4402d700c500b5c025402d7009700b5c026402d7072b00b5c10a402d7068b00b5c1b9402d7051f00b5c1a1c02d706f500b5c147402d7046500b5c171c0fb10115812d8045601fa011582cc8045609b601158339804560456011581e28045603aa0115826b8045601e2011582f38045607e60115805f80456098a011583108045605660115817980456063e011581788045611fe0115816b8045607de011580998045608ea011582b3804560b2a07768024c109c0093019d0024c00bc009309190024c0164009301510024c0fa400930049008ac1094022b0199008ac077c022b08a1008ac2054022b0811008ac0fcc022b00bf008ac03f4022b0281008ac1074022b00ef008ac1bb4022b03f1008ac045402d7030500b5c137c02d7050900b5c18841289) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x127009dc0514027700ed009dc04840277026b03624048e084e012382cc8048e00b2012380a88048e00960123808d8048e033a0123823f8048e0d0a0123823b8048e1122012381e78048e06e2012382f38048e046209008074c166401d300590074c115c01d304d30074c11d401d305670074c012c01d3058d0074c1a7c01d300870074c102401d3008b0074c051401d300550074c1b1401d305a90074c08e401d302310074c19e401d3018f0074c05fc0f5500e782138039e0afa00e781fb8039e0b3200e7802c8039e02a200e781f18039e01ce00e980748048e0276012380818048e0212012382c58048e12aa012380ce8048e0246046d8362811b61296046d840d811b6040a06848091c15f40247) (ReplayFast.packedGroup 2 0x3a6063e00e9816b803a608ea00e98262803a6009600e98159803a6010e00e9812d823fa01cf072b0073c15f401cf072d0073c166401cf00590073c054401cf03ff0073c045401cf00e70074c03a4024701030091c0424024700a50091c162c024709550091c048c02770087009dc03f40277))))
def a2 : List (Nat × Nat) := [(36,0x7003341820be05c02b813c09c0300100076030017808003e01d), (115,0x38810107003341820be05c02b815009e04e026012206002700ec06202f015008003e01d), (116,0x7003341820be05e02e01600aa054027812207e03d018008003e01e00dc058028010007c03400e), (122,0x8083801820ae054027813809803f018007c03c01b80c806202f01500a004001f00e806802000e), (130,0x101070030415007e03000c405e02d), (153,0x1c00cd06082a815009103e0180058028), (181,0x70032018a0ac03501980c00450160088014006), (290,0x8003901c00d406782f815809203f018006c02c), (386,0x4001820be05c02b4122040), (562,0x8083801820ac03e01c00c002c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13b8091804ee07ce013b83be81a320267058f0099c15f4026705990099c081c026702090099c1ba4026701230099c1df40d19012382bd8048e0af207d8807ac04ac01eb012d007ac216c01eb084b03334038e060200e381fb8038e0c3600e382be8038e084e00e380488038e0b3200e3802c8038e02a200e381ff8038e087200e3821b8038e087600e382248038e085e00e382188038e08a200e3817e8038e088e00e3804a8038e0b1600e381e28038e078200e381fa8038e089a00e382278038e0bce00e380d58038e01c600f581f9803d6018a00f58063803d6026e00f58468803d601da00f5807a8048e12760123849f8048e040e012381048048e0a8a012381ed8048e0f8a012383e78048e101a012383f78048e022a0123803f8048e017a0123812d82322022b0599008ac102c022b019b008ac1a9c022b06a5008ac0964022b025d008ac019c022b05850058403d608a200f581e0803d6089e00f581e2803d6089a00f582c5803d6012a00f58217803d6089200f5821b803d60afa00f58213803d602a200f58026803d6009e00f5808d803d6120e00f58114803d6106200f58077803d603a209028076c025401db002b0076c01cc127d00e380488038e089a00e3821d8038e0b1600e3804a8038e085e00e382248038e086e00e382be8038e0b3200e3802c8038e02a200e38071803b611a200ed846c803b6117e00ed8013803b6005600ed8039803b6039a093c8071c024401c7043b0071c113401c701ab0071c162c01c700950071c10bc01c704490071c10dc01c7057d0071c166401c700590071c054401c702330071c08d401c700e10071c03cc01c700fd0071c03fc01c702290071c02c401c7090f0071c15dc01c7011b0071c081c01c702090071c01fc01c707cf0071c102c033500e180d5803860bce00e182c580386012a00e1801380386005600e1803980386127a00e1849d803860aee00e18104803860dd209048024c1664009300590024c0544009308b30024c2464009300490070c0fdc01c300e10071c038c01db092d0076c0c1401db031d0076c0c6401db04290076c10ac01db07330076c1ac401db068b0076c203c01db06230076c0b5c01db03230076c03b401eb0815007ac022c01eb00bd007ac051401eb00f5008ac040c022b00a5008ac138c022b04ed008ac11dc022b0231008ac159c022b0591008ac0034022b013d008ac1a3c022b05810057403d602a200f5826c803d6102e04c48076c054401db00ed007ac040c01eb04e9007ac116c01eb04ad007ac11dc01eb04ef007ac091401eb06cd007ac1b2401eb06cf007ac1084076d00ed8357803b609aa00ed8254803b609b600ed823a803b60d9a00ed8458803b60d9200ed8264803b6076e00ed821081b3a01c700e10071c00bc01c700490071c246401c705990071c016401c701510071c22cc01c704270071c038c01db04250076c066401db01df0076c205401db08110076c03f401db01450076c0a0401db041d0076c1bb401db00e50076c203c01db00ed007ac0fcc01eb00bf007ac04cc01eb0109007ac119401eb0621007ac1b7c01eb09450298403b601da00f580a0803d607e200f58052803d607f200f582be803d6061204c88072c109401cb01df0072c054401cb01990072c205401cb02810072c09dc01cb072b0072c1cb401cb072f0072c04dc102500e380708038e009200e381fb8038e123200e381f28038e116600e380828038e01ca00e382148038e085600e383998038e0d6200e383458038e101e00e381938038e064600e381a38038e01ce00e383108038e056600e383ef8038e063e00e3816b8038e01d200e380848038e110200e38071803d607e600f5836f803d605da00f58296803d608d200f58299803d60a3600f58198803d60fe200f58366803d60d9200f58006803d6057a00f581a0803d60bfa02a88071c0fdc01c703470071c039c01c702b30071c1f7c01c700e90071c042401c706210071c041401c703e50071c038c01eb089d007ac1a6401eb07f1007ac0af401eb03dd007ac0aa401eb05f5007ac17ec01eb05f9007ac0c2c01eb0611007ac0bc401eb02e9007ac0dac05cd00e98213803a607ca00e98357803a609b600e98339803a6045600e9823a803a6099a00e983f8803a6078a00e982b3803a6057a00e9826b803a607ba00e982ca803a6115600e980c2803a6043e00528073c041401cf08a50073c0424098900e5845980396009200e580828039601c200e580178039607ee00e5848c8039607ca00e582cc8039600b200e580a8803960e5600e58397803960afa00e5830d80396063e00e5816b8039601c600e581f980396026e00e88071c15f401c7002f0071c166401c700590071c054401c700f50071c042401c7058b0071c235c01c708810071c159c01c7004b0071c1a7c01c706a90071c022c01c701450071c015c01c706c50071c02a401c7024303bb40386009200e181fb80386123200e182cc8038600b200e180a880386116600e18398803860e5600e1839780386125a00e182be803860c3600e1821380386063e00e1816b8038601ce00e181f9803860ae200e1807180386017e00e180728038601c20115806280456018e0115809b8045601d20115821280456022a012380848048e0b1601238091804ee0ace013b8025804ee0d3e013b8043804ee1296013b8045804ee0502013b82f0804ee040a013b8106804ee00ae013b802a804ee04ee013b8449804ee000e013b8001804ee0b52013b80c9804ee0dbe013b823381f02024708e1023f4045608ae011582698045608ea01158262804560266011582b3804560096011582c6804560d3e011581598045605e201158043804561296011580c5804560312011581f780456041601158106804560eee011582f681f6a01d303f70074c0c7c01d302d70074c03a4022b0109008ac162c022b08d7008ac2294022b0881008ac0acc022b06df008ac0bc4022b0567008ac012c022b0533008ac0fbc022b0087008ac0f14022b0777008ac179c0a5d) (ReplayFast.packedGroup 3 0x2330068c08d401a3019d0068c067c01a300f30068c03c401a305cf0068c028401a301190068c04ec01a303df0068c005401a300d10121c089c0487076d0121c1bc4048707c90466404ee098a013b805f804ee037a013b8269804ee094e013b822b804ee0b32013b8454804ea033f010100cfc0984033f00d100cfc018c0499019d826280676017e019d80de8067609a6019d82538067608ae019d82cc80676004e019d8015806761152013a80bfc1b1402ff0263012a404ee09ae013b82c7804ee0bce013b80de804ee08ea013b8269804ee094e013b822b804ee0afa013b82cc804ee0466013b811a804ee0266013b83f4804ee0cca013b810e804ee099a013b8203804ee033e013b8153804ee0592))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13b81e2804ee0766013b8293804ee08d6013b825d804ee0a6a013b8364804ee0cae013b8302804ee058602d08068c109c01a3008f0068c024401a303ed0068c166401a300590068c054401a304a70068c134c01a304db0068c19cc01a3022b0068c131401a303c50068c0f0401a301bd0068c02fc01a304d70068c179c01a3058f0068c05fc01a3) (ReplayFast.packedGroup 0 0x4ee0d06))))
def a3 : List (Nat × Nat) := [(36,0x38019a0c105f02e015c09e04e018008003b017808003e01d), (104,0x10107003041700b705702b015009103f018009c04c01d80dc06002f014008403e01d), (112,0x1f00a804001f40f207203881a80b403e01e00dc06403001780a404402100f807402400f), (113,0x10107003341820bb05b82c415c0a804f027012007e0300138076037017808403e01d), (114,0x71015c09e04001fc09e03b017808003e01a), (115,0x10107003041580a803f018006202f), (116,0x2020e0068033c1900c105802a0144098048823010807e03000a004001d), (118,0x3e015008003e81e80f207203881a807c03c01b80c806002f014808804201f00e804801e00a), (122,0x9b82b00e407101f00f006002f01680a804c02200e8048014006), (138,0xaf02a013808003f01f40e8068030017c0ac04e01d80e0060029013007403400c), (145,0x72035019805a0250110048014006), (153,0x7903b81d00e407103601a80b403b01b80bc05a02200e8048014006), (157,0x4041fe0fa07b03b81c00c105f02e016e0a0045022010807e03c018009c018), (191,0x3f010007d03d01d00d803e01e00ec05401a), (207,0x12f07e02b010007d03a01b007803001680a804201d)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe1836380386089e00e180ea803860b2600e182f3803860d0e00e1810180386045e00e1813280386119600e18077803860fce00e1835280386013200e180be81f6a01a303ed0068c1abc01a304a90068c10ec01a304750068c034401c303470070c1fc401c302b90070c0aec01c3029f0070c0abc0cad0061802480186011e006180488018607da0061802c8018602a2006184598018607fe00618395801860e5e006182be801860c360061818f8018607ee006181808018600c200e180178038601a200e1804a803860b1600e180708038e05e600e380718044e11ae011384528044e0a660113805f8044e078a011380798044e0a5e011382f38069201c703ed0071c1cbc01c7061b0071c0c7c01c701510071c016401c700910071c023c01c7072b0071c00bc01c700d10071c038401c702f30071c162c01c700950071c0c0401c703f70071c15f401c704270071c166401c701d50071c03bc01c700fb0071c03f401c702030071c03fc01c700e30089c12ac022704590089c139c022704ef0089c24e402270113008ac1494022b03c5008ac01fc022b04eb008ac0654022b0191008ac06ac022b0207008ac1a1c022b01f9008ac02c4022b07fd008ac06d4022b01b9008ac1614022b0575008ac1f6c022b07c5008ac1f0c022b018b008ac22e4022b0067008ac152c0fdd00e382cc8038e017e00e3809d8236201c3058b0070c025401c303010070c0fdc01c304270070c166401c304370070c112401c3042f0070c114401c302fd0070c111c01c303c50070c0f0401c303f50070c075401c3044d0070c113c01c300ef0070c179c01c301ab0070c03ec01c302030070c03fc01c302290070c098401c306870070c20b401c301f90070c02c401c307fd0070c1a9401c302070070c082401c301b50070c06e401c305850070c15d401c307db0070c1f1401c307c30070c062c01c308b90070c019c01c3054b03f74034607ee00d18213803460b3200d1821d8034609b600d1833980346045600d1817980346078a00d181e08034603aa00d182628034609ae00d1805f80346037a00d182f380346033e00f08030c012400c303ed0030c1cbc00c3061b0030c0c7c00c303f70030c1cac00c3057d0030c1cb400c304270030c023c00c300910030c166400c300590030c054400c308b30030c0ffc00c300e30030c0bcc00c300d10030c025400c3058b0030c018401c305710070c02fc01c300c50070c031c01c301370070c116401c304e70070c229401c304ef0070c0f1401c309390070c13ac01c308d10070c179c01c301ab0070c03b401c300e1008ac24fc022b093b008ac1514022b0207008ac0824022b07c5008ac1f3c022b07ef008ac0454033b007f00cec03f4033b0845007740386114a00e1827780386078a00e1827580386035600e182738038608b200e18395803860b1600e1804a803860afa00e1839680386084e00e180a880386009a00e1802780386023600e1808980386107600e180e880386120608308030c1cac00c303ff0030c1cb400c303ed0030c1cbc00c3061b0030c0c7c00c303f70030c0bcc00c300d10030c162c00c300950030c0c0400c3057d0030c109c00c305990030c016400c301510030c038400c308850030c235c00c308830030c229400c305330030c14ac00c304230030c15cc00c303c50030c14bc00c305e70030c069400c300f30030c053400c306c50030c098c00c307830030c018404a5014d82be805360b16014d82f380536029a019d82cc8067602a2019d811980676046a019c80d2c15cc034b059900d2c0404034b077f00d2c017c0cb1019d82b9806760b16019d804a80676004e019d80158067600e6019d809080676040e019d8104806760dd2019d83be80676120a019d842d8067601a6019d82df81f62029b057300a6c1664029b012b00a6c1e04029b005f032c403860e5600e181ff803860e5a00e181f6803860e5e00e1830d80386063e00e181fb8038605e600e18068803860b1600e1804a803860afa00e18047803860b3200e1802c8038602a200e180708053611b2014d8079805360bc6014d807e8053601fe014d809d805360956014d8277805360a4a014d81e2805361272014d808d8053609d6014d811980536046a014d803f805360356014d8103805360412014d8205805360162014d80cd805360aee07ce809dc0404027700ff009dc1084027705e3009dc166402770573009dc196402770483009dc02c40277068d009dc017c02770481009dc0684027701a5009dc06ac027705d5009dc1dfc027707d7009dc106c0277023b009dc16940fb900e18395803860b1600e1804a8038607da00e18397803860c3600e1818f8038605e600e181fb803860afa00e1821380386011e00e182cc8038600b200e180a880386004e00e180158038600e600e18070804ee0d8a013b845f804ee028e013b80a4804ee029a013b80e6804ee0242013b82f0804ee01ea013b8255804ee08b2013b8277804ee078a013b849c804ee127e04ea807ac15cc01eb00b1007ac079c0d1900e1803980386005600e180138038607c600e181f6803860e5e00e1830d80386063e00e181798038607ee00e18395803860afa00e1839680386084e00e1804780386012200e182cc8038602a200e182f18038601ea00e182558038608b200e1827780386078a00e1849c8038609d600e1811980386046a00e0807ac108401eb05e3007ac162c01eb0095007ac15f401eb0599007ac15cc01eb013b007ac1a3401eb085b007ac120c01eb05d5007ac06ec01eb087d007ac03d4033b04c100cec20f4033b08f300cec03fc016100f581e2803d6078200f5829c803d6097a00f5807a806760fb2019d8103804820277058b009dc0254027700df009dc04040277012b009dc02cc027700b1009dc199c02770121009dc0f74027701ab009dc147c02770417009dc107402770683009dc0d2c027702bf009dc0ac4027702af009dc04ec033b047100cec130c033b053b00cec195c033b035700cec0b0c0595) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x11581e08045602ae011580aa804560d0e0115827580456090a0115810180456045e01158132804560b26011582f380456042e011584658045601de011583528045602fa0115804c81f6a01c7051f0071c075401c704270071c02fc01c700e3008ac03c4022b03c1008ac080c022b068702914044e068e0113818f8044e0c46011383108044e01c60113822d8044e095a0113823b8044e0fe20113815c8044e05760113814f8044e055e06568071c075401c700bf0071c03c401c702030071c040401c706870071c120c0a4100e1821580386085200e18213803860b3200e1821b80386089200e182178038608a200e1822180386078e00e181e280386078200e180ab8038602aa00e1822380386089a) (ReplayFast.packedGroup 2 0x89c15cc022700bf0089c03cc022700ff0089c04040227014b0089c1964022701410089c0f840227057f0089c1ae4022703dd00594038e064e00e382138038e0b3200e380ea8038e0a3e00e380898038e062a00e381798038e01c6011582558045608b2011582738045609de0115827180456078a))))
def a4 : List (Nat × Nat) := [(48,0x1c4080838019a0c105f02e015c09e04e01f80c004001d80bc03e01d), (104,0x80838019e0cd06082b815008403f018009e03e01d80bc05002100e806002000e), (112,0xe284041c00c806082b815009003f018009e04c01f00ec06002f014807402000e), (113,0x4041c00cf066832018a0c105f02e015c0a004881f80e2060027811408003e01d80c005e02900e806002000e), (122,0x12c09402a00e206f01e00ec07003001780b4052026), (137,0xd005d02c015c0a8050024407c03c01d80c005e02d014809803400e), (166,0x2b015007d03d81e40e403b01b80c005e02d01500a404402100f807402400f), (210,0x4bc0e803b01c00c806002f01680a404201d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e30071c01dc01c700270071c00ac01c700730071c038c0277013b00b6c111c02db02f30272404ee0602013b81fb804ee0b16013b804a804ee0afa013b8213804ee084a013b82cc804ee07fe013b80e9804ee0256013b81f9804ee0ae2013b8063804ee026e013b813b804ee1296013b8141804ee0bc2013b8105804ee040a013b809d805b605e6016d821c805b60896016d8217805b60862016d8219805b6088a016d8226805b61206016d83f2805b60162016d8059805b60886016d8208805b611e6016d81ee805b606ae016d81ec823120277028d009dc0a0c0277027f009dc109c02770459009dc045402770903009dc2344027700b3009dc1f64027707cb009dc15b40277054d009dc213402770779009dc092c00cd012b81fb804ae084e012b8212804ae0cce012b845f804ae050e012b8118804ae04ea012b8102804ae022a012b8179804ae089e012b81e581132022b04ed008ac0f2c09d500e380398038e005600e380138038e00ee00e382c58038e012a00e382be8038e084e00e380478038e012200e382cc8038e00b200e380a88038e017e00e380518038e0a5600e382338038e096e00e380688038e0d8a00e383f18038e0a6200e381e58038e0a5e00e380708038e040a00e383338038e025a01208070c0fd401c3058b0070c025401c301d70070c076c01c3026b0070c048401c3012b0070c238c01c3085b03ec403460ae600d181fa80346028e00d180a4803460fca00d180598034610b600d183c8822e2014705730051c02fc014703f50051c162c014700950051c15f4014704270051c1094014705990051c074c014706670051c22fc014702870051c03fc014701010051c0694014705e30051c08dc014702310051c09d4014707e50051c02cc0147085b0051c1a34014705c50051c12040147020b0051c1f0c1171009780478025e0122009781f68025e07fe009783578025e09520097821d8025e08ea0097804b8028e085200a382158028e0e6200a383998028e0d1600a381938028e068e00a382668028e0fe200a380508028e060200a381798028e09a200a382628028e017e00a381fb8028e03be00a380178028e084e00a380a88028e01e200a381438028e040600a383758028e0d0e00a380d4819e2014302b90050c0aec0143029f0050c0abc0cad009780488025e0876009781f68025e02a2009783958025e0e5e0097830d8025e063e009781fb8025e0602009781798025e09a2009782628025e03a60097805f8025e012e00a1801780286033200a1807880286050e0928804bc1314012f00bf004bc1344012f01d3004bc134c012f04a7004bc115c012f0427004bc0244012f0599004bc0164012f0151004bc025c014300f10050c0a1c014301010050c052c014302290050c24a40143085b0050c1b14014307e30050c01d4014301930050c09b4014302370050c1364014306790050c248c014303cb0050c163c014300a30050c028401a306f10068c223c01a307c90068c0f7c01a300150068c23340edd0097805f8025e03a6009782138025e0122009782cc8025e02a20097803b8025e004e009780158025e1252009781428025e050e009781468025e10b6009783338025e0f32009780518025e1082084c8030c012400c300910030c0fb400c305990030c016400c301510030c22cc00c30061004bc0c64012f031b004bc0fdc012f061b004bc188c012f0621004bc1cbc012f0429004bc10ac012f0731004bc1ccc012f06b1004bc0c8c012f002f004bc025c01a300d10070c038401c700bf0071c217c01c702f902724038607ee00e180708038e05f200e382998038e097200e382968038e08d200e384588038e0d9a00e383648038e0a0e00e381db8038e012a00e382108236201c304390070c112c01c304310070c114401c308b10070c1b3401c306c90070c10fc01c303b70070c025401c30421046c4034603aa00d180688038609de00e182748038608b600e18256803860d9a00e1836480386048a00e181db803860afa00e1804a80386084200e18077803860296013c8068c02fc01a300f10068c040401a3014b0068c120c01a301410068c14f401a3046f0068c14dc01a304bf0068c15f401a308b102844025e07ee009783578025e09aa009782548025e08760097826d8025e098a0097817c8025e11620097805f8025e09a2009782648025e03aa009782be8025e01e2009780a58050200c300490030c023c00c300910030c0fb400c301510030c22cc00c30061004bc10a4012f042b004bc1cc4012f0733004bc0c9c012f002f004bc0344012f00970070c0fdc01c300e70070c1884063d009783988025e005e009782148025e0856009781918025e064e009784078025e0d16009783588025e0e66009780a88025e07fe009780708025e068e009780718025e012e01158452804560c420115817980c7a012f08d7004bc108c012f0883004bc2214012f002f004bc109c012f0599004bc0164012f0151004bc02fc012f0573004bc025c022b0301008ac146c022b0533008ac12e4022b052d008ac11a4022b052b008ac055c022b0155008ac0564022b07fb008ac0f14022b0735008ac1c14022b052f008ac1cf4022b073f008ac179c022b0543008ac1c1c022b075f008ac1c2c022b0711008ac1c5c022b071d008ac14fc022b0743008ac1c9c022b075d008ac1d34022b0639008ac1ce4022b0233008ac06dc02fd009782b98025e017e009781fa8025e11060097846b8025e110a009780178025e0b320097802c8025e02a20097818f8025e0c1e009780898025e07e20097804c8025e012a0097804b80456113a011581858045607d20115808a804ee01e2013b8080804ee0296013b842d804ee0cb2013b8069804ee0282013b800a804ee036e013b80df804ee0bca07d8808ac15cc022b00bf008ac0fd4022b002f008ac1664022b0059008ac0544022b01d9008ac05b4022b007f008ac0374022b0145008ac216c022b0659008ac034c022b0141008ac0054022b01bf008ac17940fb1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x19d83ed806760316019d82f78094a032b042700cac1164032b04eb00cac0454032b03cb00cac2344032b07db00cac062c032b05ef0129405b602a2016d81fb805b601de016d8096805b601fa016d82be805b611b2016d8095805b600ea013a8051c162c014700950051c15f40147008f0051c0244014705990051c0164014701510051c0fd4014700bf0051c15cc014708d90051c03cc014702370051c08c4014700fd0051c03fc014701010051c04b4014701a50051c1f94014700b30051c216c014700d30051c1714014704150051c04ec014700750051c0134014700a300b6c22e402db01c900e2404ee00fe013b81368048201c703010071c0fdc01c7008f0071c024401c700590071c054401c7) (ReplayFast.packedGroup 2 0x5b607ee016d82c5805b6012a016d8213805b6084a016d8048805b60b32016d802c805b602a2016d80e9805b601de016d8143805b604c2016d80b6806560ae20195806380656026e0195813b8065604f6019580cb806560326019582f08065604160195810280656032a019d817980676085e019d8226806760796019d82278067611a2))))
def a5 : List (Nat × Nat) := [(48,0x38019a0c105f02e015c09e04e01f80c004001d80bc03e01d), (75,0x10107003341820be05c02b815007f030010007602f014008403e01d), (80,0x34019a0b005102801320920488238108010), (81,0x4041c00c105702a013c07f030013007603701800bc05a029010807c03a00e), (104,0x9d82a007803801800b4054029013008803a0180090040014006), (112,0x3e015008003f81ec0f207203780f807803701900c005e02d01500a404401d00b0048014006), (113,0x4041c00cd06082ec1620a804e01fc0c004e01d80dc05e029010807c03a00f), (138,0x8083801820ac03e01e00c002c), (149,0x2020e006082c40fe06e030017807c03c01d80dc05e02c0150098034010), (157,0x26c11e04f01fc0f603e01c00dc06402600f806802c00e), (182,0x8083801820bb05882b815009e03f81c40c003b01b80bc058029010807c03a00e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb1004bc232c012f00ef004bc03cc012f0575004bc0744012f00c503ec401e6009200798251801e60b3600798459801e6091a0079824d801e60942007980d5801e60bce007982c9801e602120079824e801e608a600798244801e602a200798071801e60e5600798396801e60e5e0079804b801e60afa0079804a801e600c200798247801e605e60079821a801e60046007980c1801e6033a007980ca801e6026a0079809c801e600b60079803c8066e01e6019b84688066e1276019b807f8066e04c2019b81038066e0162019b83fe8066e04aa019b82ba8066e0002019b80da81f6201c704a10071c06ac01c705930071c042401c7049d0071c114c01c704890071c054401c704290071c10ac01c707310071c1a2c01c7002f0071c075401c704970071c055c01c701550071c056401c706870071c1fcc01c702030071c08bc01c7005d0071c232c01c700ef0071c085c01c700990071c05f40fb5009780248025e0946009782cd8025e1166009782468025e0936009782508025e0356009782f38025e0b26009780848025e093a009782298025e0912009780a88025e0e56009783968025e0e5e0097804a8025e0c360097818f8025e00c2009782478025e012e00e380718066e03aa019b80778066e01fa019b81018066e01fe019b81148066e04c2019b80ca8066e033a019b837a8066e1286019b810b8066e10f6019b80c88066e0272019b80dc8066e036a019b81038066e04a6019b82d481f6a01c7048d0071c025401c7057d0071c128c01c7059b0071c128401c701ab0071c179c01c705930071c042401c7049d0071c114c01c704890071c054401c700e300cdc0b5c0337043500cdc060c0337019500cdc102c0337019d00cdc04d40337013900cdc01740337007900cdc03cc0337093b00cdc08a40337026100cdc08240337021700cdc094c0337019b00d4c16a40f75019d804a806760356019d82c9806760212019d80a880676010e019d8026806760236019d810e80676044a019d8114806760162019d8371806761196019d80798067603a2019d80628240a032b015100cac020c032b008100cac04d4032b011b00cac03cc032b0229010e4060e012a018380d58060e0b26018380848060e017a0183807e8060e0446018380588060e0ffa018384a18060e1196018380798060e0002018381038060e018a09028071c123401c700950071c15f401c704a10071c06ac01c705930071c042401c7049d0071c114c01c704890071c054401c704730071c012c01c7093b0071c081c01c702090071c028c01c700870071c020401c701350071c017401c7040b0071c03cc01c7019b0071c03e401c702290071c1eec01c7018303f54028e012a00a380848028e011600a3805e8028e01fa00a383608028e016200a384658028e01e600a380018028e018a0902804bc1234012f0095004bc15f4012f04a3004bc166c012f04a1004bc179c012f0593004bc1274012f0453004bc1224012f0151004bc0f8c012f002f004bc009c012f0023004bc00ac012f0499004bc10d4012f0347004bc0b5c012f0473004bc012c012f093b004bc0824012f02b3004bc0af4012f03dd004bc1ff4012f00b9004bc02f4012f0225004bc0974012f07eb004bc015c012f0183004bc15a4012f07c1004bc1a5c012f0235004bc16e404a5006182cd801860212006182b98018609060061806f802c2009308b30024c0164009300490030c0fb400c300910030c0184012f00970051c0c640147031b0051c0fdc0147060f0051c186c014706230051c18840147072f0051c10a40147042b0051c1cc40147068b0051c00bc014701990051c077c014700a30071c038c032b04ed00cac217c032b02f900cac0674032b029502724038e0b3200e3802c8038e02a200e3805f8038e0ae600e380788038e01fa00e3807f8038e029600e3803f8038e028200e383f18038e07d200e382bf8038e0afa00e382908038e0a1200e381858038e07e207e48051c1664014701510051c10ec014704d90051c1314014702f90051c08c4014707e30051c13440147028b036c4025e00c2009782128025e0092009780488025e00b2009780a88025e1166009781ff8025e084e0097804b8028e01c600a382148028e085600a383988028e0d1600a384078028e005e00a380cc8028e03be00a380ca8028e07ee00a381808028e014601a980ce806a605e601a9821b806a6089201a98217806a6088e01a98221806a6035a01a980ab806a602aa01a98343806a603fa01a98146806a6040601a9803f806a604ea01a9813b806a6119601a98077806a60b6e01a9811c806a6013207da80cec077c033b019900cec00bc033b042500cec0544033b04e300cec12ac033b045900cec139c033b04e500cec055c033b015500cec06b4033b068700cec07f4033b028d00cec080c033b007f00cec09d4033b027700cec232c033b00ef00cec16dc033b023900cec02640fb500a380ef8028e033200a380178028e084e00a382128028e0b3200a3802c8028e02a200a3805f8028e0146019d80788067601fa019d8143806760406019d80a58067600fe019d813a806760282019d81f480676083a019d81fc80676060e019d8282806760a0e019d80d681a1a032b006100cac038c032b073100cac077c032b019900cac00bc032b042900cac10ac032b032700cac1ccc032b08b300cac0124032b009700cac023c032b009100cac0fb4032b03ff00cac0c7c032b062100cac0674032b010300ca4067607da019d842f8067608ee019d822d80676095a019d81a3806760fe200a080cac188c032b060f00cac109c032b042500cac0164032b015100cac02fc032b00a300cac03c4032b00fd00cac0a1c032b007f00cac09d4032b06ed00cac0fa4032b041d00cac0c1c0a1100e384598038e009200e380308038e012e00e381f68038e07fe00e383958038e0e5e00e3830d8038e063e00e380ca8038e005e00e280cac0c04032b03f700cac0244032b00a300cac05b4032b044700cac0bcc09c9) (ReplayFast.packedGroup 4 0x3381f6800ce094a003381e0800ce0946003382cd800ce091a003381e3800ce0936003381e2800ce0942003380d5800ce0bce003382c9800ce021200338213800ce093a00338229800ce0912003380a8800ce0e5600338396800ce0e5e003382be800ce012a0033830d800ce00c20033818f800ce091e00338179800ce086a00338019800f60126003d80c1800f6012e003d849d800f60412003d801e804d600fe0135809a8066e0272019b802e8066e00b6019b80798066e01fe019b81148066e04c2019b80588066e0ffa019b810b8066e04a6019b82ba8066e0002019b82d481f02007b04a5001ec0f14007b04a1001ec1234007b0593001ec109c007b0095001ec15f4007b03c1001ec128c007b05e7001ec0f1c007b049b001ec06ac007b093b001ec0824007b0207001ec11cc007b03ed001ec0424007b0455001ec1274007b0453001ec1224007b049f001ec102c007b00e3001ec080c007b00ff001ec04b4007b0229001ec1ff4007b0217001ec0f74007b003d00cdc101c0337067500cdc0b24033702cb00cdc21740337060500cdc0b14033703a903164038e081600e382cd8038e021200e384658038e01de00e380798038e03aa00e380628038e026e00e384688038e0f9e00e383538038e04a600e3812e8038e016200e383fe8038e00020902804bc0254012f01ab004bc164c012f0109004bc0544012f004d004bc046c012f08e3004bc0874012f0225004bc08a4012f))
def a6 : List (Nat × Nat) := [(25,0x388101070030417c0b805702a013c09c03f018008003b017808403e01c), (36,0x1c00cd06082f81700ae04f02700c004001d80bc03e01d), (48,0x15007d03881a007603801780b4052026), (60,0x3f01f00f007003341820be05c02b813c09c04001f80c004001d80bc04001f), (75,0x1f00b705702a010007903a01c80e203b01b80bc05202200f805c02400e), (81,0x47c16e0ae05401c80e206803300f807603801b80bc052022010006402400e), (113,0x25c0fc05d82b815008003f01f40e807203881a00cc06002f815807c03b01c00bc052026011004802200e), (193,0x11f07c02b815008003c81c80e203e01d80dc05e029011004802200e), (202,0x8f03e01760b7057027810007903a01a00bc03b01c00dc06002f013008003e00e), (206,0x11e07c02dc15c0a804f02000f207403901c407603701780a404402000f806802400e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45818f8011606020045824d8011603a6004580988011601de0045825080116050e0045807b8011604060045807f8011604c2004581e580116115a004582518011607ea00458179801160b36004581188011611a20045838080116086a0045813d8011600e2004580cb8011603260045804980116083a0045810580116117e004582398011607e60045806280116018e0045809a801160fb60045820880116035a004582f780116092e0045812a8011604a6004581ab80116082a004580f7801160b5e004581cc801160efe0045830a801160156004581758011607c20044807cc1cbc01f3061b007cc1cac01f3058b007cc025401f3057d007cc109c01f30151007cc0fdc01f30103007cc042401f30107007cc0c7c01f3048f007cc126c01f30435007cc0dc401f303cf007cc0f3401f302d7007cc0d3401f304a1007cc128c01f30473007cc081401f30231007cc179c01f3004b007cc24ec01f3094b007cc104401f3041701c1401761166005d802480176091a005d8395801760b16005d804a80176007a005d821280176084e005d824e8017608a6005d82448017602a2005d81ff8017600f6005d807c801760602005d824d8017603a6005d8097801760262005d80778017607ea005d8179801760942005d81438017601ee005d81018017601fe005d813080176086a005d81e5801760946005d82cd801760462005d84688017611ee005d83808017604f6005d802e805f600b6017d80cb805f60416017d809a805f6003a017d812a805f604a2017d82f7805f60812017d83d580632003b01b5000ec07bc003b07c5000ec010c003b0041000ec0f84003b054d000e403e6116600f98024803e6007a00f9803d803e60e5e00f9830d803e6091a00f98395803e60b1600f9804a803e6084a00f98213803e6093a00f98229803e6091200f980a8803e6063e00f9807c805f60936017d81e7805f6079a017d8250805f60946017d8102805f60b36017d8118805f60bce017d8471805f602fa019b81438066e0452019b81308066e04f2019b813d8066e0436019b83708066e032e019b80c98066e03ae019b80ed8066e0b5207da80bec123402fb04a100bec162c02fb009500bec081402fb08e300bec08c402fb059b00bec126c02fb049d00bec122402fb03ff00bec03bc02fb00f300bec105c02fb01df00bec075c02fb01db00bec02fc02fb049900bec1f4402fb048f00bec0d1402fb08db00bec0dc402fb041101c1403e60e5e00f9830d803e6091a00f98395803e60b1600f9804a803e6084a00f98213803e6091600f9824e803e608a600f98244803e6093e00f980a8803e603a600f98077803e6050e00f9807b803e6040600f9807f803e604c200f9807c805f6086a017d816e805f6025e017d8098805f60942017d81e5805f60946017d82cd805f60462017d8468805f611ee017d8375805f604f6017d802d805f60932017d820e805f60416017d809a805f60822017d80d6805f6092e017d81ab805f60686017d81cc805f60d2a017d830a805f60836017d8412805f604aa017d8349805f603de017d81ee80102026b0419009ac02c4026b01f9009ac1ff4026b0575009ac06d4026b000103ec404c60b160131804a804c6083e0131810282372025f048d0097c1cac025f058b0097c0254025f072f0097c1cb4025f04250097c109c025f01510097c22b4025f08af0097c1284025f011b046e403e6091a00f98395803e6012a00f980a8803e603a600f98077803e6025a00f9807f803e6040600f9807e803e601f2012f8397804be0c36012f82c5804be0afa012f8213804be093a012f8229804be0912012f816b804be08e6012f8025804be010e012f8457804be0102012f8090804be0262012f809c804be00ba012f8159804be032e012f820e804be0416012f8102804be0942012f81e5804be0946012f8468804be025e01358208804d6026a017d82c4805f60836017d802a805f6080e0398809ac0fd4026b0261009ac0954026b0415009ac06d4026b02e9009ac1f6c026b03ef009ac15ac0efd012f81fa804be0832012f8058804be03f2012f81f7804be082a02e8803dc123400f7072b003dc162c00f70095003dc1cb400f70425003dc054400f70023003dc10d400f7007b0097c0c04025f02f30097c126c025f048f0097c22b4025f01d30097c02fc025f05730097c1284025f06670097c06ac025f00ff0058401ee0046007b821a801ee0e5e007b830d801ee091a007b8395801ee0b16007b804a801ee0afa007b8396801ee084a007b8213801ee02a2007b818f801ee05ae007b8239801ee0096007b8097801ee0936007b81e7801ee079a007b8250801ee0946007b8102801ee0b36007b8118801ee117a007b8090801ee1296007b8144801ee01d6007b813c801ee00f606c48097c00ac025f00230097c009c025f002f0097c0f8c025f048d0097c1cac025f058b0097c0254025f057d0097c109c025f01510097c074c025f012f009ac199c026b0287009ac04b4026b0121009ac0814026b04a1009ac0f2c026b04a3009ac166c026b0231009ac1c04026b007b045f404be03a6012f820c804be0932012f821a804be068e012f8397804be0c36012f8246804be0e56012f82c5804be012a012f82be804be093a012f8229804be0912012f81ff804be07e6012f8097804d6017e01358063804d6026e01358247804d61296013584a2804d6056601358105804d6094601358176804d6057a01358481804d611a20135820a804d607ba013583e5804d60166013580ff82132007b0427001ec22cc007b0049001ec1234007b049d001ec1224007b0151001ec1294007b03c7001ec0f14007b03c1001ec126c007b04a1001ec128c007b0109001ec164c007b05e7001ec06ac007b0079001ec00cc007b0429001ec10ac007b0731001ec1a2c007b002f001ec0754007b0497001ec055c007b0687001ec080c007b022f001ec232c007b00ef001ec085c007b021d001ec0264007b0095001ec05f4007b041d001ec1f540421) (ReplayFast.packedGroup 3 0x435003dc188400f703cd003dc1b7c00f7031f003dc0fcc00f703ed0405401c603be00718213801c6093a0071824f801c60e6a00718244801c600ba0071824d801c6079e007181e6801c6094200718251801c60b3600718118801c60bce00718376801c6050e00718148801c601de00718078801c604aa0071804c801c6017e00718063801c60fa208f0802ec1d2400bb0729002ec06b400bb0687002ec080c00bb08cb002ec03bc00bb073b002ec026400bb063903a740116007a0045821280116084e004584598011600920045824680116093a00458229801160912004580a8801160e5600458396801160e5e004582be80116012a004582c5801160c360045807c8011600f60045802e8011607da))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7310038c1ac400e3068b0038c0c9c00e303230038c00bc00e301990038c077c00e304970038c055c00e301550038c056400e307050038c1cfc00e307510038c1d8400e3070d0038c1c4c00e307190038c1c7c00e307230038c1d1400e305410038c1d5c00e30071003dc0fdc00f70103003dc042400f700a5003dc041c00f7048f003dc126c00f7) (ReplayFast.packedGroup 1 0x1ec22cc007b0049001ec1234007b048b001ec1154007b0453001ec1224007b0151001ec0ffc007b0427001ec00f4008b04250022c011400e304290038c10ac00e3))))
def a7 : List (Nat × Nat) := [(14,0x22009003e81c80e206d03481980c804c01800b004402000e004401c00a), (30,0x2020e0066830417c0b8057027813806002000ec05e01f), (46,0x3ab1c0c1c80ae04001c40dc064027812407c03b01800bc05200e), (152,0x5702a010007f03c81c407c03701800bc05200e), (154,0x5c02500a804001f40e407103701a00cc06401c00c0052026011004802200a)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2350038c0ecc00e3040b0038c19dc00e3004f0038c254400e306e90038c17b40ef50049820f801260a320049824a801260b320049802c80126099600498230801260966004982888012608c6004982898012605b60049815b8012607d600498024801c60162007183f2801c6016600718208801c611e600718285801c60ada007182a6801c60cb600718035801c607320071820d81dca009303eb0024c02f4009301470024c1b14009304210024c0ecc0093040b0024c1b24009306770024c0d54009306050024c0fa405990045824a801160b32004582658011608c200458259801160a220045827080116107e0045847980182007b08b3001ec0124007b049f001ec1224007b0453001ec1274007b0455001ec122c007b048d001ec1cd4007b0729001ec00f4008b00450038c10a400e3042b0038c1cc400e307330038c1ac400e3068b0038c203c00e303270038c0c8c00e304970038c055c00e301550038c056400e3074b0038c1c1400e3073f0038c1d4400e307610038c1c3400e307130038c1c6400e3071f0038c1c8c00e307450038c150400e307570038c201400e30071003cc0fdc00f30103003cc0c7400f306210247401c6091200718245801c608aa00718229801c60e0a0071839f801c60ea2007183b0801c60e1a00718389801c60e320071838f801c60e4600718403801c6005e00718246801c602a200718038801e6084a0079803c801ee0c1e007b81fd801ee0c46007b8310801ee0946007b8247801ee0462007b805f801ee0ae6007b8078801ee050e007b807f801ee0296007b8139801ee027e007b820e801ee0afe007b82be801ee0fca007b8249801ee07e20308803cc114c00f30455003cc122400f3048b003cc1d6400f30747003cc1c9400f30721003cc1c6c00f30715003cc1c3c00f30763003cc1d4c00f30741003cc1c1400f3073f003cc1d4400f30761003cc1c3400f30713003cc1c6400f3071f003cc1c8c00f30807003cc0c7400f3031b003cc0fb400f302c1003cc202400f30435003cc0224122d00718245801c608aa0071824f801c6094a00718458801c60d9a00718364801c60926007181da801c60afa0071804a801c60b160071820e801c601de0071809680472008b003d0022c22cc008b00490022c1234008b048b0022c1154008b049f0022c0544008b072b0022c1cb4008b072f0022c24b4008b00950022c162c008b061b0022c10d4008b031d0022c1af4008b00230022c041c008b03ed0022c0b74008b00450038c126c00e302f50038c123c00e305970038c02fc00e305730038c03cc00e300fd0038c0a1c00e300ff0038c040400e300b10038c1f9400e300b30038c196400e300d30038c104400e304970038c0f7400e303e10038c105400e303490038c0e1400e304170038c016c00e303210038c1fe400e306cb0038c126400e304a50038c066400e306f90038c020400e3013904284016e07fe005b81958016e0666005b819c8016e06a6005b81a78016e0c66062c8022c1cb4008b003d0022c1cbc008b061b0022c1af4008b03ed0022c24b4008b02dd0022c22cc008b00490022c1234008b04350022c041c008b031d0022c1154008b049f0022c1064008b02fd0022c011400b7005b0038c0a5400e302970038c128c00e304a10038c226400e303770038c192400e303a50038c197400e3035b0038c18b400e303890038c0d440735005b82468016e086a005b80838016e0046005b80a88016e0e56005b804a8016e03a6005b80778016e050e005b82128016e07ea005b83978016e08aa005b824f8016e07fe005b80988016e0942005b802d801c608460071844c801c606ee00718324801c60842007181d2801c60cba0071813d801c606b60071820e801c60c5a007181a880e6a00b70151002dc123400b7072b002dc10d400b70107002dc008c00b70131002dc128400b70095002dc074c00b700ef002dc098400b700ff002dc080c00b700f7002dc0a1c00b70425002dc162c00b7049d002dc114c00b70489002dc128c00b7059b002dc08c400b708f7002dc09ec00b708d1002dc016c00e3041d0038c082c00e301350038c104400e3001d0038c0e7400e3041b012a40116007a004584968011611660045802480116091a0045821a80116020e00458397801160c360045818e8011608320045817e801160e5a0045835e8011607da0045816e8011607d600458011801160e560045804a8011609160045822a80116093e004580a880116094a00458022801c600e200798077801e601ee00798101801e601fe0079803c801ee0946007b8359801ee0746007b8427801ee1132007b81bb801ee0c2e007b8328801ee0942007b81d7801ee1162007b80d9801ee06b2007b824c801ee0ffa007b8316801ee122e007b81ee801ee058a007b824b801ee069e02cc803cc129400f30419003cc10d400f3048b003cc115400f3049f003cc0a6400f301c7003cc128400f308e9003cc0e1c00f30499003cc05dc00f30917003cc07dc00f30497003cc104400f3035701cb401c6094a00718245801c608aa0071824f801c6082e007180ea801c6093200718474801c6116a00718250801c6053204a28022c0124008b04a50022c1064008b072d0022c00f4008b072f0022c186c008b06bd0022c0fb4008b092d0022c0b74008b08b30022c1234008b04350022c041c008b00230022c1cac008b058b0022c0254008b01510022c011400e300ef0038c03f400e300f70038c080c00e300ff0038c08a400e30071003cc128400f30079003dc250c00f703a3003dc107400f7011b003dc0ee400f7040b0040401c6094a0071821a801c609160071822a801c6093e0071820f801c611d2007181c3801c60932007180bb801c6122e0071833a801c6092e00718208801c606ae03968022c0124008b04a50022c1064008b072d0022c00f4008b072f0022c186c008b06bd0022c0fb4008b092d0022c0b74008b048b0022c1154008b049f0022c105c008b01d50022c1264008b08e90022c22d400f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5150038c06ac00e300b10038c02ec00e300bd0038c051c00e302250038c1b1400e300490038c1bc400e3041d0038c046c00e303b30038c102c0ced004983ec801260fae004982b6801260d3a023a8022c00ac008b01cd0022c132c008b04b30022c009c008b05110022c1184008b01d10022c240c008b04190022c03ac008b04170022c00bc008b050d0022c008c008b04410022c0d1c008b03e30022c1464008b04270022c229c008b080f0022c1cac008b058b0022c0254008b057d0022c1254008b05990022c0164008b01510022c145c008b03d10022c0e4c008b00450024c0acc009307ff0024c012400e302bf0038c0f7400e300b30038c02ec00e300bd0038c051c00e306c50038c108400e3) (ReplayFast.packedGroup 2 0x22c03ac008b04170022c00ac008b00270022c1464008b04270022c132c008b08a70022c203c008b072b0022c162c008b00950022c1cb4008b04950022c1664008b00590022c1184008b04b30022c1444008b01510022c0734008b01d10022c240c008b00450038c108c00e303ab0038c0ef400e3))))
def a8 : List (Nat × Nat) := [(30,0xe0066830417c0b8057027813806002000ec05e01f), (34,0x80838019a0c005f02e015009e04e01f80e206f0300100076030017808003e00f), (36,0x11c07d02700fc07c03d81c80d406603200f004402000e8048014006), (45,0x7903b01d00d006683241880990490230110048)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12f8259804be0a22012f8231804be096a012f8481804be0fb2012f81ec804be0fe2012f808e804be0162012f83f2804be0166012f8208804be0156012f81ee80afa023b07d9008ec15b4023b0599008ec0164023b00bb008ec02f4023b06ab008ec021c023b004f04a8403e600b200f980a8803e601e600f9811e803e601fa00f980278021a00f70495003dc166400f70059003dc118400f704b3003dc144400f70151003dc138400f700bf003dc211c00f705bb003dc03cc00f70887003dc040410950045801e801160a320045821380116114e00458407801160e560045824a8011600b20045823180116096a004580a8801161166004581f180116005e0045801380116004600458015801160a1a0045822080116068e00458022801ee00f600f981f6803e6011e00f9823e803e601e200f98038803e60a1e00f981e1803e6077e00f9817b803e60a2a00f9828b803e609c200f9805f8020200e304b50038c118c00e304410038c0d1c00e300f10038c203c00e3072d0038c1cac00e303ff0038c106400e30071007cc187c01f302ff007cc0fd401f30377007cc0acc01f302bf007cc0a8c01f302a7007cc0a7c01f30657007cc0b8c01f3032f007cc0bac01f30339007cc0cdc01f30609007cc10b401f3035b0313403c6057600f181588028200e304190038c110400e303470038c132c00e3080f0038c1cac00e3058b0038c025400e304950038c166400e304630038c12d400e303ff0038c145c00e300710078c0acc01e302bf0078c0f7401e302a30078c0a9c01e3029f0078c142c01e306570078c06b401e302e30078c0cbc01e302ad0078c0b4c01e307fd0078c07fc01e301f90078c105401e303390078c0cdc01e3062f03f0401c609c200718038803c6017e00f18119822fa00f70023003dc110400f7002f003dc143400f7002b003dc009c00f70519003dc132c00f7080f003dc1cac00f7058b003dc025400f7072d003dc125400f70599003dc016400f70461003dc12cc00f70463003dc144c00f704b5003dc054400f703ff003dc03c400f70423003dc187c00f703ab003dc0efc00f703bd003dc143c00f70515003dc01ec01f301ab007cc138401f308bb007cc0ddc01f302b3007cc199c01f303f3007cc0bac01f30615007cc182401f303ad007cc1b3401f3035b007cc0d6401f306c9007cc18b401f3038f01d9403c6005e00f18286803c6004600f18220803c6068e00f18015803c6004e00f181f1803c6101e00f18395803c6099600f1824a803c608c200f18259803c60a2e00f18049803c601e200f9805f803e60a1e00f98270803e605ee00f9815981ffa01e304b30078c118401e304950078c132c01e3080f0078c1cac01e3002f0078c009c01e3002b0078c145c01e300930078c04dc01e300c70078c0fcc01e3050d0078c008c01e304410078c0d1c01e303e30078c109c01e3058b0078c025401e3072d0078c166401e305110078c144c01e304b50078c054401e303ff0078c106401e303d10078c01ec01e304e10078c187401e302b30078c234401e300990078c029401e304110078c06b401e308f30078c142c01e303d90078c15b401e300ab0078c0afc01e303dd0078c0a9c01e300b30078c11f401e300b90078c012c00ad00ab8285802ae068e00ab8159802ae0ffe00ab8231802ae0a2600ab825a802ae05b600ab815b802ae07d600ab832d82312014b00590052c1664014b058b0052c24c4014b04190052c15f4014b08c30052c02c4014b05890052c15b4014b00bb0052c0974014b07930052c1f64014b06a50052c1fbc014b090b0052c21dc014b020f00904026607de009984818026605d6009982078208a0127058b0049c0254012705990049c0164012701510049c199c012708bf0049c254c012700fb0049c03fc1265007b8011801ee092a007b82cc801ee00b2007b80a8801ee017e007b8445822fa008b003d0022c00bc008b050d0022c008c008b04410022c0d1c008b002b0022c009c008b03e30022c1464008b08a70022c203c008b072b0022c1254008b01510022c22cc008b00eb0022c011400f703ed003dc023c00f70073003dc11f400f7007b0049c143c012703c30049c0efc012705150049c145c012700810049c0bdc012702b3015d40206011e0081801580206004600818013802060996008182c580206012a008182cc8020600b200818230802060966008182888020602a20081827080206029a0081806881b1200f70417003dc143400f70519003dc132c00f7080f003dc1cac00f7058b003dc025400f7057d003dc166400f70461003dc12cc00f70511003dc118c00f70513003dc073400f701d1003dc240c00f70079003dc108c00f7061f003dc0eac00f703bd003dc145400f701ab003dc02c400f700df003dc04a400f70121003dc107400f703b3003dc1b2400f7035b003dc194400f703ad003dc105400f70377003dc216409c10079820c801e60a1a00798220801e6068e00798213801e608c600798289801e6096a0079828b801e607a20079820f801e6072600798038801e605660079815f801e6053e00798151801e6054e0079832b801e6065e0079819e801e6067e007981ae801e60d920079836a801e60c9a007981aa801e60c8203988038c106400e304410038c132c00e304610038c12cc00e305110038c118c00e304b50038c138400e302ff0038c018400e300a10038c0f6411e50045807580116005e004582868011600460045822080116068e0045801580116004e004581f1801160a32004582138011609960045845380116101e0045839580116012a004583968011602a200458022801c60a1e007181e1801c6077e0071828b801c600e20079817b801e6056607fe8038c145400e305e70038c132c00e3058b0038c15f400e304950038c166400e300590038c118400e304b30038c144400e304e10038c20fc00e309410038c15cc00e3004b0038c013c00e3011b0038c034400e308310038c238c00e3021d0038c1b1400e305c90038c08cc0fb1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x135803d804d60c3a013581fa804d60a1a013580e8804d6083201358213804d60b160135802c804d60a2201358231804d6096a013580a8804d60a2e013581e8804d6025e013581f2804d605f60135847a804d607b601358026804d6000201358406804d6010e01358178804d6017a013581f7802ca025f05110097c12cc025f04950097c1664025f04cb0097c203c025f072b0097c162c025f05170097c2344025f07c50097c0fd4025f00590097c0ffc025f012f009ac1514026b004d009ac1fbc026b0087009ac0234026b00bd009ac096c026b066b009ac1614026b0589009ac02c4026b01e7012a404be0882012f8159804be068e012f8265804be101e012f8395804be0b16012f824a804be08c2) (ReplayFast.packedGroup 2 0x9cc06ac02730423009cc1cac02730095009cc03e4027300c5009cc162c0273057d009cc166402730903009cc2354027300b1009cc15b4027300bb009cc1dec027306ff009cc106c0273040901d6404d608c20135824a804d6101e01358395804d609960135804a804d603aa013580e6804d601f20135809b804d6018a013581f9804d60e5a))))
def a9 : List (Nat × Nat) := [(34,0x80838019a0be05c02b813c09c03f018008003b01800bc03e00f), (56,0x70033c19a0c005d82b81500a004e026411c08003881b80c004001f00ec06002f00d0040014006), (60,0x2020ff07e03b81c00cd06002e015c0a8050026411c071035018009c04001d80e006002f0130040014006), (61,0x3801800b705702b013c09c03881bc0c004001d80dc06002f013008003e00e), (64,0xe006002b015007d03c818008003b01b80c005e02a010807c03a00f), (73,0x5402700fc07d037018009c03b01b80c005e02a014808804001f00e8048014006), (76,0x7903341780ad055028811807203500b00520250110048014006), (82,0x2a013808003e81c80e206e03501a00c804c01f00ec06e03001600a404c024011008003e01d0090040014006), (85,0x7c83a01c00cf06683001760ad055028413c09c0488238108060024010004000a), (120,0x1a00cd0580288140099049024411c010), (124,0x15c09e04e01f80d406002700ec06e03001780a804c02000f807402400e), (142,0x4a413c09c03e81c80d406603200f8076037011008003e01d0090038014006), (151,0xfc07c838019e0cd06002ec15a0aa054027813808003d01c40de06a033018008003e01d80c004c02000f804001c00a), (154,0x10107e038019a0c005d82b815009e04e01f80e206f0300100076030017808003e00e), (156,0x3880fd07d03e01d80bc05702a013c09c04001f80f207203881a80cc06002700ec06002f014808804001f00e804801c006)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b781f9806de05d601b7830a806de075a01b781ad806de06b201b78364806de0c5a01b781c780eca0367058b00d9c03f4036700ff00d9c08a40367094300d9c10740367011b00d9c0ecc0367040b003f406a6017e01a982b9806a601e601a9807f802c200f30441003cc075400f3050d003cc0d1c00f301d1003cc073400f30417003cc106400f3047d003cc146400f30427003cc132c00f3080f003cc1cac00f3058b003cc025400f3057d003cc12cc00f30511003cc118c00f30513003cc054400f30517003cc0f4400f3041f003cc0e4c00f3013f003cc138400f3061d003cc0acc00f3017d003cc0fcc00f300c5003cc04dc00f308d1003cc1f5400f3007900d4c01340353019b00d4c0634035300bd00d4c04a40353007f00d4c0484035305b301094066e083e019b823e8066e0822019b80d68066e0a16019b832d8066e054e019b81cc8066e0c2e02c880c6c1384031b04cb00c6c144c031b04b500c6c02c4031b07fd00c6c0fbc031b03dd00c6c0014031b02eb00c6c142c031b082300c6c196c0d25007980ea801e60a1a007980e8801e6039a0079820b801e6088200798230801e6096600798288801e608c60079825a801e600f2018d83f88063607b207d880bec054402fb00f300bec236402fb00fd00bec108402fb03b300bec102c02fb06c900bec01fc02fb035500bec181402fb03e90167404fe017e013f8241804fe020200f2809ac0114026b003d009ac1464026b0427009ac22cc026b04cb009ac229c026b080f009ac1cac026b058b009ac0254026b072d009ac1254026b0599009ac0164026b0461009ac12cc026b0511009ac118c026b04b5009ac0544026b0135009fc03bc027f00fb009fc03f4027f0229009fc0984027f0087009fc0fa4027f004b009fc0134027f004f009fc046c027f047d009fc04fc02fb050f00bec0f0c02fb03bf00bec0dfc02fb051500bec145c02fb05e700bec086c02fb013900bec1a9402fb021d00bec1fa402fb040700bec138402fb041100bec142c02fb037100bec0d2402fb038300bec0bdc02fb044100bec19b402fb08d300bec0a9402fb02a100bec242c02fb03df032b404fe007a013f8453804fe101e013f8396804fe0e56013f80a8804fe008a013f824a804fe00b2013f8459804fe0996013f804a804fe026a013f8077804fe01fa013f8043804fe0236013f8114804fe01fe013f828c804fe084e013f82c5804fe027e017d81de805f612860514809fc1064027f003d009fc229c027f080f009fc1cac027f0151009fc0114027f0495009fc0164027f08b3009fc132c027f0095009fc04d4027f00ef009fc03f4027f0087009fc0134027f03e9009fc0404027f00ff009fc03ec027f0519009fc109c027f072d009fc1834027f058b009fc1664027f0461009fc12cc027f0511009fc144c027f04b5009fc145c027f03d1009fc120c027f0393009fc1384027f030d009fc1874027f013f00bec0fcc02fb00c500bec031c02fb087700bec0f8402fb009900bec02cc02fb00b100bec153411e5013f80a8804fe0996013f8407804fe0e56013f804a804fe01de013f8080804fe092a013f82cc804fe0906013f8270804fe0c3a013f820c804fe00b2013f807e804fe010e013f8026804fe0106013f8205804fe01fe013f807d804fe0a32013f8396804fe0c1a013f8230804fe0966013f8288804fe08c6013f8289804fe096a013f81ff804fe11b2013f809f805f60842017d8499805f60fda017d81d9805f607be017d8322805f61046017d8170805f606fa017d82f9805f60c6e017d8323805f605ca017d8189805f605aa017d8314805f60c6a017d80be806361086044080bec0ffc02fb02b300bec0cdc02fb033500bec0d2c02fb042d0313404d60a3201358213804d6099601358407804d60e56013582c5804d6012a01358396804d6092a0135802c804d608c201358259804d60a2201358231804d6096a013580a8804d6026a017d8287805f60786017d81df805f60a2a017d828b805f60bce017d809c805f609c2017d830e805f606e2017d80a6805f607b6017d8443805f6009a017d8406805f607e6017d8043805f605d6017d80a5805f6017a017d81f7805f60882017d8000802ca029b050f00a6c1444029b04b300a6c1184029b049500a6c132c029b080f00a6c1cac029b072d00a6c1454029b05e700a6c04e4029b04e100a6c0dc4029b041700a6c162c029b009500a6c0164029b015100a6c053402fb054700bec031402fb00f300bec20bc02fb013f00bec03f402fb022900bec142c02fb090900bec021c02fb034900bec110402fb011b00bec0bdc02fb021d00bec10440705014d828a805360bce014d826580536101e014d8395805360b16014d804a805360afa014d824a805360b32014d802c8053608c2014d8259805360a22014d80a880536029a017d80ee805f603b2017d8481805f611ce017d8059805f60162017d80d3805f60fb2017d82b6805f60a9a017d83b9819aa029b051100a6c12cc029b046100a6c1254029b04cb00a6c203c029b072b00a6c1cb4029b051500a6c179c029b013900a6c1384029b061d00a6c143c029b058b00a6c0254029b03ff00a6c04fc029b03f300a6c04dc029b014b00a6c1104029b08d300a6c1e8c029b07a504754052e06e2014b81598052e05ee02ec809fc1664027f0059009fc0544027f08d9009fc08cc01f1013982c5804e6012a013982cc804e600b2013980a8804e6017e013982b9804e60b7601398079804e611b201398443804e611ce0139807d804e601fa013984998021a026b0519009ac109c026b04cb009ac203c026b072b009ac162c026b0095009ac1cb4026b0495009ac0164026b0461009ac12cc026b0511009ac118c026b04b5009ac0544026b01d5009ac0734026b01d1009ac01ec026b03f5009ac1874026b00f9009ac0fcc026b0135009cc0eac027303bd009cc0ddc02730515009cc06ac02730139009fc0f6c027f004d009fc2034027f0087009fc0bac027f00bd009fc0fbc0161) (ReplayFast.packedGroup 3 0x60d00bec162c02fb046300bec144c02fb04b500bec145c02fb03d100bec04fc02fb039300bec138402fb019b00bec187402fb01f900bec19d402fb00b100bec1ff402fb041500bec100402fb03ef00bec15d402fb03dd00bec0bac02fb02bf00bec0fcc02fb02e300bec05f4037702b500ddc0b0c037706010186405f602fa01bb83f8806ee0d9a01bb8301806ee064a029c80dbc1e4c0fdd00798220801e60a3200798213801e6099600798407801e60e56007982c5801e6012a00798396801e608c600798289801e602a20079820b801e603aa00798286801e600f201b78211806de0c3e01b781d5806de077a01b7828a806de035601b780d4806de09c201b781bb806de056601b780d9806de01e6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1bb84a1806ee035601bb8103806ee03f201bb80d4806ee016201bb820a806ee09c201bb81f7806ee0aee01bb8175806ee07e601bb846c806ee0baa01bb83e88070202fb015100bec132c02fb080f00bec1cac02fb009500bec01e402fb00ef00bec03fc02fb020300bec110402fb080100bec106402fb047d00bec146402fb042700bec1cb402fb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x798259801e60a22007980a8801e607fe0079820c801e600f2017d8077805f61002017d8101805f601fe017d8114805f602fa01bb8211806ee0c3e01bb81de806ee0a2a) (ReplayFast.packedGroup 0 0x798220801e60a3200798213801e6099600798407801e60e56007982c5801e6012a))))))
def a10 : List (Nat × Nat) := [(60,0x80838019a0c005f02ec1700ae054028013c07e038818008003c01d80c005e01f00d006002000e), (154,0x80838019a0be05c02b813c09c03f018008003b01800bc04001f), (156,0xb705702a013c09c04001f40e807201d80dc06002f01680a404402000f807402400e), (159,0x5701f40e203e01e00ec06002f01680a404c00e), (165,0x3c419a0bc05682a812202c), (166,0x3e01c00cd06002ec15c0a804f027010007e03e81c00de06002000ec06002f010007c01c006), (198,0x9403e41c00d006783341800bc05502a011806803001000700300160098030007), (205,0xf907b03801800b805002440e20690300100052018), (212,0x5702a00d003e01d80e006002f01680a404c00e), (217,0x12f07f83e81f00ee05f02dc15009e04001f80f207101f00dc060029013007c03400e), (219,0x4c0160088024010006802800c004)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6430070c18fc070500d581a6803560bf200d582ff81fda008b08b30022c00f4008b04cb0022c229c008b080f0022c1cac008b058b0022c0254008b057d0022c1254008b05990022c0164008b04610022c12cc008b01510022c0ffc008b0045006ac04d401ab050f006ac038401ab00f7006ac0fb401ab0091006ac023c01ab0441006ac11f401ab01d9006ac05f401ab00f3006ac236401ab03f5006ac15cc01ab01a9006ac069401ab00fd006ac040401ab012d006ac08dc01ab0231006ac0354041f05c10107c04ec041f00d30107c216c041f00150107c0134041f04150107c1e8c038900f7809a803de01c200f78287803de084e00f78265803de101e00f78395803de0b1600f7804a803de0e5a00f7824a803de00b200f78230803de096600f78288803de02a200f78107803de01de00f78472803de01fa00f7807b80846046e0211811880846026e0211804180846010e0211828b808460cbe021184438084604da02118025808460c3e021181bc8084607920211823e8084611c602118108808f609c2023d811d808f607ca023d846f808f605b2023d8009808f6103e023d81ee8011a047704e1011dc203c0477072b011dc125404770059011dc03f404770087011dc012c0477047d011dc1cb404770599011dc118404770511011dc110404770801011dc05f4047702f7011dc0aac047702e9011dc184c1071021180a88084600b202118443808460b160211804a808460b32021181fa80846108e021182dd808460352021180d181f62041f050f0107c132c041f080f0107c1cac041f00950107c109c041f04950107c0164041f090d0107c1434041f03450107c0384041f058b0107c1664041f04610107c12cc041f05110107c118c041f04b50107c0544041f03ff0107c075c041f01db0107c0724041f03f30107c02fc041f00c50107c04dc041f01d90107c1384041f04410107c1874041f03710107c234c041f01e70107c0774041f05170107c197c041f03c9047d4079e0b1601e781ed8079e009a01e780008079e101a01e780438079e05d601e7805e8079e07de00b280eec162c03bb08d300eec23f40fb101c980a88072601e601c9846c8072601fa01c981378020a01c3050f0070c109401c304270070c132c01c3080f0070c1cac01c3058b0070c025401c3057d0070c1cb401c304950070c166401c300590070c118401c304b30070c144401c301510070c009c01c300230070c00ac01c304410070c076401c301c90070c0fb401c3008f0070c01dc01c300730070c11f401c3017d0070c034401c307e30070c1b1401c305170070c197c01c303c90070c081401c300e100eec09d403bb0289009040726084e01c98265807260b1601c9804a80726092a01c980e4801e203b303f300ecc02fc03b304e100ecc187403b3037100ecc0acc03b302f7017640726005601c98013807260a1e01c9821380726099601c982c580726012a01c982be80726092a01c982cc8072608c201c98259807260a2201c980a88072603ae01c980758072604e201c980ed80726009e01c9808d80726120601c982ef80726047201c98118807260dd201c9828b807260cbe01c981e48072611c601c983ed807260bd601c983c3807260ee601c9837381bfa026b0425009ac109c026b04cb009ac203c026b072b009ac162c026b0095009ac15f4026b072d009ac1254026b0599009ac0164026b0461009ac12cc026b0511009ac144c026b04b5009ac0544026b0419009ac074c026b03d3009ac0f54026b061f009ac02ac026b00ef009ac03f4026b0287009ac03fc026b012d009ac04d4039303ed00e4c02440393008f00e4c11040393080100e4c06ec0393013b00e4c01fc0393012100e4c22fc0393019900e4c1074039303f300e4c02fc039300c500e4c031c0393050d00e4c066c039304e100e4c0d1c039300b100e4c0634013101bb8212806ee00ea01bb808d809d2026b01d3009ac0544026b04cb009ac203c026b072b009ac0254026b00ab009ac03bc026b0101009ac03fc026b0203009ac03f4026b00fb009ac1924026b061f009ac108c026b0419009ac162c026b072d009ac1254026b0599009ac0164026b0461009ac12cc026b0511009ac118c026b0513009ac2394026b0087009ac1084026b0237009ac04dc026b004b009ac0134026b047d009ac04d4037703ad00ddc10540377037700ddc07e4037704e100ddc06840377084700ddc16ec109101358324804d6083e013582cc804d60812013581ad804d606b20135837f804d60c5a013582c2804d60712013581a8804d601620135820880e62015701d30055c1254015700590055c0544015703e30055c00bc015700270055c008c0157002b0055c1434015700ab009ac0fb4026b008f009ac01c408f900ab8011802ae088200ab8017802ae0a1a00ab81a3802ae005600ab8013802ae07c600ab830f802ae084600ab8265802ae101e00ab8395802ae0b1600ab804a802ae0afa00ab8396802ae092a00ab8230802ae096600ab8288802ae0a2600ab825a802ae02a200ab81ff802ae00f200ab81f9802ae017e00ab8063802ae026e00ab8270802ae06ee00ab8159802ae05d600ab804c802ae0c0e00ab809a802ae016600ab8055806ee07ba02be809ac1094026b0599009ac02ec026b0283009ac09dc026b0197009ac064c026b06e9009ac1dec026b06ff009ac1024026b05ad009ac1eac031d00ab8265802ae016200ab83f2802ae082200aa803cc054400f3088d04a44011611660045801e8011609960045845380116101e00458395801160b160045804a801160afa0045824a801160b320045802c8011602a20045828c80116008a0079809a801e607da00798048801e6011e0079823e801e600f201bb8287806ee078601bb81df806ee0a2a01bb828b806ee0bce01bb80be806ee017e01bb80d2803ca02fb044100bec0d3402fb046300bec12d402fb04e100bec187402fb02b300bec0bdc02fb014b00bec03c402fb06b900bec0b8c02fb05f700bec0a8c0cad) (ReplayFast.packedGroup 3 0x6c50083c10840775010382658040e0966010382888040e08c2010384818040e0a32010382c58040e0b320103802c8040e0206010781da8041e0776010782058041e0842010783628041e11a2010780a18041e028a010780a38041e0fb20107833b8041e0166010782a6821da020704cb0081c1184020704b30081c1074020703870081c24bc0a2900f780e6803de07ea00f78423803de090e00f7806f8212a01c3060d0070c118c01c305130070c12d401c303f70070c040c01c301090070c041c01c304e10070c143c01c304410070c187401c303710070c0acc01c3014b0070c0d3401c302e90070c0b9401c302e30070c181c01c306090070c18ec01c306570070c0b7c01c300d50070c0c3401c3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x270081c1464020704cb0081c203c0207072b0081c162c020700950081c1cb4020705990081c0164020704610081c12cc020705110081c118c020705130081c0544020704170081c0734020701d10081c240c020700f70081c13840207061d0081c22d4020705170081c040c020f01eb0083c0a64020f00b10083c1454020f01470083c0e1c020f) (ReplayFast.packedGroup 0 0x81c00bc0207050d0081c00ac0207))))
def a11 : List (Nat × Nat) := [(34,0x2020e006682f81700ae04f02700c004001d80c005e01f), (60,0x2dc10007f03700ec07003701800bc054026010007c03a00f), (85,0x7e83e41c00cd06002ec15c0a804f027010007f038818008003b01800bc03e00f), (106,0x1e20cd056825c122087), (112,0x7003341800be05d82e016e06002000c405e029), (123,0x2a00e407103780f007003001780b4054029013008804001d00d0048014006), (129,0x80038019a0c005f02ec15007e03881bc0c004001d80c005e02a010007c03a00f), (154,0x2020e006683001760b805702a013c09c03f81c40c004001d80c005e01f), (190,0x3c41c00cd06002ec1400990300100058010), (221,0x2fc0b704001fc0dc03e01b808403e017), (228,0x15c09e03f81bc07803b01800bc054026010007c03400e), (236,0x3c41c00cd06002ec12206002000ec05e02b), (238,0x34015009e04e02400fe07d03d01c80e006f03501980c004e02600f807603701800a404c022010007c03a0120088038014006), (243,0xec06682f015a0aa054028813c09201f00dc06002c014809804001f00d004401c007), (285,0x9783e01e20ec07003341800bc05d82e015c09e04e02000f206e030010007c03b01800b0054029010007c02000e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf98210803e602a200f98459803e6007a00f98265803e6092a00f982cc803e6114e00f98407803e60e5600f9804a803e60e5a00f98070803e601d600f9809f803e6008a00f9803d803e6011e00f9823e803e601da00f98077803e601fe00f9807d803e6012200f98220803e607da00f9828c803e60b1600f9802c803e608c200f98259803e607fe00f9807c8042605320109811f804260a2a010981c380426033601098058804260b0a010982ba80426036e0066807cc03ac01f3003d007cc229c01f308b3007cc132c01f3080f007cc1cb401f300e1007cc054401f3072b007cc025401f30495007cc011401f3007b007cc023c01f3047d007cc03b401f300ef007cc03fc01f30203007cc024401f30441007cc0fb401f30519007cc162c01f30461007cc12cc01f300f90084c1434021301030084c0e1c0213019b0084c02c4021307fd0084c1a1c021305750084c1e441171010381148040e01fe010382658040e0b16010382308040e0966010382888040e0a2a010380d58040e1286010380588040e040e0902807cc00f401f308b3007cc132c01f30151007cc125401f30599007cc03ac01f308a7007cc203c01f3072d007cc038401f3007b007cc024401f30441007cc011401f3008f007cc11f401f300ed007cc200401f3072b007cc025401f300ef007cc0fb401f30519007cc016401f30463007cc144c01f304b5007cc23a401f30071007cc145401f301b3007cc1fc401f306cd007cc0f6401f3060b007cc0a8c01f30603007cc0c94053900ed828c803b6099600ed8407803b60e5a00ed8070803b60e5600ed82c5803b6012a00ed82be803b60b3200ed802c803b608c200ed8259803b60a2200ed8231803b60a2600ed825a803b602a200ed820b803b603aa00ed80e6803b603a200ed8286803b6020e00ed8474803b60a2a00ed80d5803b6053200ed82f3803b6012e00ed849d803b6083a00ed8104803b6077600ed81da803b6084200ed8205803b60d9200ed8468803b600fe00ed8201803b604b600ed835281f6a00f700eb003dc00f400f70519003dc229c00f708b3003dc132c00f7080f003dc1cb400f700e1003dc011400f7072b003dc162c00f70095003dc125400f70599003dc016400f70461003dc12cc00f70511003dc144c00f704b5003dc054400f7007b0076c03bc01db00fb0076c03f401db00ff0076c08a401db00830076c021c01db040b0076c013401db011b0076c03b401f30421007cc0c4401f3030f007cc0e8c01f308bf007cc145c01f300bf007cc031401f300c7007cc21dc01f304e1007cc0f8401f30099007cc02c401f300b3007cc153411e500ed828c803b6099600ed8407803b60e5600ed82c5803b6012a00ed8396803b6092a00ed82cc803b60a2600ed825a803b602a200ed81dc803b6071a00ed81c3803b60a2a00ed80d5803b6128600ed80d4803b6016200ed814c803b609c200ed82c2803b60a2e00ed830e803b6104600ed837f803b6081203ae803dc03ac00f7003d003dc146400f70419003dc229c00f708b3003dc132c00f7080f003dc1cb400f700e1003dc011400f7072b003dc162c00f70095003dc125400f70059003dc118400f704b3003dc144400f70463003dc144c00f704b5003dc054400f70417003dc075400f701cd003dc074400f7007b0076c143401db00f90076c0fd401db061d0076c041c01db03f30076c031401db01370076c22d401db00ed0081c1514020703db0081c01340207080d0081c021c0207008d0081c02f4020701090081c1104020703470081c040c023b01eb008ec0a64023b00a3008ec06340a29010382658040e101e010383958040e0b160103824a8040e0b32010382598040e0a22010384688040e0f8a01028084c0fd4021303e50084c0004021302fb0084c02cc021303ef01784040e07ea010382658040e101e010383958040e0b160103824a8040e0b320103802c8040e07fe010383f78040e025e010383358040e0a2a010382c28040e035600b08076c143401db04cb0076c203c01db072b0076c162c01db057d0076c1cb401db04950076c166401db00590076c118401db04b30076c144401db09030076c042401db00b10076c02ec01db00bd0076c047401db040d0076c17b401db01b90076c1e2c01db08ef0076c1b940f3d00eb801e803ae0a3200eb8453803ae116600eb8265803ae101e00eb8396803ae01c200eb8022803ae0e5600eb82c5803ae012a00eb82be803ae092a00eb82cc803ae00b200eb8230803ae096600eb8288803ae08c600eb8289803ae096a00eb80a8803ae07c600eb8017803ae004e00eb8011803ae005600eb8286803ae020e00eb8075803b607da00ed8047803b600e600ed823e803b611d200ed828a803b6053200ed80d5803b60bce00ed8038803b6127600ed820b803b6039a00ed820e803b6077600ed8210803b201d708a70075c203c01d7072d0075c00bc01d7050d0075c041c01d700230075c110401d703470075c00ac01d700270075c0f8c01d705190075c132c01d700e10075c1cac01d7058b0075c025401d7057d0075c125401d705990075c118401d704b30075c144401d704630075c144c01d704b50075c054401d703ff0075c040c01d703f30075c02fc01d700c70075c04dc01d700eb0107c1384041f061d0107c0acc041f00990107c0424041f00b10107c02e4041f00a50107c0a64041f05150107c23a4041f047d0107c0b6c041f05670107c012c041f00570107c0f74057d00a582c5802960b3200a5846880292021305190084c132c021304610084c12cc021305110084c118c021305130084c12d4021304110084c06ac021308f30084c14540213056d0084c23a4021303870084c11f40213039d0084c001c0213041b0084c1dec0165010384078040e0e5a010380178040e0a1a010380838040e0056010380138040e0e56010382658040e092a010382308040e0966010380818024a020f05190083c118c020f05130083c12d4020f05170083c187c020f08b50083c1acc0d99) (ReplayFast.packedGroup 3 0x419008ec132c023b0463008ec144c023b04b5008ec0a64023b01c7008ec1454023b08e9008ec0e1c023b050d008ec0ee4023b019b008ec102c023b07fd008ec07dc023b007f008ec0f74023b0175008ec0fa4023b050b008ec196c05950109823e8042608820109828c8042609960109804a8042608c60109828980426096a0109800780426083e0109847480426070e01098286804260772010980cd804260d0e01098205804260a160109803f804260cfe0109832d8042607d20109830b80b3a001f04cb0007c162c001f04b30007c1444001f05150007c06ac001f05e70007c250c001f00b10007c1ff4001f06750007c085c001f02070007c15dc001f03dd0007c059c001f07c30007403e60466))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf9801e803e6114e00f9824a803e600b200f98407803e60e5a00f98265803e60e5600f9804a803e601c200f98022803e601d600f9803d803e607da00f98047803e6012200f98220803e608fa00f98076803e601de00f9807e803e6040600f9807f803e6084200f9808e803e6046600f98114803e601f2010982a380422023b047d008ec1464023b) (ReplayFast.packedGroup 0 0xf98459803e602a2))))
def a12 : List (Nat × Nat) := [(7,0x1780b804a01f00e006002a010007d03881b80d406002000dc06002600c004000c004), (61,0x38019a0be05c02b813c09c03f01c40c004001d80bc04001f), (82,0x2a013808003e81e80e407103701a80d004c01f00ec06e03001600a404c024011008003e01d0090040014006), (117,0x38019a0be05c02b813c09c03f01c40c004001d80bc03e00f), (118,0x10007003341800be05d82e015c0a804f02640fc071037818008003b017807c03a00e), (124,0xe006682f81700ae04f02700fc07d03d81c40c004001d80bc03e006), (129,0x4bc1f00e006002a010007103501800800370180098014006), (131,0x80038019e0cd06002f81760b703f01f00c0040)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa581d380296081600a5831d80296010600a582078029606c200a5805e80296120600a5835b802960fca00a581a48142a012705190049c203c0127072b0049c162c012700950049c15f40127072d0049c0164012701510049c1084012701370049c0edc012703bb0049c03cc0127040b0049c1074012703870049c03f40127012d0049c0484012705150049c020c0127004b0049c179c012703ed0049c02440127047d0049c069402f90081828c802060a1e0081826580206101e00818395802060b160081804a802060e5a0081824a802060b320081802c8020608c2008182598020602a20081801780206004e0081801180206005600818286802060882008181a28020606f6008180838020603b20081803d8020609c2008180408024e117e009383628024e01a2009380478024e009609408040c1384010305190040c143c0103002f0040c14340103037b0040c00ac010300270040c132c010300950040c1254010305990040c0164010304610040c12cc010305110040c118c010305130040c0544010304210040c0eec010303870040c1454010300810049c211c012708b70049c013c012709410049401ee06e2007b817b80e02001b003d0006c229c001b08b30006c132c001b080f0006c1cb4001b00e10006c0114001b072b0006c0254001b057d0006c1254001b05990006c0164001b04610006c12cc001b05110006c118c001b05130006c0544001b007b0006c074c001b00a50006c03bc001b02870006c03fc001b02610006c03ac001b05170006c187c001b00ed0006c22fc001b00bf0006c1384001b00f90006c0a5c001b05150006c2264001b06490006c0e94001b06630006c0d6c001b062d0006c0e24001b039d0006c0e6c001b067f0006c1044001b03510006c142c001b07fd0006c003408f900f9828b803e60c3e00f980e9803e6099600f98395803e6012a00f98077803e6050e00f98212803e608c600f98289803e6026200f98472803e604f600f9828a803e6011e00f9820e803e6113200f98324803e608fa00f981d2803e60cc600f981cd803e606b600f981a8818b201db05170076c074c01db04cb0076c025401db00ef0076c04b401db00fd0076c162c01db04210076c04ec01db08990076c046c01db05150076c0a5c11b900eb80e9803ae084a00eb82c5803ae012a00eb82cc803ae00b200eb80a8803ae084600eb8118803ae052a00eb845f803ae0db200eb813d803ae11a200eb8063803ae032e00eb80c9803ae041600eb83ed803ae031600eb82f78094a014b01d30052c132c014b080f0052c1cac014b00950052c1cb4014b04950052c1664014b00590052c118c014b05130052c12d4014b01510052c0f8c014b002f0052c009c014b00230052c00ac014b050d0052c1104014b03470052c029401d705170075c187c01d700eb0076c22fc01db03f30076c02fc01db04e10076c0acc01db03770076c0bac01db06150076c182401db06b50076c198c01db063b0076c0d6c01db03590076c18b401db03910076c0ca401db00ab0076c0a5c01db05150076c0e7401db039b0076c18f401db0631019d402ae096a00ab8289802ae0a2200ab8259802ae08c200ab8265802ae005600ab8013802ae004600ab8220802ae02a200ab80e9802ae092a00ab82cc802ae101e00ab8395802ae012a00ab802c802ae117e00ab805f802ae09c200ab8159802ae014a00ab828b802ae0c3e00ab81f9802ae018e00ab804c802ae084a00ab82c5802ae015600ed828a803b6035600ed8102803b6016200ed8141809ea01d705170075c074c01d704cb0075c203c01d7072b0075c025401d704210075c08dc01d701370075c226401d706670075c145401d70297008140296004600a5822080296005e00a5828680296005600a580138029607c600a580e980296099600a58407802960e5600a5804a802960e5a00a5824a802960b3200a5802c8029608c200a58259802960a2200a5828980296096a00a580a88029607fe00a5811880296052a00a5845f8029607e600a5805f80296018e00a58270802960c3a00a5815980296013200a58052803ae07da00eb8047803ae00e2047c8052c0a54014b02310052c162c014b057d0052c1664014b00590052c029401d708c10075c251c01d701a10075c15b401d7094b0075c253401d7020d0075c02ec01d706ab02a4401ee007a007b8453801ee1166007b8265801ee101e007b8396801ee01c2007b8022801ee0e56007b82c5801ee012a007b824a801ee08c6007b8289801ee02a2007b828c801ee01d6007b803d803b607da00ed8048803b6011e00ed8220803b608fa00ed8076803e601de00f9807f803e6021200f983fe803e607ba00f9807c804760352011d828b8047609c2011d830f804760746011d84278047606ee011d830b804760ca2011d81d78047605a2011d81ac80476058a062c807cc22cc01f3003d007cc132c01f308a7007cc203c01f3072b007cc162c01f30095007cc03ac01f3072d007cc038401f30151007cc125401f30045007cc01ec01f3008f007cc11f401f300ed007cc03bc01f300ff007cc146401f303ed007cc024401f30441007cc042401f300b1007cc15dc01f303ef007cc04b401f30203007cc03f401f30599007cc200401f30419007cc15f401f30059007cc118401f304b3007cc144401f30513007cc12d401f3013f007cc138401f3061d007cc03e4023b08bf008ec0fcc023b00c5008ec031c023b0099008ec0bac023b004d008ec1054023b0823008ec01fc023b0121008ec07e4023b040f008ec0e34023b05b3008ec0a64023b07d501094042603560109828a80426070e019a807cc03ac01f3003d007cc229c01f308b3007cc132c01f3080f007cc1cb401f300e1007cc054401f3072b007cc025401f30495007cc011401f3007b007cc023c01f3047d007cc03b401f300ef007cc04b401f300fd007cc146401f3058b007cc15f401f30059007cc108401f300f90084c01340213007f0084c04840213040b0084c10740771) (ReplayFast.packedGroup 3 0x8d30052c079c014b07a30052c029401a305150068c053401a300d10076c020c01db00870076c102c01db004b0076c0ed401db03b70076c11f401db038d0076c0e3c01db03a70076c0ea401db063b0076c18b401db06090076c194c01db0605030c403460bce00d182c5803460afa00d1805e80346024e00d18068803b6024200ed82e6803b6042a00ed8481802c201a3025b0068c02f401a3008d0068c108c01a3058b0068c15f401a305990068c016401a303ff0068c013c01a308770068c246c01a303e10068c062401a300990068c093c01a300b10068c16fc038500a5828c802960a1e00a582658029608c200a58259802960a2200a5828980296096a00a581c3802960d5a00a581dd80296076a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x450052c0034014b00810052c1464014b050f0052c1834014b072b0052c162c014b00950052c1254014b05990052c0164014b04610052c12cc014b05110052c118c014b05130052c12d4014b01510052c105c014b00930052c2364014b03f30052c02fc014b00c50052c031c014b01d90052c1384014b04410052c1874014b03710052c0244014b) (ReplayFast.packedGroup 0 0x52c22cc014b003d0052c229c014b04cb0052c203c014b072d0052c0384014b))))
def a13 : List (Nat × Nat) := [(6,0xe006682f81700ae04f02700e206002000ec05e01f), (61,0x8003c41dc0d006682b4122070), (64,0x10007003341800be05d82a013807e038018008003b01800bc03e00f), (73,0x2000f1077038019a0c005f02ec15c09e03f01f40f606002000ec06002f014807c03a00e), (82,0x38019a0be05c02b813c09c03f01f40de06002000ec05e01f), (85,0x38019a0c005d82b815009e04e02000fe07a038818008003b01800bc03e00f), (117,0xbf05f015007f03e81c80e203b01b80c005e029011007c03a012)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5db0040c24fc010300730040c013c0103011b049a401160bce00458211801160b16004582be801160b32004583628011602fe004580a380116045a004580da8011612860045808d824fa007b0417001ec140c007b04f3001ec0f14007b04ff001ec179c007b04c7001ec06ac007b0427001ec203c007b072b001ec162c007b057d001ec053c007b061b001ec1244007b0599001ec13ec007b045f001ec13f4007b04af001ec1174007b0421001ec04dc007b0235001ec08cc007b0029001ec00ac007b0555001ec00b4007b093b001ec13dc007b041d001ec1734007b0209001ec0ecc007b01e1001ec1b24007b040303df400a607c600298263800a60b1600298279800a60ab60029800f800a60052003d821e800f609ee003d81a3800f6005e003d826e800f605e6003d8159800f6063e003d815e800f605ae003d81ee800f608f2003d83fe800f60ace003d8025800f60172003d81f68015a005f05730017c19a4005f00df0058400ae0466002b811a800ae0e56002b82c5800ae0afa002b80a7800ae0e5a002b82cc800ae004e002b8039800ae009e002b808d824d2004f05e70013c06ac004f058b0013c24ec004f093d0013c0824004f05770013c1ba41209002381fa8008e0ae6002382438008e037a0023806f8034a001b08b30006c0544001b003d0006c12d4001b04630006c1444001b04b30006c1184001b04950006c229c001b04cb0006c0164001b05990006c203c001b072b0006c1cb4001b057d0006c0254001b058b0006c0384001b00450006c00340047050f0011c0204004700a50011c145c0047061f0011c0dbc004700230013c009c005708d90015c0fcc005700bf0015c0314005700c70015c0764005704e10015c1104005700910015c234c005701e70015c1e9c0057002b0017c2394005f029b0017c107c11f5002b8287800ae0996002b8230800ae0966002b8288800ae082e002b80ef800ae03b6002b8286800ae0fb2002b8481800ae0d22002b8208800ae0162002b805e800ae0106002b80cb800ae0326002b8374800ae0f82002b82f882412004f05170013c0dbc004f061f0013c203c004f072b0013c162c004f00950013c15f4004f072d0013c1254004f05990013c0164004f04610013c12cc004f05110013c118c004f05130013c0544004f04210013c08e4004f01370013c2264004f03af0013c0ec4004f00f30013c1454004f04090013c0d6c004f03590013c106c004f00fb0013c03f4004f012d0013c18b4004f013b0013c1014004f004b0013c0134004f047d0013c009c005701c90015c1bfc005700690015c020c005706e90015c004c005702690015c16ec0475002784078009e0e56002782c58009e0afa002781f68009e0122002780d2805f20047050f0011c145c0047036f0011c187c004704cb0011c203c0047072b0011c162c004700950011c15f4004705990011c1184004704b30011c1444004704630011c144c004704b50011c00bc004700270011c008c0057002b0049c024c01a3050d0068c110401a304210068c08e401a303450068c0ebc01a303b10068c0d6c01a303590068c106c01a3064f0068c18b401a307f90068c101401a306910068c01ec01a306e90068c104401a304e10068c15cc120900a5828780296099600a58407802960e5600a582c580296012a00a5824a802960b3200a5802c8029608c200a58259802960a2200a5823180296096a00a580a880296046200a580498029611b200a581f980296017e00a5806280296018e00a580ec8029609c200a58220802960c3a00a581b880296012200a584698029603ce00a580528034601de00d1807d8034601fa00d1804180346032e00d180c98242a014b04950052c1104014b00910052c08c4014b050f0052c132c014b00950052c1184014b04b30052c1444014b01510052c0ffc014b01df0052c076c014b050d0052c0d1403b9009382878024e0996009384078024e0e56009382c58024e012a009382cc8024e00b2009382308024e0966009382888024e02a2009380178024e004e009380118024e0056009382868024e0882009381a28024e03b20093845f8024e0d8a0093820b8024e03ae009380ed8024e028e009380a48024e00f6009384818024e09c2009380588024e01a60093842d8024e0b7e07d88040c00f40103000d0040c143c010308a70040c22cc010304cb0040c203c0103072d0040c0384010300450040c118c010305130040c12d4010305190040c0204012705170049c187c0127036f0049c0e8c0127084f0049c1acc012703af0049c1944012706cb0049c0d640127062d0049c0e3c07750081845980206007a0081845380206099600818407802060e5a0081807080206008a008180068020601020093828c8024e0a1e009383958024e0b160093804a8024e092a009382cc8024e00b2009382308024e0966009382888024e08c6009382898024e096a009380a88024e014a009380778024e01f60093807e8024e012600d1845f8034607e600d1805f80346018a00d180638034603b200d1827080346088200d1830e8034606e200d180488034611a600d180f380346010600d1804380346009600d180278034608fa00d1848580346032200d182868034611da00d1847481452012701510049c132c0127080f0049c1cac012700950049c03bc012700ff0049c03f4012700fb0049c1464012704950049c0164012704b30049c144c012704b50049c04dc012700930068c0dec01a306cb0068c143401a300ed0068c03e401a308870068403e602a200f98407803e60e5600f9804a803e601de00f9807e803e6092a00f9802c803e6010600f981b6803e60e5a00f982cc803e60b7600f98270803e60c3a00f98304803e601f2010184898110201f304e1007cc200401f302f70174403b6026e00ed8080803b6101e00ed8395803b60b1600ed82be803b60b3200ed81f6803b6012200ed8047803b608fa00ed80be803b607ea00ed82b9803b601a600ed81208069201a300590068c24cc010d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9383fe8024e12760093827b8024e03fe009381128024e0412009381038024e068e009380f98024e03f20093810b8024e0372009383ed8024e0f96009380c0805e2007b0491001ec1664007b04f3001ec186c007b080f001ec1cac007b04c7001ec140c007b03c5001ec13fc007b01ab001ec00a4007b05e7001ec109c007b0423001ec162c007b057d001ec053c007b0059001ec13ec007b04af001ec1174007b003d0049c2344012700810049c1544012705550049c1ff40127093b0049c051c0127025d0049c1734012702090049c1b14012702530049c1a94012705db0049c062c0fb5002982af800a20103072b0040c162c0103057d0040c053c0103072d0040c1664010300590040c01140103) (ReplayFast.packedGroup 2 0x12b072b004ac162c012b057d004ac1cb4012b004f004ac046c12690093827f8024e0bce009382638024e03560093820c8024e0e56009382c58024e0afa009380a78024e09f6009382488024e095e0093822e8024e07fe0093811a8024e0466009380158024e0042009382a88024e0aaa009380168024e087a))))
def a14 : List (Nat × Nat) := [(6,0x70033417c0b8057027813806002000ec05e01f), (17,0x2a00fa07203881a807803801800b4054029013008804001d00d0048014006), (19,0x1f00a804001f40f207203881a80b403e01e00dc064030014809804401d00b0048014006), (20,0x38019a0be05e02e015c0a8034018008003c01b80c005c02600f807401e00b), (21,0x1c407c02a013808003e81ec0f207203880ec060029013008803e01d009003c014006), (23,0x15006801e00e006002d01500a404c00c), (30,0x101070033417c0bb05c02b815009c03f01f40e206f0300100076030017009803e00f), (34,0x1f00b705402000fa07a03c81c80e203e01d80dc06002a014809804401d00d0048014006), (64,0x3880f8054027010007d03d01e40e407103780ec060029013008803e01d009003c014006), (73,0xe203e01c00cd05702a013808003e81ec0e206e03000ec06002e013007c01e00a), (74,0x3880f804e02000fa07903901c4076029011008003e01d00b8048014006)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a50040c032401010095826380256101e00958395802560b16009582be80256029e009583968025609e60095830d802560922009582cc8025600b20095809b80256046a00958119802560102009581f68025601220095818f80256087a009581798025609ba0095800a800ba010304ff0040c179c010304c70040c162c010304fb0040c1244010304af0040c117401030081004ac046c012b0045004ac218c012b043d004ac0884012b0225004ac004c012b00b1004ac161400d5008182f3802060b16008180438020612760081804680206017a0081810480206040e00818058802060b0a008182bb802060d36008180c581f6a008b04c70022c162c008b04f30022c012c008b011b0022c11e4008b08630022c0b5c008b02250022c0c7c008b00b10022c0bcc008b0573026e400ae0052002b8459800ae001a002b8263800ae101e002b8395800ae0b16002b80a7800ae0e5a002b8279800ae0c36002b8281800ae0922002b82cc800ae00b2002b827d800ae095e002b822e800ae0102002b8496800ae063a002b818d800ae087a002b81f6800ae05ba002b8469800ae0056004580228025609f20095817a8025609ba009582b98025600320095835f8025610e2009580058025601860095827a80256012600958058802560822009580398025609fe009581c38025606ae03968049c02ec012700bd0049c21dc010d0045822e80116095e0045824880116098e00458395801160b160045821e8011611a6004583cb80116029e00458396801160a06004582cc8011600b20045827d8011608be0045827e8011609620045820c8011610da004581fa80116008a0093827f8024e070e009384748024e09ee009380bb8024e012600958043802560112009580a280256122e009583628025609ea009581f9802560cfe009581ab8025601960095832580256072e009582098025606c6063a8049c1e5c0127014f0049c1664012700590049c0fa40127004f0049c024c012b06c5004ac0fcc012b00cb004ac176c012b05dd004ac2444012b040b004ac020c012b017300b84024e00b2009380a18024e028a009384858024e032200828022c107c008b02990022400ae09e6002b830d800ae0a06002b8040800ae0636002b81f6800ae101e002b8496800ae087a002b818e800ae0e56002b80a7800ae0922002b82cc800ae00b2002b8263800ae095e002b809b800ae00560093827c8024e05ea0093826e8024e0ae60093800c8024e103a009383348024e010e0093806d8024e01be09328015c08d4005704210015c1244005704f30015c186c005705030015c02040057031b0015c0fb40057080f0015c24b4005704c70015c1cac0057058b0015c10f4005708d30015c0b740057057d0015c053c0057072d0015c0164005704fb0015c117c005704fd0015c12bc0057045d0015c00ac012704ff0049c0e1c0127087f0049c0eec012703b90049c13dc012704170049c102c012701770049c020c0127008d0049c02f4012701270049c05cc0127090b0049c24cc012701210049c16d402dd002b820f800ae0532002a8040c108c010304c70040c203c0103072b0040c162c010304f30040c186c010304910040c1664010304fb0040c12bc0103045d0040c109c010303c70040c0f14010304f90040c13fc010301ab0040c179c0103002b0040c0114010303ed0040c02440103031f0040c10f4010302f30040c1374010305730040c06f4010300b10040c097404a90045802c801160e560045839680116029e00458022802060bce00818211802060afa008182cc80206012a0081804380206127e0081812d802060bae02548015c13fc005705e70015c131c005701ab0015c203c0057072b0015c162c0057057d0015c053c005704f30015c186c005704910015c1664005704fb0015c12bc0057045d0015c08d4005702330015c009c0057004f0015c0254005706e90015c0fb4005700910015c24140057031f0015c10f4005705730015c0bcc09b900298459800a6001a00298263800a6101e00298395800a60b16002982be800a6029e00298396800a609e60029830d800a60a0600298248800a60b320029802c800a609f60029822f800a609fa00298258800a6095e0029822e800a60052002b827c800ae078e002b8496800ae063a002b818d800ae087a002b817a800ae07da002b816e800ae004a002b800f800ae0042002b826e800ae09ee002b82b9800ae0032002b81bd800ae11d2002b827f800ae0bce002b8467800ae005600818438802060186008180398020601620081805d8020602520081843b802060db6008181048048200e701a30039c069c0fb1003d82f3800f60afa003d82cc800f600b2003d8027800f60236003d843b800f61062003d810d800f60fd2003d83b9800f6080e003d82b78061a0057014f0015c1664005700590015c1084005701370015c22dc005703b70015c20740057004f0015c102c0ced00298407800a60e56002982be800a6029e00298396800a6001a00298279800a60c3600298281800a60922002982cc800a600b20029827d800a608be00298459800a6098e0029827e800a6096200298257800a608ba00298014800ae125a002b818d800ae087a002b81f6800ae05ba002b8012800ae003e002b8010800ae09ee002b8474800ae09fe002b80d5800ae0532002b82f3800ae012a002b8015800f6127e003d8040800f6014a003d82eb801120053080f0014c1cac0053014f0014c13cc0053061b0014c140c005304910014c1664005300590014c13ec0053045f0014c131c005304b10014c12bc0053045d0014c109c005303c50014c13fc005301ab0014c179c00530029001ec00f400e700930039c029400e704150039c06f400e701b50039c137400e70073005fc0f6c017f0021005fc1544017f080d005fc10f4017f07fd005fc0bcc017f0147005fc0bb4017f03f30362401ce0e56007382be801ce029e007382cc801ce127e0073803980252014b04190052c108c014b02550052c099403f1) (ReplayFast.packedGroup 3 0x4c70040c203c0103072b0040c162c010304f30040c186c010304910040c1664010304270040c0f1c010303c50040c13e4010304ff0040c06ac010300450040c0fb4010300910040c0c7c0103043d0040c0bcc010304dd0040c0054010300c100174011609fe004582f380116098e00458407801160e56004582c580116029e004583968011609e60045830d801160922004582cc8011600b20045804080116010e0045808d80116008a0095843180256087a0095811080256044a00958009802560162009582c2801aa010300950040c13fc010305e70040c203c0103072b0040c15f40103014f0040c1cb4010304f30040c186c010304910040c1664010300590040c05140103025b0040c1b140103))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x72b005bc162c016f014f005bc1cb4016f0599005bc0164016f045f005bc13f4016f04b1005bc0254016f04ff005bc23a4016f04f7005bc05dc016f0043005bc2084016f0089005bc02dc017f0585005fc0f9c017f0087005fc02cc017f07e5005fc0fa4017f03dd005fc13d4017f0357016640256098e0095820f8025603560095814c801120103) (ReplayFast.packedGroup 1 0x16f04f3005bc186c016f0503005bc0204016f031b005bc0fb4016f080f005bc24b4016f02dd005bc0fac016f0491005bc10f4016f0013005bc131c016f))))
def a15 : List (Nat × Nat) := [(20,0xe006682f81760b8057027813807e03e818008003b018009803e00f), (21,0x1c00cd05f02ec1700ae04f02700fc07d0300100076030013007c014006), (30,0x2b00f805b82000fa079039018007603801b809004402000f80740300170090030014006), (34,0x1f00e005f02ec1700ae054027813808003e81a00c004001d80c005c026010007c01c00b), (57,0xf207203501a4052022009002800c004), (64,0x8083fc1c00be05d82e015c0a804f02700fa06002000ec06002e013007c01c00b), (73,0x9482780fa07201f00f006e022010007c03a01a009003801800a), (74,0xe005f02ec1700ae054027813807d03c81c40c004001d80c005c026010007c01c00b), (82,0x10007d03d01d00e206e03601a0078030), (91,0x7002f81760b805702a013c09c03f01f40e206002000ec06002e013007c01c00b)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4270068c0f1c01a303c50068c13e401a304ff0068c06ac01a301750068c1fd401a301f30068c07f401a301ff0068c021401a3055903fe4031e029e00c782be8031e0b1600c783698031e009a00c7804d8031e0ed6011e8014c0034005305030014c117c005304fd0014c13cc005304b10014c22cc0053080f0014c186c0053072d0014c1834005300290063c1404018f066f0063c0e8c018f084f0063c24b4018f031d0063c0c6c018f06170063c1944018f03f70063c0fb4018f06a10063c0314018f062d0063c0d64018f03af0063c0ddc018f036f017e4031607d600c581c780316058a00c581dd80316077200c58186803160c8a00c583188031607e200c58170803160bf602cc8014c22cc0053000d0014c131c0053080f0014c1cac0053058b0014c15f40053014f0014c13cc0053061b0014c140c005304910014c1664005300590014c117c005304fd0014c12c4005300290062c0fdc018b031d0062c0c7c018b03c70062c0f14018b03ed0062c13e4018b04ff0062c043c018b010d0062c179c018b043d0062c1374018b02d70062c0acc018b04790062c159c018b004b0062c02a4018b00870062c1aa4018b06770062c0f8c018b04f70062c102c018b091d0062c0dd4018b06090174402a6011600a983bb802a601520056805fc01bc017f0773005fc02a400ad004182cc801060d560041812c81a92005308b30014c0034005304c70014c203c0053072b0014c162c0053014f0014c1cb4005304f30014c186c005305030014c1244005305990014c0164005303ff0014c00a4008303f10020c02740083009b0020c0464008301170020c0104017f00c5005fc24b4017f031d005fc0c6c017f043d005fc0fb4017f02dd005fc007c017f0013005fc02dc017f00bf0063c021c018f041f0063c179c018f008d0063c0224018f01450063c01a4018f00470063c029c018f08630063c0a64018f023f0063c13e4018f06c50063c0bd4018f00c1026e40316116600c5800680316098e00c58407803160e5600c582c580316029e00c58279803160c3600c58248803160b3200c5802c80316084e00c581e380316078a00c5827c8031609fe00c580d5803160bce00c5843180316044e00c5805b8031607da00c5804880316063e00c5821e8031605e600c5826e803160ae600c580de80316002a00c580608035a016f0227005bc088c016f0221005bc117c016f0491005bc12c4016f0087005bc1aa4016f03e3005bc157c016f055b005bc007c016f04f7005bc01ac016f043d005bc1614016f0567005bc0d1c016f0669005bc11e4016f04dd005bc0b5c016f02f3007840106098e00418407801060e56004182c5801060afa004180a7801060e5a00418279801060c3600418281801060922004182cc8010600b20041827d80106095e0041822e80106016e0041849680106063a0041818d80106087a004181f68010605ba0041805f801060bce0041802080316119e00c5827c8031605ea00c5826e80316003200c580628031e046600c78061821c2018b05730062c179c018b041f0062c1f64018b00730062c06fc018b00cf0062c036c018b00dd0062c089c018b06db0062c1a8c043100bf8396802fe0c1a00bf8281802fe08be00bf827e802fe096200bf827f802fe070e00bf842a802fe061a00bf8162802fe058e00bf8316802fe072e00bf81cd802fe075200bf8325802fe077600bf81dc802fe0d1200bf842b80c4a008304190020c131c0083058b0020c15f4008304910020c1664008300590020c13ec008304af0020c11740083041f0020c06ac008302990020c179c008309350020c218c008308cf0020c168c008302670020c0204008100b78263802de0b1600b782be802de0b3200b7827d802de095e00b7822e802de084e00b781e3802de078a00b7827c802de09fe00b780d5802de0bce00b78431802de04ce00b78015802de010200b78481802de008200b782d1820c2010304230040c08cc010301b5012a401060f1e0041811280106045e004182c5801060fb20041848180106081a004180dc801060f1a004180568010603e2004182168010602c2059c8015c15b40057057503c3400a6116600298006800a6098e00298407800a60e56002982c5800a60afa002980a7800a609e60029830d800a60a0600298248800a60b320029802c800a609f60029822e800a607fe00298014800ae0102002b80158010607b60041802680106016e0041849680106063a0041818d80106087a004181f680106000200418043801060d86004183b480106011a0041804480106017a004180938010609ba004181fe80106008200bf83fe802fe016600bf8090802fe05ea00bf80af802fe0b9600bf82c2802fe0b6a00bf827c802fe0d5600bf837f802fe02ee00bf80c5802fe0f6e05a0805bc203c016f072b005bc0134016f04c7005bc162c016f057d005bc053c016f04f3005bc186c016f0491005bc1664016f04fb005bc1174016f0427005bc0f1c016f03c5005bc13e4016f04ff005bc06ac016f05e7005bc24ec016f0209005bc02dc017f03ed005fc0244017f031f005fc10f4017f02f3005fc1374017f0573005fc06f4017f00b1005fc2414017f00df005fc017c019d00b78026802de0a8a00b782c5802de029e00b782cc802de00b200b78043802de011a00b7805e802de04b600b78058802de0ffa00b78352802de0b0a00b782b9802de000200b7837f802de0cd600b780c5802de0f5e07ee8040c131c0103080f0040c1cac0103058b0040c15f40103014f0040c13cc0103061b0040c140c010304910040c1664010300590040c13ec0103045d0040c0f7c01030081005bc24b4016f031d005bc0c6c016f043d005bc0fb4016f0013005bc02dc017f04f9005fc0bd4017f04dd005fc15cc017f00c1005fc2074017f0865005fc19a4017f06c5005fc20a4017f0083005fc021c017f00db005fc0364017f076d005fc1df4017f0235005fc102c017f004f005fc01a4017f0043005fc15bc017f07bb005fc05a40d4d) (ReplayFast.packedGroup 4 0x7450028c150400a307570028c1ac400a304fb0028c13f400a307350028c1ca400a301570028c1d2c00a307590028c1d1c00a307250028c1c8400a3071b0028c1d9c00a3070d0028c1d8400a307090028c1d0400a308030028c201c00a305030028c1b3400a305990028c016400a304c70028c034400a303db0028c17d400a307370028c035c00a304f10028c22c400a304270028c0f1c00a303c50028c13e400a304ff0028c06ac00a301750028c1fd400a305930028c179c00a301f30028c07f400a3022f0028c099400a300850028c22ac00a306a50028c0fa400a306ef0028c1ecc00a100d783978035e0d6200d782148035e085600d783458035e09ea00d780ab8035e064600d780aa8035e095e00d782588035e08be00d7822e8035e064e00d780ac8035e0e0a00d7839f8035e0e0e00d783af8035e0e1600d783b28035e0e3200d7838f8035e0e4600d783a28035e0a8200d783ab8035e0e9200d7827d8035e09fa00d7839a8035e0e5200d783a58035e0eb200d783a38035e0e4a00d783908035e0e3600d783b38035e0e1a00d783b08035e0e1200d783a08035e029e00d782be8035e101200d780a28035e027a00d780a08035e084200d7811a8035e046600d781f98035e018200d783ad8035e0e7600d7826e8035e065a00d781b580d9a01a308030068c140c01a304fb0068c13f401a307350068c117c01a304c70068c12c401a307030068c001401a3015d0068c031c01a304f10068c22c401a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1550028c12bc00a304b10028c117c00a3045d0028c0c9c00a301590028c1c1400a3073f0028c1c1c00a3075f0028c1c2c00a307650028c1c6400a3071f0028c1c8c00a3) (ReplayFast.packedGroup 0 0xa3072f0028c10a400a3042b0028c0c8c00a3068b0028c13d400a3))))
def a16 : List (Nat × Nat) := [(20,0xe006682f81760b8057027813807e030010007601f), (21,0xbc81d007803801900a403a005), (32,0x9c04001f40e805b01d808003a014), (40,0x38019e0cd06082f81740ae05402780fc07d030013c076030017008003e01d), (64,0xbe02000fa07403881ac07803b), (84,0x8f82600e803c01c00c8062029010006402c014), (91,0x17907003341820ae04f02700c003e01e00c005c02000f806802c00b), (95,0x8e82600e803c01c00c8062029010006402c014), (98,0x2000ff07d035c17c0b805b82c815c0a8051026412807e), (99,0x67821809e04602280ec06e02900f8038010007), (107,0x3b81c00cf06682e815c09e03e81800bc03c01d80dc05c02000f806801c00b)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3430068c0b2c01a302c90068c1a4c01a302c30068c184c01a306030068c208c01a306570068c203401a302e30175400e60832003982c5800e60afa00398118800e60b320039801c80346006a00d18032803460b0a00d18076803460ffa00d1847980346039600d180da80346010200d18132807d200770491001dc131c00770059001dc166400770153001dc08c400770427001dc00fc007703e5001dc109400770423001dc1064007703d7001dc186c00770317001dc00ec05b9003f81f2800fe0e56003f82c5800fe0e5a003f8212800fe0aea003f8340800fe10a6003f800b800fe00da003f805d800fe04fe003f801f80346016600d180568034603da00d1808c809ea0077072d001dc1cac00770231001dc108c00770153001dc124400770599001dc0164007704fb001dc131c007704af001dc11740077009f001dc00ec01a301190068c219c01a301970068c064c01a3090b0068c1f0401a302590068c062c01a305ef0129400ee0922003b8063800ee004a003b827b800ee0832003b8263800ee0b16003b80a9800ee0b32003b802c800ee09f6003b8257800ee08ba003b8068800ee0b12003b82c3800ee01da003b8059800ee0162003b801d803be006a00ef8479803be0cd600ef80e5803be036a00ef80fd807d201db057d0076c054c01db05990076c02ec01db01290076c1aac01db090b0076c0834024100d182cc80346046200d18263803460b1600d18468803460afa00d1827d8034609fa00d1825880346095e00d1822e8034601a200ed806b803b601b200ed81ee803b6001600ed827a803b6068600ed81ab803b60d2600ed8411803b601c200ed8058803b607de00ed8412803b60c9600ed8190803b606ca035e8070c104401c308f30070c0cac01c304130070c0c840c7500d982cc803660ffa00d980598036611e600d982c280366010200d9812c819aa01af00bb006bc04a401af06db006bc0834024100d181fa80346084600d182cc8034607c200d1801a8034600ca00d181f78034605d200d1817880346082a00d181f9805fa00cb04230032c02cc00cb025d0032c1dec00cb006501294031e02a600c7827d8031e095e00c7822e8031e09ba00c7800c821aa013f072b004fc162c013f072d004fc08c4013f0153004fc1664013f0059004fc013c013f011b004fc225c013f0117004fc21cc013f027f004fc0a0c013f0291004fc00d4013f090b004fc02cc013f058703524014e07c6005384078014e0e56005382798014e0c36005382118014e02a6005382488014e0b320053802c8014e09f6005382578014e08ba0053821e8014e00a6009f816b8027e063e009f81798027e09ba009f80de8027e010a009f800d8027e0f2a009f80188027e0dd6009f80288027e0de6009f813f8027e009e009f82c48027e0d56090a8042c054c010b00590042c21ac010b004f036e4014e07c6005382638014e0e56005382c58014e0afa005383968014e0462005380a98014e084a005382cc8014e00b20053827d8014e095e0053822e8014e08f2005382b38014e0096005380288014e0062005383ca8014e0aea005380038014e00520053802b8014e013a0053808c8014e04fa005383ba8014e04f6005382f68014e039607c68028c054c00a306eb0028c0a040d51002982ba800a6000e00298059800a6017200568002c0034000b045f0002c1244000b04fd0002c13cc000b04b10002c22cc000b05030002c00a4000b072f0002c10a4000b042b0002c1cc4000b07330002c1ac4000b03230002c1b34000b06c90002c001400a305010028c19bc00a303b50028c0edc00a3039f0028c0e8400a3063b0028c0e2c0c590005839780016085600058214800160d160005827a8001602b2000581938001608ba0005822f80016095e00058258800160646000580aa800160d620005827d8001609fa0005839a800160e52000580ab800160e96000583ac800160e8e00058392800160e420005838d800160ece00058386800160ec200058384800160e8200058401800160e0a0005839f800160e0e000583af800160e16000583b2800160e320005838f800160e460005840380016098e000580288001607ee000580028014e0cae0053839b8014e00a6008581f68021601220085804780216087a0085823c80216068e008583f8803c200a703f70029c1cbc00a7068b0029c13d400a704fd0029c12c400a705030029c1ac400a706cd0029c10a400a7042b0029c0c8c00a703270029c166400a700590029c117c00a700d70029c13c400a708b10029c109c00a703c70029c0f1400a704f90029c13fc00a7010f0029c043400a705930029c10f400a704dd0029c0d1c00a707f10029c0acc00a702bd0029c0f7400a7029f0029c11e400a705670029c22ac00a701850029c087c00a5000581fb8001610060005827a800160a060005822f80016098e0005827e800160962000582fa800160e06000580028021602ba008580638021609e20085845880216078e0085827c80216021e0085821e80216068e008583f880216055e0085815e8021605760085816b80aa200a3072f0028c1ac400a304290028c10ac00a3068b0028c13d400a301570028c0c8c00a301550028c12bc00a304b10028c117c00a3045d0028c0c9c00a301590028c1c1400a3073f0028c1c1c00a3075f0028c1c2c00a307650028c1c6400a3071f0028c1c8c00a307450028c150400a307570028c1d2400a304fb0028c13f400a307350028c1ca400a3074b0028c1d6400a307470028c1c9400a307210028c1c6c00a307670028c1c3400a307610028c1c2400a307410028c166400a304c70028c0144010b03ed0042c0244010b008f0042c10f4010b04790042c0d1c010b07f10042c03c4010b02f90042c0bcc010b04f90042c1374010b01ad0042c05d4010b07f50042c15cc010b01bd0042c07dc010b01ff0042c0804010b00cf0042c034c010b03e10042c030c010b02bf0042c1cec010b03dd0042c0a7c010b06390042c1ff4010b07030042c027c0e9d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3b8002800ee084a003b8211800ee084e003b820c800ee07ae003b8407800ee0e5a003b8395800ee001a003b8279800ee0c36003b8118800ee02a6003b8248800ee0b32003b802c800ee09f6003b8459800ee098e003b8257800ee08ba003b8029800ee004a003b827b800ee007e003b804f800ee018e003b801d80366001200d9806880366023200d9843380366032e00d980c980366121600d983e08036604b200d980c5803660bde02528068c162c01a300d1006cc162401b30587006cc03b4016500d182c5803460afa00d180a9803460b3200d1802c80346007200d1806b80362001303f50004c117c001304fd0004c12c4001303dd0004c002401a3000b0068c11e401a304f50068c0d5c01a3) (ReplayFast.packedGroup 2 0xa704910029c166400a702310029c131c00a7058b0029c234400a701530029c016400a704fb0029c12bc00a7045d0029c11e400a705670029c015c00a7006f0029c022c00a700b90029c095c00a706ff0029c1aac00a706fd0029c1ff400a700b30029c062c00a701970029c068400a705870029c02040fb5))))
def a17 : List (Nat × Nat) := [(2,0x70033417c0b8057027813807e030010007601f), (4,0x7c838019e0cd05e02ec1700b705702b414006001700a4022009), (20,0x2a013003801800a404c02000c8058028005), (28,0xa804e02000fe07d03a01c80e203b01b80c0052026011008003e01d00b004802200f006802800c004), (29,0x80838019a0be05d82e015c09e04e01f40e206002000ec06002000f803c014006), (31,0x7101820a804e02000fe07a03880f807803001700a404001d00d004401e005), (40,0x10007f03e81c409e03b010007c034016), (41,0x7002b815009e04e026010007f03e81c40c003b01b80c005c026010007c02c008), (50,0x2a010007d03d01d007803801900c0052026012007401a008), (66,0xac03f81f40e407101d80dc06002d011008003e01d0090030014006), (79,0x1c4054027010007f03e81c8076030014808804001f00e805c024011007802800c004), (99,0xe005702b00fe07d0388180076030017008003e01d00b0044014006), (104,0x54027010007f03e81c80e203b01b80c0052026011008003e01d00b004802200f005002000c004), (107,0x4a40fe07d03900f807803801b80c804c02201000740340160090030014006), (112,0x1e40e606c034019a0c905102200e40710348120052022009002800c004), (118,0x4a413807f03e81c807603801b809804402000f807402c014009002800c004)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3980cb800e60326003983e0800e61216003980c5800e604b202528016c0094005b04f70016c0084005b02950016c131c005b058b0016c15f4005b02310016c108c005b01530016c1244005b05990016c0164005b04fb0016c13f4005b04b10016c12bc005b045d0016c0344005b00390016c0f74005b000b0016c035c005b04f50016c0d0c005b03570016c1a4c005b00e10016c02c4005b05850016c0104005b067d0016c01ac005b01970016c0964005b07c10016c062c04a5000784598001e001a000782638001e101e000783958001e0b16000782be8001e09e60007830d8001e000a000781188001e0846000780a98001e0922000782cc8001e00b20007822f8001e0962000782138001e005a000780038014e009a0053804d8014e010e0053805e8014e024e005380a28014e04b6005380908014e0d8a0053820e8014e040a005381f98014e0cf6005380298015600aa00c7826e8031e00ca00c7821e8031e000200c780f38031e016600c7820a8031e0b0e02548032c0b5c00cb02f3018f4015609fe0055821180156098e005582b980156037a005583f28015601620055812a8015609ea00558208801560836005581ab80e6200a704c70029c026c00a7004d0029c11e400a7000300294001e005a000782138001e1166000780068001e098e000784078001e0e56000782c58001e0afa000782798001e0c36000780028001e0462000780a98001e0922000782cc8001e00b20007827d8001e095e0007822e8001e000e0055827c801560cf60055818080156040a005582f380156063e0055802a8019608f20065816b80196087a00658467801960f36006583d18019600ca00c780438031e10ce00c780468031e032e00c780c98242a00cb043d0032c11e400cb067b0032c179c00cb072b0032c081400cb04f90032c0c0400cb03cf0032c109c00cb04c70032c162c00cb057d0032c1cb400cb02310032c108c00cb01530032c109400cb05990032c016400cb04fb0032c117c00cb04b10032c12bc00cb045d0032c0ffc00cb01170032c238c00cb00650063c002c018f04f50063c031c01df04dd0077c231c01df03f30077c05fc01df09250077c174c11e100c783958031e0b1600c783968031e0ae600c7800c800f200cb043d0032c131c00cb058b0032c13ec00cb04af0032c117400cb00850032c137400cb03710032c0194018f00470063c01b410ed006581f08019600ca00c781f780ba2010b05730042c00640d7d005582be801560462005580a98015600b2005582b38015600960055802080156010e0055843380156032e091a8003c00b4000f04270003c203c000f072b0003c0014000f02310003c054c000f04250003c0034000f04910003c1664000f00590003c13ec000f08b30003c131c000f04af0003c1174000f0007002ac00ec00ab0087002ac031c00ab008d002ac051400ab025b002ac0a0400ab03f5002ac214c00ab06c5002ac1e5c00ab03f3002ac032c00ab01cb002ac020400ab027b002ac09dc00ab05ef002ac083400ab019303e0400ee07ca003b8395800ee0b16003b8396800ee0462003b8211800ee02a6003b82cc800ee00b2003b8027800ee0236003b808b800ee10de003b8469800ee0326003b83e0800ee1216003b80c5800ee0bde003b812c8094a000f00050003c1094000f04230003c109c000f04190003c0f5c000f002d0003c22cc000f000d0003c131c000f080f0003c1cac000f058b0003c13cc000f061b0003c08c4000f01530003c1244000f05990003c0164000f04fb0003c12bc000f045d0003c10f4000f003b0003c021c000f00510003c0234000f008b0003c02f4000f01450003c07f4000f025b0003c1b14000f0007002ac0b5c00ab031f002ac0bcc00ab04dd002ac21ac00ab0573002ac06f400ab00c3002ac006c00ab0255002ac23cc00ab05ed002ac02c400ab009d03ec4001e087a0007827b8001e068e0007820c8001e09f6000782488001e09fa000782588001e095e0007822e8001e07fe0007823c8001e0ace0007802b8001e00d60007837d8001e00aa000781ee8001e000e008580db8021609ea00858203802160d26008583cc80216037a008580708021602f201f0801dc203c0077072d001dc1cac007704f3001dc186c00770231001dc054c00770491001dc166400770059001dc13ec007704af001dc11740077004b001dc013c0077011b001dc11e40077086f001dc0b5c00770193001dc0c7c007702f3001dc1374007701bd001dc02140077001b043c400b6084e002d8459800b6001a002d8263800b6101e002d8395800b60b16002d82be800b60e5a002d8279800b60c36002d8002800b60462002d80a9800b609f6002d8248800b6095e002d801d800b609f2002d833d800b6079e002d8180800b6040a002d82f3800b6063e002d806c800b60aae002d82aa800b6005a00ef82ef803be11c600ef84a5803be127600ef820b803be0bb600ef82e4803be0fa601e2806cc179c01b3072b006cc081401b304c7006cc162c01b3057d006cc08c401b30153006cc124401b30599006cc016401b304fb006cc12bc01b3045d006cc036401df08cf0077c027c01df08670077c065c01df01930077c242c01df07c10077c096401df018b03704036607c600d982c580366095e00d9822e80366087a00d9816b8036608f200d982b380366009600d9843380366033200d98018803660f2a00d982ba80366000e00d983ba8015a00770427001dc22cc0077000d001dc131c0077080f001dc1cac0077058b001dc15f4007704f3001dc186c00770005001dc08c400770423001dc054c00770491001dc166400770059001dc13ec007704af001dc11740077003b006cc008401b30551006cc155c01b30555006cc10f401b308d1006cc014c01b302d7006cc0c7c01b302f3006cc137401b30573006cc06f401b300b3006cc02f401b300df006cc04a401b3025d006cc19dc01b300d3006cc048401b30255006cc065c01b30193006cc030c01b3020b006cc17bc0fb5) (ReplayFast.packedGroup 4 0x5b043d0016c131c005b072b0016c162c005b02310016c108c005b01530016c1244005b05990016c0164005b04fb0016c117c005b04b10016c12bc005b045d0016c1064005b02950016c0bf4005b03f50016c00b40073003b001cc021c0073008d001cc02f400730145001cc096c00730281001cc214c007306c5001cc0fcc007300390029c026c00a700010029c079c00a700b30029c105400a70587012a400e607e60039814a800e60e5a00398395800e60462003980a9800e6084a00398248800e60b3200398257800e608ba003983cb800e60196003980e5800e601020039813d800e60b12003982c3800e60836003982f3800e602320038801dc0a540077072b001dc01340075002d814a800b60e5a002d8395800b60462002d80a9800b60922002d82cc800b600b2002d827d800b6098e002d8257800b608ba002d8010800b6007e002d806c800b6013e002d827f800b6005a005382c48014e0b0e0053820d8014e0bda0053801c8014e013a0053808c8014e0fb2005384338014e036a005380cb8014e03260878801cc13fc007304c7001cc162c007304fb001cc1244007304af001cc1174007300ed001cc1f94007300b1001cc13d400730411001cc0d5c0729002d822e800b6095e002d8248800b6098e002d827d800b6052a002d8010800b6013e002d8396800b60e56002d8118800b60846002d80a9800b60b32002d802c800b6005a0039808c800e610ce))
def a18 : List (Nat × Nat) := [(3,0x101070033417c0bb05c02b813c09c03e818008003b018008003e00a), (22,0x1c4080038019a0c105e02e01620ae054028413c09c04c82400fe07d0388180076030017008003e00a), (50,0x6082f81780b80568264122040), (66,0x54024007003001680a404c02000e804401c008)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15001d40026000a000982128002608460009820c8002607ae0009800380026101e00098396800260e56000980068002609e60009830d800260462000980a9800260922000982cc8002600b20009845980026098e0009821e80026003e000980098002600760009802980026062e000980318002602360009802a800260dee000982c28002609ee00098335800260012006d80368011a00c7043d0031c054c00c700870031c014400c700890031c13dc00c70009002340156087a00558263801560b16005582128015602360055808b801560dee0055835f80156001204f68029c003400a704910029c016400a700050029c054c00a702310029c001c00a7043d0029c004c00a7003b0029c007c00a7080f0029c1cb400a7072b0029c13cc00a7061b0029c108c00a704250029c166400a708b30029c0c7c00a702dd0029c015400a700870029c046c00a700530031c161400c705870031c208400c7066b0031c096400c7027f0031c095400c701e9013d4015607d6005581fa80156087a00558211801560922005582cc8015608be0055825880156011a0055804480156028a0055812d8015600d60055802380156104e00558362801560b12005581f38015607ba0055827a8015607e60055812a8015606ae0055820a80156059a00558176801560586080c8029c0fac00a7043d0029c131c00a7058b0029c109400a704fd0029c12c400a703e90029c046c00a701170029c1bdc00a708d10029c1afc00a704f70029c0f7400a7000b0029c13d400a703430029c0d5c00a702cd0029c1a4c00a706130029c185c00a708230029c209400a703210029c0d9406bd003b826e800ee018208708003c22cc000f000d0003c131c000f080f0003c1cac000f058b0003c15f4000f072d0003c13cc000f061b0003c0014000f02310003c108c000f01530003c1094000f04910003c1664000f00590003c13ec000f04af0003c1174000f0007001dc0fb400770091001dc023c0077031f001dc0c6c0077043d001dc0c0400770427001dc0bcc007704f9001dc0f5c007704dd001dc15cc007701bd001dc00ec00a7002d0029c014c00ab00550031c027400c701190031c01dc00c7009b0031c018c019d00778211801de084a0077806e801de050a0077812f801de00fe0077813d801de04aa007780cb801de0326007780e5801de0bda007782f781f6a00c701bd0031c108c00c704250031c006c00c7005f0031c018c00ef0251003bc0a4400ef0785003bc09ec00ef05ed003bc072c0fb10055820f8015608f200558263801560e56005582c5801560e5a00558059801560162005583f28015607ba005582088015609ea005581ab801560596005581648015606060055830b80e6200a704790029c131c00a7072b0029c162c00a7072d0029c0fa400a701170029c02cc00a707e50029c0f7400a704f50029c0d5c0595002d82cc800b60462002d82b9800b6037a002d801d800b60b16002d80168014e0aa2005382ab802ca00770423001dc037c0077025d001dc033c007700630128400b600ee002d81f1800b6037a002d8048800b60462002d8211800b602a6002d8212800b60b32002d8016800ee019e003b8142800ee04be003b8375800ee04f2003b812a800ee04a2003b8018800ee041a003b82f7800ee031207b08016c0f8c005b01bd0016c0244005b02310016c108c005b01530016c1664005b001b0016c018c005b07950016c0944005b00310016c0a440dd5000784078001e0e56000780068001e09e60007830d8001e000a000780a98001e1166000782638001e092200078003800b6125a002d818d800b6063a002d8350800b6087a002d8016800ee09f2003b817a800ee09ba003b801d8014e00aa005380298024e009a0093800081b0a00a7003b0029c124400a7043d0029c137400a700190029c131c00a705730029c054c00a705990029c016400a704fb0029c12bc00a7045d0029c014c012700870049c027c0127008d0049c092400d1005581498015609ba005580a98015609220055802c8015604620055800c8015610e20055806180156098e005582b9801560e56005582c5801560afa00558396801560b320055827d80156095e0055822e8015600420055802a8024e012600c7804e8031e013e00c781238031e037e00c7846781f62013f0153004fc1664013f0059004fc033c013f0869004fc036c013f0197036d4024e09fe009381f58024e098e009382c58024e09f6009382578024e08ba0093806b8024e0166009380588024e0fca009381ee8024e08220093827a8024e06ae009381ca8024e072e0093830b8024e060602cc802ac008400ab0019002ac15cc00ab072b002ac162c00ab072d002ac109400ab007d002ac046c00ab0117002ac21dc00ab00bb002ac036c00ab027f002ac02cc00ab00b1002ac1f9400ab00cf002ac09cc00ab0681002ac104400ab01bf002ac172400ab07a100d8400ee0922003b821e800ee09ba003b800c800ee098e003b82b9800ee0e56003b8118800ee02a6003b82cc800ee00b2003b827d800ee095e003b822e800ee00760055802a8024e009a0093800081b0a00ab072b002ac13ec00ab04af002ac117400ab0053002ac021c00ab008d002ac1b6c00ab020d002ac065c10cd0053822e8014e095e0053827d8014e0e56005380498014e09f20053821e8014e098e005382c58014e0e5a005381ff8014e022e0053843b8014e11a6005383f28014e00da005380468014e0f320053827a8014e00860053837c8014e0692017a801dc054c00770059001dc08c400770019001dc21c4007700c3001dc1cac0077058b001dc15f400770599001dc008400770039001dc00ec00a705890029c17b400a705ef0029c19ac00a7067d0029c049400a701970029c064c00a707db0029c082c00a7009d0090400ee0042003b800c800ee0ae6003b82c5800ee0846003b8467800ee10ea003b8105800ee041a003b83ec800ee0db6003b80df800ee01b600ce801cc1cb40073072b001cc046c10e5) (ReplayFast.packedGroup 3 0x4582c5801160e5a00458212801160b320045827d80116095e0045822e80116009e0045808b80116008a00558471801560822005580d78015603460055827a801560692005581c180156082e0055813d80156124a0055813f801560522005580648015600d600558352801560ade07da8004c0034001304910004c0164001300050004c054c001302310004c001c0013003b0004c22cc001304c70004c203c0013072b0004c162c001304f30004c186c001305990004c002400ab0065002ac0bcc00ab0479002ac159c00ab004b002ac014400ab04f7002ac0d1c00ab0053002ac021c00ab008d002ac051400ab006b002ac15740d89005382cc8014e07c6005382af8014e103606c4801dc13740077))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x130022c0114008f00b70023c021c008f08630023c0224008f01270023c011c00ab00a7009040116000e004580068011609220045800980116003e004582798011600120045833d801160bce00458407801160e560045800280116040a0045802c8011602a6004581188011600760045827c8011606e20045818080116079e0045845980116098e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x72b0022c0014008b02050022c13e4008b03cf0022c001c008b08b30022c131c008b058b0022c15f4008b01530022c1244008b05990022c0164008b043d0022c007c008b) (ReplayFast.packedGroup 0 0x8b000d0022c13cc008b00090022c19ec008b05e70022c203c008b))))))
def a19 : List (Nat × Nat) := [(3,0x38019a0be05d82e015c09e04e01f40c004001d80c003e00a), (4,0x2020e006682f81760b8057027813808003e81c40c004001d80c004001f), (22,0x5602a010007f03e81c80e203b01b80c005c02d014808804201f00e804801e00a), (28,0x71010007f03e81e80e403e01e008804001f00e806802e0120078030014006), (29,0xe005702b00f406001f00ec06002e010007403400b), (34,0x2020e006682f81760b8057027813809004001f40c004001d80c004001f), (41,0x6802c013809804881e807c03b01c008003a01a00c805801e00b)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x782cc8001e00b2000782638001e0106000780468001e017a000780a28001e027a000782bf8001e0b06000782c08001e07f2000782be8001e0fca000783558001e09e2000781f88001e0eb6000781858001e0612000783158001e07d20007820e8001e0eaa000780ad8001e0f12000780b18001e02ca00ac8001c0014000702310001c054c0007000d0001c1244000705990001c0164000708b30001c131c000704f30001c203c0007061b0001c1cac0007072d0001c15f40007058b0001c001c000703f70001c1aec0007031d0001c0c7c000703ed0001c000c001300090008c13e40023067b0008c0f3c002305e70008c00440063043d0018c0d34006302d70018c11e4006305670018c012c006300a90018c014c010d001182f380046040a0011827c8004607ee00118263800460b16001181188004602a6001182488004600b200118008800c6003e00318085800c609ba003181b8800c6007200318433800c6010e003180cb800c60446003180188087200730491001cc004c007305e7001cc0814007304c7001cc162c00730599001cc01640073004f001cc045c00730031001cc087400730037001cc0884007305850335400c60bce0031827c800c60462003180a9800c6084a0031827d800c6092200318257800c608ba003181ff800c60822003180d7800c6034e003180d1800c609ea00318018800e606920039813f800e607060039820b809ea006300130018c1664006300590018c19ac006300690018c15bc006301890018c1ee400630031001cc03240fb50037810e800de044a00ae8018c007c006303df0018c08c4006304230018c054c006306c50018c05fc006309250018c0514006307710018c174c006306f904664002607da000981fb800260b16000981188002602a600098248800260b320009802c80026021e0009821e8002605ae0009823c800260ace000980258002600a20009827b80026068e0009802980026010e0009804680026028a00098335800260aba06c48001c0fb4000703f70001c131c0007072b0001c162c0007057d0001c08c4000701530001c1244000705990001c0164000704fb0001c13cc0007045d0001c000c001304f90004c19ec001303cf0004c0814001305e70004c0024006303e50018c0d34006302d70018c11e4006305670018c012c006300a90018c02fc006300410018c19ac006306ff0018c219c006300870018c062c006301970018c0f8c006307b50018c206c006301110018c03340d89000982f3800260e56000981028002607da000981fb800260b16000982be800260e5a000981188002602a600098248800260b320009802c8002609f6000982578002608ba0009821e8002605ba0009808580026119e000981f58002609ba00098004800c6006200378433800de010e003780cb800de032600378093800de12360037804d80482006303710018c179c006305990018c01640063004d0018c013c0063079b0018c00c4006f06c5001bc0fcc006f06d7001bc0bbc006f03e1001bc0fbc0079003182cc800c6028600318131800c60d4a090a8004c108c001300210004c00dc001300390004c219c001301970004c064c001306db0004c1f04001302590004c062c04a5000381f68000e07ee000382638000e0b16000380a98000e0922000382cc8000e00b20003827d8000e095e0003822e8000e07fe000380878000e016a000380868000e087a0003826e8000e05660003816b8000e08f2000382b38000e0096000380288000e09ee000381a38000e0012000380438000e011a000380458000e00d60003802b8000e0a9a00038001806da0013004b0004c159c0013058b0004c08c4001301530004c1664001300590004c0f8c001302bd0004c206c001303dd0004c1b14001300570004c0fcc0013006f0004c022c001300b90004c0bc4001306ff0004c1aac001306fd0004c0fbc0013018b0004c065c001300af0004c1ec40013009b00184001e001a000782798001e0c36000780028001e0462000780a98001e0922000782cc8001e00b2000784598001e098e00078003800260012004381f68010e01220043818f8010e06360043821e8010e0602004381798010e09f20043826e8010e0ae6004380de8010e002a004380608010e019e004380a481b12001300070004c0034001304f30004c186c001300050004c08c4001301530004c1244001300590004c00ec001300090021c109c008702950021c0c74008702f5027c40026001a000982488002600b2000980028002602a60009811880026000e0009801d8002611660009826380026101e00098395800260b16000983968002609e60009830d80026084600098212800260b32000980048010e060a0043818e8010e087a0043817a8010e003e004380098010e09f2004380228010e010e004380468010e01120043805e8010e04b6004381408010e00d6004380218011e0b0a004782c48011e04aa004780f78011e03d2004780588011e0232027a8022c1244008b00590022c054c008b02310022c00ec008b04f30022c186c008b031d0022c0bd4008b04f90022c0c14008b043d0022c004c008b001f0022c1a84008b04c70022c203c008b072b0022c162c008b072d0022c108c008b04250022c1664008b03e90022c046c008b01170022c0254008b00450023c1614008f05870023c2084008f066b0023c0964008f027f0023c0954008f01e9013d4011609fe004581f580116087a00458263801160d7e004581ee8011600160045827a8011606ae004581668011607ce0045830b801160cd6004581ca80116017600458208802c20013000d0004c1244001300590004c0014001301530004c08c4001300070004c00ec001303f50004c22cc001304c70004c203c0013072b0004c162c0013057d0004c13cc0013061b0004c1664001300090022c13e4008b067b0022c0c04008b03710022c179c008b00450023c1b7c008f00650023c0acc008f03f30023c11e4008f02e90023c1b14008f05670023c0fbc0f05) (ReplayFast.packedGroup 4 0x260e5e0009821480026085600098193800260d160009827a8002602b20009822e8002608be00098257800260962000981918002602aa000983588002609f60009827e800260e6a000983948002602ae000983a5800260eb2000983a3800260e4a00098390800260e36000983b3800260e1a000983b0800260e12000983a0800261006000980cc800260462000980a9800260b320009802c8002601060009804680026028a0009814080026027a00098362800260b06000981f9800260cd6000981f080026019a0009826e800260c420009836b800260d7600098375813e2000f072f0003c10a4000f042b0003c0c9c000f068b0003c13d4000f01590003c1174000f045f0003c12bc000f04b10003c0c8c000f01550003c1ac4000f04fb0003c13f4000f07350003c1ca4000f01570003c1d2c000f07590003c1d1c000f07250003c1c84000f071b0003c1d9c000f070d0003c1d84000f07090003c1d04000f08030003c1c14000f073f0003c1c1c000f075f0003c1c2c000f07650003c1c64000f071f0003c1c8c000f01990003c08c4000f01530003c131c000f04910003c001c001303ed0004c02440013008f0004c10f4001304790004c0d1c001307f10004c03c4001302f90004c0bcc001304f90004c1374001302950004c06b4001301bd0004c1bac0013028d037a4001e0e5e000782148001e0856000780aa8001e0e8a000783ac8001e0922))
def a20 : List (Nat × Nat) := [(1,0xe006682f81760b8057027813807d030010007601f), (3,0x38019e0cd06082f81740b805702a013c09c03f81f40c004f01d80c005c01f), (4,0x1c00cd06082f81740b805702780fe07d030013c076031017008003e01d), (27,0x7c02a010007903b01d00d00380148098048008)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x783958001e0b16000782be8001e0e5a000782798001e0006000782808001e0c46000780028001e02a6000782488001e0b320007802c8001e09f60007822e8001e07fe0007820c8001e00220007817e8001e06ee0007801a8001e0d42000780038004e007a0013820f8004e040a001380d58004e0062001380098007e003e003f8437800fe0326003f800b800fe016e003f8043800fe043a003f8046800fe0b12066a801ec1404007b045f001ec13f4007b04ff001ec2264007b0649001ec0e94007b0663001ec0d6c007b062d001ec0e24007b035101cd400c6098e00318395800c60b1600318212800c609f600318248800c6095e0031822e800c6083e00318102800c6007a0031801f800c6010e00318046800c6017a00318111800c6050200318429800c6128600318378800c604f60031804e800c60136003180e581f62000f00350003c131c000f072b0003c162c000f057d0003c1404000f06230003c054c000f04910003c1664000f00590003c0ffc000f04210003c08dc000f02390003c04dc000f08990003c0ebc000f03b10003c13fc000f04090003c106c000f02050003c06ac000f08630003c0884000f02230003c01a4000f00130003c001c006300310043400d6098e00358395800d60b16003582be800d60a02003580a9800d60922003582cc800d600b20035827d800d608ba003581ff800d60ce2003581e5800d6040a003580d5800d6006a004380218011e00260047800f8011e10de004780c98011e002e0047805b8011e010e0047810e8011e011a004782c4819aa006b04c7001ac19c4006b01ab001ac1cac006b0205001ac1404006b03cb001ac162c006b0153001ac1244006b0599001ac0164006b04fb001ac1174006b03ff001ac08dc006b0239001ac04dc006b00350023c004c008f001f0023c005c008f00870023c02dc008f008d0023c0874008f05890335400d60e5600358338800d6040a00358280800d6079600358263800d60b16003582be800d602a600358248800d60b320035802c800d609f600358257800d608ba003581ff800d6000e00358018800d6010e00358046800d6024e00358111800d610a600358090800d60de20035804e800d6013607d88018c131c006301ab0018c162c006304fb0018c1244006304af0018c1174006300210018c01140063009d0018c240c00630031001ac1f64006b0681001ac214c006b00bb0056400c6098e003180d5800c60de2003182f4800c6044a00318018800d6006a00ac8022c06ac008b058b0022c0484008b093b0022c161c12610011845980046001a0011826380046101e00118395800460b16001182be8004609e600118001800460a020011831180046000a001180a9800460922001182cc8004600b20011827d8004608ba001181ff80046063a0011833880046079600118102800460356001180088011600860045800980116003e004584378011603260045800b80116016e0045804380116043a00458046801160b12066a8021c1cac008706710021c0814008705010021c0f2c008704c70021c162c008704250021c13ec008704910021c12bc0087045d0021c00f40087003f0021c021c0087008d0021c049c008702230021c0a04008708530021c04840087027b0021c026c10c1003f8395800fe040a003f822e800fe095e003f8248800fe098e003f827d800fe007a003f8433800fe0326003f80cb800fe0356003f82c5800fe084a003f8010800fe007e004383748010e0f82004382f58010e10c60043849d8010e0f0e004381478010e013a004382bb8010e04f6004380e581f62007b072b001ec0814007b058b001ec1cb4007b0425001ec0134007b0117001ec238c007b0009001ec214c007b0039001ec09ec007b01cb001ec073c0fb100398141800e6051e09428008c131c002301ab0008c1cac002302050008c162c002305010008c188c002301530008c1244002305990008c0164002304fb0008c1174002303ff0008c08e400230011001cc004c0073001f001cc005c007300b7001cc021c0073021d001cc02340073058903354005e0e56001782c58005e0e5a001780278005e022e001780048005e0cd6001780348005e0ade001782048005e0f56018e8008c1404002304910008c0164002305990008c131c0023072b0008c162c002302050008c06ac002301370008c0044002f0377000bc08e4002f0237000bc15f4002f0153000bc13ec002f04af000bc1174002f03ff000bc001c002f0017001cc021c0073008d001cc049c00730223001cc214c00730121001cc1bc40073009d001cc026c0fb1001782638005e0356001781028005e0b16001782be8005e02a6001782488005e0b320017802c8005e09f60017827e8005e0962001782578005e08ba001780108005e002e00398018800e60b12003982f4800e60bd60039833e800e600d6003980cb800e600120039804e81f6a006304910018c12bc0063045d0018c233c006308630018c1e74006302210018c19ac006300690018c15bc0063040900c74005e07ea001780d58005e07c20017800b800c6006a00318176800c605d200318172800c607de00318304800c60c7600318056800c6081e00318112800c60de207d88008c1244002304dd0008c00640023082b0008c20a40439000782638001e0356000783958001e040a0007820c8001e0b16000783968001e0a02000782488001e0b320007802c8001e09f6000782578001e08ba000781ff8001e009a000780278001e022e000783748001e11c6000780038004609ba001181bb80046001200118429800460dfe001183d1800460fb2001183e0800460dce001180e080046039e00118117807e2001300bb0004c088412850007800c800ba000700050001c00340007045f0001c1244000704f30001c12c4000708b30001c000c000f072f0003c10a4000f042b0003c1cc4000f07330003c0c9c000f00070004c0fdc001300090008c0fb4002300910008c023c0023043d0008c11e4002303470008c1fc401e1) (ReplayFast.packedGroup 3 0x4ff0010c2264004306490010c0e94004306610010c0d6c0043062d0010c0e240043035101cd4007e0002001f800c8007e0ae6001f82c58007e040a001f800f8008610ce002180cb80086032600218374800c20003058b0000c00840003009b0000c0004010900318035800c601b6003183b9800c6019e003182f4800c60bd6003183de80712003f0205000fc162c003f0425000fc0134003f004f000fc045c003f0013000fc09e4003f0897000fc064c003f08d3000fc1ba4003f07c1000fc01cc003f05eb04824004e04fe001381418004e10a600138039802c2002305990008c1084002301370008c0ebc002306690008c1024002300db00344001e001a0007821e8001e1166000782638001e101e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f30003c000c000f05010003c188c000f00050003c054c000f04910003c1664000f00590003c13ec000f045f0003c22cc000f04c70003c13f4000f04af0003c1174000f03ff0003c001c003f04f9000fc0f34003f036f000fc1a84003f031d000fc0bd4003f04dd000fc15cc003f0019000fc0044003f003b000fc21c4003f00c3000fc007c0043) (ReplayFast.packedGroup 0 0xf000d0003c10f4000f080f0003c1cac000f057d0003c1cb4000f))))
def a21 : List (Nat × Nat) := [(0,0x2a012003701800b405202000f8074022007), (1,0x70033417c0b8057027813807d030010007601f), (3,0x70033417c0bb05c02b813c09c04802000c004001d80c004001f), (4,0x4741f00a804001e40ec07101c00c0052026), (8,0x8003f41d80bc05d82700f807b01d80c005a024010007403400c), (9,0xbf82a013807903901a807803801800a404c024011008003a01a0090044014006), (11,0x7101f00a804e02000f807903b01c80e206002d0130078030014808003e01d00d005c02400c), (24,0x3b015809c03e01e40e407003501680ac04c01e00e0064030016809004001d00d005002400c), (28,0x5fc1f00a804001e40ec07101c00c0052026), (30,0x2000e006682f01760b805b82b815a09903e01e00c002e), (34,0x7c02a013808003c81d80e407103500f807803701900c0052026011008003a01a00b0048014006)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := ReplayFast.packedGroup 6 0x5e04f20017813f8005e00ce001782048063a002701ab0009c08140027058b0009c1094002700390009c004400270075013c4002e098e000b826e8002e0ae6000b80d58002e040a000b82c58002e0afa000b80a98002e0922000b82cc8002e00b2000b84928002e106e000b80098002e0396000a800ac131c002b04dd000ac15cc002b01ab000ac0814002b058b000ac15f4002b0153000ac1244002b0599000ac0164002b04fb000ac12bc002b0237000ac08e4002b0137000ac20dc002b0013000ac001c002b000b000ac17ac002b0015000bc19a4002f002f000bc036c002f009d000bc019c002f07cd000bc1024031d001382c48004e00be001384318004e044e06688005c131c001704dd0005c15cc0017058b0005c13ec001704910005c12bc0017045d0005c001c001705eb0005c002c002700110009c02740027009b0009c1f34002707d90009c006c0027085b0009c036c002700670009c1024031d001182c580046024200118094802c20017058b0005c01340017004f0005c045c001707c10005c006c005d0001845980006001a0001826380006101e00018395800060b1600018001800060a02000180028000602a6000182488000600b2000182798000607fe000180008002e125a000b82138002e0ce2000b81e68002e0796000b827c8002e0356000b8005800460032001180c9800460022001381fa8004e007600128008c13cc002305010008c203c0023092d0008c0f34002304f90008c1cac002306710008c0814002303cb0008c109c0023057d0008c188c002305990008c1374002309450008c0fcc002303110008c2494002301cb00084004e098e001382488004e00b2001380a98004e084e001383388004e0a02001381e58004e079a0013827c8004e0032001380c98004e0e56001382be8004e0b32001380098005e01860016800cc1cac00330205000cc162c0033072d000cc109400330867000cc09e400330117001c4005e098e001782b98005e0356001783958005e040a001782c58005e084a0017827d8005e0922001782578005e08ba0017800b8006610c60019800380066051e001981128006604f20019805880066032e0019804d81ba2002f072b000bc0814002f058b000bc17a4002f05eb000bc005c00330867000cc065c003307db000cc073c0033009d04a54005e0e56001780268005e009e0017800b80066003607c08009c131c002705730009c19c4002705010009c0f34002704f90009c06ac002702050009c109c0027058b0009c1664002706c50009c24940027091f0009c051c0027022d0009c02c40027009b04304002e098e000b82798002e101e000b84968002e0ce2000b82808002e079a000b827c8002e0356000b83958002e040a000b81e58002e084e000b82c58002e0afa000b83118002e0922000b82cc8002e00b2000b82108002e046e000b811c8002e026e000b80088002e09ba000b80058004e002a001384148004e105608628008c13cc002305010008c188c002304fb0008c117c002304fd0008c12c4002304af0008c1174002303f50008c0ddc002302f30008c0acc002300650008c2514002302e90008c11e4002302e50008c1854002303ef0008c1824002305670008c0eb40023063b0008c001c0023035b0008c0d640023040f0008c17a4002305eb0008c18b40023040503ed4002e098e000b80d58002e0b16000b82488002e0b32000b802c8002e09f6000b82578002e08ba000b826e8002e0ae6000b848f8002e0016001182c48004610c60011811280046044e001180588004601a60011804e80046013608408005c1244001700590005c1664001704dd0005c247c001704c70005c162c001705730005c20dc001701ab0005c15f4001705010005c13ec0017045f0005c13f4001704b10005c12bc0017045d0005c0ffc001700070005c106c001705eb0005c002c002303ad0008c1054002303730008c0da4002300d30008c18ec002300db0008c103c002306ff0008c1f34031d000b82c58002e0b32000b82048002e06b6000b81ac8002e0dfe000b83168002e0012000b82028002e013607c08003c1e1c10c500018407800060e5a000180068000609e600018001800060a020001831180006000a000182488000600b20001822f800061166000182638000609fa0001821e80006000e00018213800060d420001818e8000607d600018008800060002000b827f8002e007a000b844c8002e0c92000b817e8002e074a000b83308002e06b6000b83168002e0712000b81a880e6a000304270000c10f4000304c70000c1cac0003058b0000c15f4000305010000c054c000304910000c1664000300590000c13ec000304af0000c1174000303ff0000c107c000302970000c0814000304f90000c0dbc000302f50000c13740003003b0000c15cc000300190000c0004001708710005c030c001700130005c007c001706770005c19f40017008d0005c02f4001702230005c16240017056d0005c15bc001700690005c1e6c0017079d0005c01cc001704090005c02b4001702190005c063c0017000b0010c101c004305a700c34007e032e001f80c98007e0dd200308009c1244002704c70009c1cac0027043d0009c1374002700010009c0064002705730009c08140027058b0009c1cb4002704fb0009c12bc0027045d0009c013c002701170009c004c003f001f0010c234c004300730010c02c4004300bb0010c02f4004300690010c19ac004300830010c16e40dd1001f82488007e09ba001f800c8007e098e001f82b98007e0a02001f827c8007e06de001f82128007e095e001f822e8007e07fe001f80128007e00fa001f827b8007e04e6001f81a28007e082e001f81c28007e0822001f80588007e0176001f806f8007e10a6001f80678007e0f46001f83d28007e038a001f82de8078a002304270008c1404002306230008c1244002304210008c2264002304ff0008c0a5c002304f90008c0dbc002302f50008c1374002305730008c00640021
def a22 : List (Nat × Nat) := [(0,0x1c00cd05f02ec1700ae04f02700c004001d80c004001f), (3,0x1f00e005702000ec074034018007803801900b8048014), (5,0x7c038016e0ae05602a013808003f81f00f407903881800b404c01d80dc06002e015008403e00a), (8,0x2a00ec06801f00dc0640300148098048016), (9,0x7c02a010007f03d01e40e203e01b80c8060029013009004201f), (10,0x1f00e005d82dc15c0ac054027010007f03e01ec0f2071030013007603701800b804201f), (11,0x5701fc09c04001fc0f807a03b01800bc05a02a013007c03c00e806802800c), (12,0x7101f00a804001fc0f4079038817807c030014808003e01a)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1196 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1196 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1196 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 39, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1196 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<231) : outRef i%2≠0 → outRef i/2<1196 ∧ newAt (outRef i/2)=i := by
  by_cases he0_2 : i<128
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<231 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<231 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<231 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<231 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<231 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<231 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<231 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<231 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<231 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<231 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<231 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<231 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<231 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<231 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<231 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<231 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<231 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<231 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 44, newAt (1152+i.val)<231 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1196) : newAt i<231 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he9_14 : i<896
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
        · by_cases he12_13 : i<832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
    · by_cases he14_16 : i<1024
      · by_cases he14_15 : i<960
        · have h := newPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<6217 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<6217 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 64, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<6217 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg3 : ∀ i : Fin 39, outRef (192+i.val)%2=0 → outRef (192+i.val)/2<6217 ∧ wantedMask (192+i.val)=rootMask (outRef (192+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<231) : outRef i%2=0 → outRef i/2<6217 ∧ wantedMask i=rootMask (outRef i/2) := by
  by_cases he0_2 : i<128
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.H2 := by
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
