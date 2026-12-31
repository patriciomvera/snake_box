import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x293c28b5ec57a35e309f407ac1ec087c1b42cf578b04a89ec04b412e03ec0fa29286a61fdc69c1a6c8d71a7869d1fc47f01a657a15e2823608dc539091023d5e244f207981d71c001ad1bf06fa1be411a139811c05580bc15d80f415a00f10a100ea03a41a30688039066015b01ec0dd else 0x5fcd7e85f457b55e9d7902410944338093924f0e5e39f48df238c8e735ec8e132588eb32708de36008e2325ce262398c9935e97b45e986d41b7470a2d3470538857b35e94542150c54d1608a5a15ecd8215e457e2c10bfd2bf4afc3250b012c00bf62fd4af85f957ce5ec82580958253) else (if page < 3 then 0x42e080920210f14068f7a1ad46bb1ad0fb21ae06b742d46ba4320fb00da4fac4170fa93ea10125fd97b8098c26709982a00a58f5f0a742970890f353cc82213cc0f2f06ecfc63f158125f497913ea813b05a0f2c3ca4f283c8cf223c84f5e040cf543d4c0a63cd8f34028cf2d3cad808 else (if page < 4 then 0x3284cab41b0ca232b106d41a518041ad1a43028c093041022302d16d303cc0e40811a22c38b0d2c50fb945a8fb83edd17d610582e605580b5fdd7ec5f517b95ead7932480928249892424888f623c08f823c48f923c906323d50cb417c8f743cd061441479b201480720288044070806 else 0x399ce6661bd860606180e5fbd7d75ef17ae5e58e513938e4d392ce2e38c8e2d38c4e3343e11a761ad85f605d8055fe57ee5f597bb5eb579536acda836910c13628d8c4338d89362cd8d4341183617984260bd8165fe17ed5f557ba5e5108432f8cc432fcce2338d09a328cca032a506a))) else (if page < 7 then (if page < 6 then 0x19f868f1a1c6824cb933115883b30ed43b90edd31c4c653c409a93c24ef93bd4b8935f4d7939507f53934e3d38d4ac53574d593554ca413f4c9d3234c892d94b612d73bbcef03bcd1543bc4ef44554ef8455d1ee3bc91564560efa456523561c5870618580f601d7f05ef57af5e5ce6e else 0x3c54f0b5450f1157d55103c4d60f544961b53f15b853c55e253d55b4580d4f756d95e052cce0d51c0d6d359cd63320d3db4e14bdf2f755454e84b324dc93715610ae82bb8aed4ce533728fca404bf12fb55454004fd13f94fed4fd23188c723388cc4f2c7d91f747dc4e6139b4da5368) else (if page < 8 then 0x5c411bb46f15bd5abd1ad56a15a756b569e461957d55f15825ac511543fd4dc53890d452b508b508141a507541c505d41f5079418506d04e413508241fd698402500d4eb53ac591d3ab59156444ea93444d0d34258f963d3d0cf424b215083b6cee73b70f0c3c48f095444f143c29513 else (if page < 9 then 0x115c4463bb16353c812934a2126b48d920647d91c846e9198456912144310e8427cfd83ee8e873984dbb32bcc112d48b15297ca1c253c8fb202c70f1af058814c44020a8422b07041704a3962a58b962f58c563058c96334a0d28049fd27c499526248c923147911e747991e55ae971e else 0x29bc9e827989e327789d627409c926bc9a5266097c23148c222f48b222ac89d2248854210c83220787d21f3c7ca1f007b91eb87a51e007711d907541d087321c8867a19dc67319a0660194c64a188c61418145f617945cf16f85a613844df13704d713484c913084a8127849211dc467)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x489122047791da475914144f513844b5049411904240e102f40210054000ff63fb8fe13824e063808df937c4de63774d5f3568d563534d4334e0d2f343cc8231fcc7b31c0c683170c5030bcc202f48bcf2f28bbf2ed8bac2e8cb7d2dc0b612b98ae42b84ad92b48ac72afca9d2a3ca80 else 0x45fd16c45a070b3f490f0431c52f05f480130107fc3974800300ce221ffce201ac4b091aa8db41abcb0835e46ac35dc530286c52914b0db914aca1614a8a1533f4cfb283899a25f496f25b85280240523023c521111c43410cc1ba06c41a4066819303e00e7036007d63398c762dd242) else (if page < 13 then 0x3e9d5da5cb172b5ca953b5c7170e5c154555b996d25b192a358454d7568d60157d94a755dd5de5161466552946855255f4550545f4ddd36d4d913614d6d3584d512e94b952dd4b692d64b192bd4ae52ae4aa52af4a9117142f11704838b4e468ca5b2978f662974f6545f8f402864f3f else (if page < 14 then 0x1b68b0750101db1a949104edd3085a7c7fd13b05371ff88ee08fc1a8499cd961af8d84240453d2354c0013b43c12f796684a6945932403be4a541d92fd122d07581ce30041d814e8cc2249c6892bbc1d00754a2824849232494e6a3300cb707bc1e70f0c3bf38a93ee4a5090b243ce62 else 0xf215f0384956b0f1c9184e2c7d60ee83bb35d0cba421530c49d491d1f90098599138e1a3960c36a530e1f84cb52450915160cc9e523d27b1e392761f547d323940b4368409758a4e4f4a052772fa47f51af48fe326c3c023fc3c549693b64b4cf06598c124093d31524708d3090868a))) else (if page < 17 then (if page < 16 then 0x45e517b459116343bd0ee42c10ae403c43146651ec467d1a000f92343bacea657f8e1a5770d734a1926a62e58b862d58b362c98b062bd8ae62b18ab62a98a762998a5628189f626d88861f187800d128f44944f436dc6961854fb3357056a1394cdf13acfa052403c64d2d4130ef024c else 0x45994e414f0da036d8d9f52814e739f0632246d5f25334c0649d14e84d4d67b4d304180060960005842e10a0427106c429009401c1bb86ef156c559157450913fc5003eece5333b9101445cd703230af224d0e17203096b25a8969482d0e9454d0a0430d0c63f890561fa46911a4115d) else (if page < 18 then 0x38791df001c2500ef46c20a0000e09788e81ab86c12fdcd9c14e0015516869413a87ec1b113e638a5299011013157112e84a780414a6d3173bb925553a524b3c1c77257b06935178b0a58655404afd00134a86a33cdd2c2330cd411dcd1671b24f034a84d6835754e31a54f3e35d48fa else (if page < 19 then 0x352c1344a1521f49a44092fc972d4a814cc0ec0c0500f42475838d9a5870c7a340843238c08db2bd91225af455e09541f113c54973930d7f0034b170258009254537f4e00bd802c88ea097ce160939381047c6ab44fc1c7096caff1ab48ed23802352d250d313b86b62f946c006804f6 else 0x633d22722e07ee1fb48fd505559946b156a2c0cb422be8b0f)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0x56288050f0a1c13ec27c005380a9016227880038864004a02e440807e60fc81ec83cc07600e481c582fa05f20a8c14100bb808b097c12a82540137092c1250247047c08e81198232045a086c03bc1f103a605cc09a0130025e0272031c11e01d002cc0588096012602ce01e803c00fd00d80068009001b else (if page < 2 then 0x254c4a88044816300de02ac018815f015e02ec03291d4022a46d88da11b20016006407c802722e0044c06881271fe801cc0198fdc1fb402d47e201311edc3da86dc0da61b3c02946bf003d010202cc6a9013f00d235084c9803f005234c00e4801f1a200324616000515d02a6054b0a9415242a4053e0009 else 0x33346628cb8196832c86588cb0195c32b4008cca7194a31e862e8c0517f82fe85fc8bf817e62fc85f88bf017d62fa85f30be317c02f605eb8bd6179801965d68b8b16dc2d0859f8b3b16422c6858c8b171606012a57f0afb15f42bdc57b0aea15902a705470a81145428985110a21144027b44cc896d12a8)) else (if page < 4 then 0xf28e2117822ec45808ae0049a27201228999123224442c883b107520ce002a8181027204c0142033c08f9fcc3f90000c00981013ce4004409d816500fa7688ecf1cda02fe7280e4c001d38c07178e1d00b7386c70b007181410286017c05f814936a86cd0d831afe01b66b70d4b1a0433b005ac0be811d else (if page < 5 then 0x5af4b0e160e001756b801340a7ab3255a8ab4955529f2533002f549f292e0186a108000a82a01ea0174020804500e203dc0368077011a9c0137f00df022e9a4930d00dd4b009500070a53e4a7404bc086800d01d2016d2852508026693d127824dc49b0934808c80fb496004240738083006a913121f243c else 0x317662a4003d72d2da8)))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x5140df05140ff0490145019812701ec125051405305140750514145033812a044814505141450514145051413a0514145051412805141290140058051414505141030194079051414500fc04f01b003302d814501300d8000006e04f00ef03940e2050811401bc04000d4048039812d else 0x514004042006d049812b05141450058145051411304141450344119048011c031c1450514145051406903a8145027c04a003814504bc145033413201d80320350062015803701dc14501e803800e405a05140eb05141450514145051409303e40f70514123009007d05141450410057) else (if page < 3 then 0x36c0c105141450094145051414505141450308145001c0e001f014501e014505141450514145051414504e414505140cc0514145033c0d00150145038400f0080145043c0600458145051414501a0145051414503a40c00514109047c07301a814505141150514106051414505140e4 else (if page < 4 then 0x514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051404d051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145 else 0x5141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145))) else (if page < 7 then (if page < 6 then 0x5141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145 else 0x5141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145) else (if page < 8 then 0x5141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145 else (if page < 9 then 0x5141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145 else 0x5141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x5141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145 else 0x5141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145) else (if page < 13 then 0x5141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145 else (if page < 14 then 0x5141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145 else 0x5141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145))) else (if page < 17 then (if page < 16 then 0x5141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145 else 0x5141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145) else (if page < 18 then 0x5141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145 else (if page < 19 then 0x5141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145051414505141450514145 else 0x14505141450514145051414501441450514145051414505141450514145)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x1f80bc056027c405e02b007cb423f2d08ecb42332c05601b007803001680a80492c05601b007802d01500900192c05601b00780300168090019b406202d006de02d015802fb01780b40572908cca00d003801800a404c0240044a015006801c00c00520260124a015006801c00a404c0240044a015006801c00c00520240046e029013801ef014809c00fb80bc052027c204101080670810404201dc202100e80660808403a019c2041010807f0808403e0198202100f80670808403e01d8202100f8076100f80740331f08ec7c2331e04f00f804001f00d005801d1e04f017804001f00d005801d1e04f017807c02000f806802d1e04f017807c02000f806801d1e04f017807c02000f805801d1d08cc7013805c01e008003a01a00a47013805c01e008003a01a00647013805c01e008003a0140065b01d807c037d807c03600bb603b00e806ed807c03a01bec03e01d00dc60130038010006402c01400446013005801c008003201600a46013005801c00800320140045900c80540131604b015806c01800b804800d5c06e01f00bee01f00b801f700f806402ff00c805c00f3c05e01f007cf00f803c00f7807c01e0079e01f007802ef00f803c0170c046013003801000680280096807401a00b9202900c8026900c802400b48064012007,0xefd0ed00ea30e8d0e770e610dfd0d990d350d070cda0cad0c970c330bcf0b6b0b070ada0aad0a800a520a2409f609c8099a096c093e091008e208b5089f0889082507c1075d06f90695067f061b05b70553052504f804ca049c046f040b03a70343031502b102830256022901fd01cf01a101740146011900b50088005a002d0000) else (0xa084be8212da084a68211fa0847682119a0020008203e01e00e0060020c104081040438208102080c704082031010e08104072021c1040810407b8208102080fff80fc05e01ffe03f01b807ff80fc07601ffe03f01d80dff01d80dc03ff80ec06e02ffe04101f807ff810407e02f8203f017807ff810407e0378203f01b807e080fc06e02ffe04101f80ee080fc07601f8203f01d80be080fc0760379d847e7611d9d02e807c03c01d80c805401a9d02e80f403e01e00ec06401abb03d80ec0377607b01d80aeec07602b00ddd81ec07a03b9b847e6e11d9b01d807c03801b80c804c0169b02d807c03801b80c804c0169b02d80ec03e01c00dc064016b703b80dc02f6e07701b809edc06e02700bdb81dc07e037fc06e02700bf701b80cc02fc4082031014f102080c405bc406202d014c101880b4053c4082031017f101880bc0530406202f014f101880bc05b0406202f016e202f01680a65e12d9784a65e11f9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00e9702b80dc03e01780a804c00e,0xc380c220c0c0bf60be00bca0bb40b500b210af20ac30a940a650a360a0809da09ac097e0951092408f608c8089a086c083e081007e207b4078607580742072c06c806640635060605d705a80592057c051804b40450042103f203c3039403670339030b02dd02af02810253022501f701c9019b016e01580142012c00c800640000)) else (if page < 3 then (0x3e81840ba055fa05d02d8077081740b601dfa06102e816f081740b604dac03600f006002c81580a8048f20590248067c81840b2019c20590248067c81840b2049f205902a8067081640aa019f206102c8157c81640ae019f206102c815f081640ae049a803400e00510270130090010e20610288127881840a204fe205102781270814409e049c205102781369e12fa7847e9c0ce02f014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003b3c0de04f007e7813c08e00fcf02f813c08f9e051027803e8813c09600fda04d02280376817409a045da05102681166812c08a00dda04d0258116e81340960459e04d025802f5813c09a04bb604f026812e92141a484a692119c20590288126900c803401600a00490230022c812408a009d2059024811748144092045b205102481174812408e045b204902381168812408e045ce057027811e7812408e007ce04f024811eb813c092047c5026811400b8a0650268117140aa04d022e2812408a005c5032812408b8a05502481168213b,0xc3e0c100be20bb40b860b580af40ac60a980a6a0a3c0a0e09e009b209840956092808c408960868083a080c07de07c807b2074e06ea06860657062805f905ca059c056e0540051204e404b60488045a042c03fe03e803d203bc038e032a02fc02ce02a002720244021601e801ba018c015e0130010100d200a30074004500160000) else (if page < 4 then (0x1bc0d604f017ff03781ac05ffc0de06b027f1037813c05ffc0e206f017ff03881bc09fc40de067027ff03881bc0cfc40de06b027ff03881bc0d7f40da04d016f1036813405bf40e206d016fd03881b409bc40da065016fd03881b40cbf40da06b016f103681ac05bc40da06b026fd03881b40d7e40d2049014f10348124053e40e2069014f903881a4093e40e2069032f9034819c093c40d2067024f903881a40cf610a7d84293610a0d8427761097d8425b61094d8423f6108ed842336007001840bc05c02c01400416007002000c205e02e01600416007002000c205e02e01400416007002000c205e02c01400416007002000c205c02c0140041fc0be05700fdf02b813c03ffc0be05b00fdf02d813c03ffc0c205f00fe102f813c03ffc0c205f027e102f815c03ffc0c205f02be102f815c09f840be05b00fff030817c0b7840be05b027c081f40c205dae03700f805d02d015009801cfa05d0268077e81740aa01dfa06102e80770817409a01dfa06102e8137081740aa01d,0xbd50ba70b790b4b0b1d0aef0ac10a930a650a370a0909db09ad097f0951092308f508c70899086b083d080f07e107b307850757072906fb06cd06b706a1068b0675065f06490633061d060705f1058d052904c5046103fd03cf03a103730345031702e902bb028d025f0231020301d501a70178011400e600b8008a005c002e0000) else (0xbf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebe85e6fa161be8506fa13bbe84b6fa129be847efa11dbe8466f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f3f81ec0b603bfe07b03580efe81ec0b603bfa07b03580eff81f40f603bfe07d03d816ff81f40f606bbc85c6f2161bc8506f2137bc84bef212dbc84a6f211fbc8476f2119bc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e010007903a01a00b0038bb03d80fc07803b81c80cc056fe07702b80dff81dc0ce037fe077033815fc81dc0ae037f207703380dff81e40ee037fe07903b815ff81e40ee067b88586e214fb88526e2141b884bee212db884a6e211fb88466e00f004001c40dc06c0340142e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40d806802800c3881b40a2031e206f02880c7881bc0d2051fe06f02780bf7819c09e02ffe06f03380bff81bc0ce04f,0xbd40b700b0c0af60ae00aca0ab40a9e0a880a720a5c0a4609e2097e091a08b60888085a082c07fe07d007a20774075e07480732071c070606f006da06c406ae0698063405d0056c050804da04ac047e0450042203f403c603980382036c03560340032a031402fe02e802d2026e020a01a60142011400e600b8008a005c002e0000)))) else (if page < 7 then (if page < 6 then (0xb8050026412c0940440063601700a004c8258128018d805c02801320960440063601700a004c8250110018d904c8254113b209904b82275816c09e04b824810c016b0050024411c08c0440043401600910470230110010d0058028012208e0460043401600a00488238110010d104882341132208f04682274419e091047e702b813c08f045021801d9e0af048823f3c13e091047d7827c12208f9f048823c10f5e091047822e7c12208f045e8833412208dcc056027011a08a04200333415a091046e6827412208dad04e824411b3a09104682173412208d045d6824411a08b9d0488234117a20c90488227201500980448218108008c90548244113920990488226a4132091044e48244112087a9048822410f32091044821e040e2061020c081e40c20418103c81c4083020790388186040fa061020c081f40e20418103e81c40c30207d03c8106040fa079030c081f40f20718103f81840830207f0388186040fe079030c081fc0fa0418103f81f40c30207f03e81e6fe17dbf85e6fe161bf84eefe137bf84b6fe11fbf8476fe119bf03f810007f03d01d80dc03e,0xce80c920c3c0be60b900b610b320adc0a860a3009da09840955092608f708a108720843081407e507b607870758070206d306a406750646061705e805b9058a0534050504d604a704780449041a03eb03bc038d035e032f030002d102a202730244021501e601b701880159012a011400fe00e800d200bc00a60090007a00640000) else (0x2020c105f81070417e0a1020c041820bf050e082fc17204180830417e0b9c105f82e4143820bf05e8106020c105f82f70417e0bd050c041fe0c105fff830417e09fff06082fc15f820bf057827ffc1820bf05be082fc16e09fc105f82dc15ffe0c105f82ef0417e0bb04fe082fc1760afc105f82ec16ff40be05e02ec1640aa04d7d02f01760b20550268075ec0be05c02dc1640a604b7b02f81700b7059029806dec0be05c02dc16409601b7b02e016e0b2053025806d7c0b005782a814c08e0177782fc15e08fec05e02c015a0aa0520233b01780b005682a811802cec05e02c015a0a404600b3b415a0ab052d682ac14a08dea05702b01560a204500aaec15a0ab045d782b415608bbb05782b4157700b005482981480880147402e01600a90530220051d00b805802a41480880147482a414a089a90538294113cc0b6054029c1440860137302d815c0a7051021804d6e0a9053821ebc1520a7043db82bc1520a7e10608284123820a104c82470414209d048e0828413e091ff06f82fc13f7c0a004f826812c08e00f6f028013e09a04b023803dbc0be050027c13408e00f6f02f814009f04b023803dbe09f04d823ef014009d04d025011801cdc05e028013a09a0460073701780a004e825011801cdd04e825411bba09d04d8236ec13a09b045cf827413608b,0xf460f160ee70eb70e880e580e290dfa0dca0d9b0d6b0d3c0d0d0cde0caf0c800c510c220bf30bc40b950b3f0ae90a930a3d09e70991093b090c08b60860080a07db07ac0756072706f806c90673061d05c705980569051304bd048e045f0430040103d203a30374034502ef0299024301ed01be0168011200bc008d005e002f0000)) else (if page < 8 then (0xf107783b41d3e00ef075039819c0ae0377f03bc1d40e606702b80ddfe0ef06782bffc1e20ef067f803b41d40e406602b00d9fa0ed06682b7c41da0cd056fe83c41da0adfd07883b419bf00e907303901900a80347c83a41920a9f10748324153f20f107482a7841be0d9068ff03801be0da06b03380bdf80e006e83681a80cc02e7e837419a09dfd070837413bc00d906b035019009802c7c8364192099f0070034419c0cc0640143c41c20d1048f88344192091f10688334123c20d106682474419a0c9048f8834419e091e1068833c123a20cf06482474419e0cd048f703781a00cf065023809ddc0de068033c18c08e02777837c19e04fef067832c09ffa0ed06e8337701a00cd065031011804cec06e034019a0ca0460133b419a0c5046ee833418a08ded06e833418ba20cd0628237b41a20cd062ee834419a0c5cd065831411bd20c90628227641920c5044e8832418a089e9068832418bb20d106483173418a085022e4831410a045cd064831410b0006082f81780b805802830417c0bc05c02c014004080030417c0bc05c02c00810006082f01700b00500102020c10508106020c105c8107041720a1020c041820b9050c041820bd020e082f414204180830417a0a1,0xe380e090db30d5d0d2e0cff0ca90c7a0c4b0c1c0bed0b970b680b390b0a0adb0a850a2f0a0009d1097b094c08f608c708980869083a080b07dc07ad077e074f06f906a306740645061605c0056a053b050c04dd04ae047f0450042103f203c3039403650336030702d802a9025201fc01a5014e011e00ee00bf008f005f00300000) else (if page < 9 then (0xf304e0070027e609800c004f3c18a0c10278114083c506271408901040ff81fff40fbf2079f3039f881c7bc0dfda06de9034f081877c0bfba05dd902ce881472c09792049bf01fde80f6e40735e02fad016d580aea40534e027a5012d080867c03f3a01d9b00dcc80665c02f2a01591008c7803e3401b1600b89004c041fc0fc07c03c01c00808083c41c20c18083e41e20c18083f41e20c18083f41f20c18083fc1e20c18083fc1f20c18083fc1fa0c18003fc1f40f607703780fd0007f83e81ec0ee05f01fa000ff07d03d81bc0be03f7f83e81ec0ee06f02f80fd0007e83e81e80dc05e01f3f41f40f4076037017807c8003e41ec0f407402e00f10007c83d81e80d805c01e3c41dc0ec07403401600708003c41dc0ec06802c00e10007883b81d00d005801c2000f107603a01a00b00387883bc1da0d18083c41de0ed,0x9f409c50996094d09370921090b08f608e108cc08b708a2088d08780863084e08390824080f07fa07e507d007bb07a60791077c07670752073d0728071306fe06e906d406bf06aa06950680066b06560641062c061705c0059005600530050004d004a00470041903c2036b031502be0268021101ba0164010d00b6005f00300000) else (0x3cc1580a801600a3f81e607e011fe03cc0f8023f807981e0047e60f0038008fcc1c0060011f9833809c023f30660130047e60ba01d008fcc16c036011f982b805c023f305400a0047fc0f304f01f803df80f304f01f003df00f304f01e003de60f004f01c003de60e004f018003de60ce04f013803de60cc04f013003de60ae04f00b803de60ac04f00b003de60a804f00a003de609e011807bf81e609c03f0073f01e609c03e0073e01e609c03c0073cc1e009c0380073cc1c009c0300073cc19c09c0270073cc19809c0260073cc17409c01d0073cc16c09c01b0073cc15c09c0170073cc15809c0160073cc15009c0140073cc13802300e79827813801e00e7f03cc13007e00c7e03cc13007c00c7c03cc13007800c7983c013007000c79838013006000c79833813004e00c79833013004c00c7982e813003a00c7982d813003600c7982b813002e00c7982b013002c00c7982a013002800c798260046018f304f026003c018f304e0260038018fe07981f8027f80f303e004fe01e6078009f983c00e0013f30700180027e60ce027004fcc19804c009f982e8074013f305b00d8027e60ae017004fcc150028009f9827803c013,0xdae0d720d430d140ce50cb60c870c580c290bfa0bcb0b9c0b6d0b310af50ab90a7d0a410a0509c9098d0951091508e608aa086e083207f607ba077e0742070606ca068e0652061605e705ab056f053304f704bb047f0443040703cb038f0353031702db02ac02700234020501d601a701780149011a00eb00bc008d005e002f0000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0xfe07c03cc0fc078fc07c03cc0f8078fe07983c00fc070fc07983c00f8070f807983c00f0070fe07983800fc060fc07983800f8060f807983800f0060f307803800e0060fe07983380fc04efc07983380f804ef807983380f004ef307803380e004ef307003380c004efe07983300fc04cfc07983300f804cf807983300f004cf307803300e004cf307003300c004cf3067033009c04cfe07982e80fc03afc07982e80f803af807982e80f003af307802e80e003af307002e80c003af306702e809c03af306602e809803afe07982d80fc036fc07982d80f8036f807982d80f0036f307802d80e0036f307002d80c0036f306702d809c036f306602d8098036f305d02d8074036fe07982b80fc02efc07982b80f802ef807982b80f002ef307802b80e002ef307002b80c002ef306702b809c02ef306602b809802ef305d02b807402ef305b02b806c02efe07982b00fc02cfc07982b00f802cf807982b00f002cf307802b00e002cf307002b00c002cf306702b009c02cf306602b009802cf305d02b007402cf305b02b006c02cf305702b005c02cfe07982a00fc028fc07982a00f8028f807982a00f0028f307802a00e0028f307002a00c0028f306702a009c028f306602a0098028f305d02a0074028f305b02a006c028f305702a005c028,0xf000ec40e880e4c0e100dd40d980d5c0d200ce40ca80c6c0c300bf40bb80b7c0b400b040ac80a8c0a500a1409d8099c0960092408e808ac0870083407f807bc07800744070806cc06900654061805dc05a00564052804ec04b00474043803fc03c003840348030c02d002940258021c01e001a40168012c00f000b40078003c0000) else (0x35819f5819738196d812c037740b604bbe05d02ddf02c815ee815402b4a06501a809c04c025802be80f403bf407a02df405a01dfa04101ec101e8076080f405bf407a03bf407601d8203d01df901c8067c80e4053c80a4033e40820398203900cc101c80a7c80e406fc80dc03304072037ea015ea0259402be8057a80e7900af2025cc02b980979019f6037019da029012e6023ac0473808e5011d500e8057a015002d500c80572015002f4032015d804ee013a804e580ac0172c03600bac01e00bac01a00bf006802e3805c00f7007801fc01200794012005ed4757e2c703d30685fe07e03cc0fc07c,0x74a07360722070e06ed06cc06ab068a0669061205f105d005b0058f056e054d052c050c04eb04ca04a90489046804470426040503e503c403b0039c038903760362034f033c03290316030302e302c302b0029d028a027702560237021601f701d801c601b401a20181016001400120010200e100c200a40084006c0054003c0000)) else (if page < 13 then (0x1c50268127cc167f60f3f7079fa83cfcc147e60ebf3073f98397cc127e60dbf306bf98357901a80cc0640314109fa0c105ee082f413b820bd056e082f4177f20c105ce082e4133820b9054e082e416fe80bc05c02c8148094a504ade8296e412b720a5bd05cd682a414b3a09904ae582ac1175609b045d5823c1173608f045d582341173608d045c782341174e08f043cb823c10f4e089043cb822410f1e089043e2829410b8a095042e2823410b8a089042ca822410b1608587042fd03a8197c81d40abe40ea065fa07903aeb02580afd81b40d79c08e027ee067013f7033811f7819c04fbc0ce047ee069033ed03281174819404ba40ca045,0x7c907a60791077c07670752073d0728071306fe06e906d406bf06aa0661063f061d05fb05d905b7059505730551050804f304de04c904b4049f047d045b0439041703f503d303b1038f036d034b0329030702e502c302a1027f025d023b0219020401ef01ce01ad018c016b014a0129010800e700c600a500840063004200210000) else (if page < 14 then (0x13a03d00f807803b015006af007d03c81d00c204901c00a7b819e0be05782a414c0918e018409a041010007403200cb0038010006102f013c09202000cfc02000f207603a01840bc05802800e0041dc0be05802bc14c08ed0058028012208c0447f03c01de0ea073033a740ba03f816c07c03c01d80c803b18030815c07003701000640291e02780f804001f00d005af808003e81d00b603c01d8076c008003e818409e04d020807e7813805c01f00f006e02000f807403401900747013805c01e008003a014005fe83e81f20dc06081f3841820be05b82c006f6107e027010007d03d017007802000e806b0416e04101bf103701b00c205e02c014008202d0104780bc05b01f00ec04001f00b58010006102e013c09a02000fdf01f808003e81d00c204d01e00b630098034812408a0380100064029a00c906082a41400910470043b01820ad0548230059c50668326bc144092048823c109e80c105d82dc148094b802000e2068027812406002fd006682c01520a2050024812208e0085d828813e09b04302123807d03080f004001d00a0032e008003f81f40e205001800bc05b0007c83d81e80c905c01e2000fa06102f014007802000e80500197807c03b010007c03a01600a0032f807d03d01d00e206101e00b63809c03e818407802000e80500191e02f00f804001f00d005ae008003881b80d005001858010006102f01700a0020d806082e013a0990440063c41920b805682a41100288e00f004001d00d00500190006102e01600a003c010007402800c9701b807c03001780a804d6003081780b80580280082c007903881840bc0580280082c008003081780b00500105f810007f03d01d80bc03eb802000e206c03401400617004001c40dc06c02781340612c01e00ec06002f01680a40195808002080f007603801800bc05a0240100033b419a0c5058028012208e0086783241600a004c824411c010c105d8104077520a004c8258128091a2049022810c084fe07002000fe07d03701840bc05c02800ec06e020f807002000f207403401840bc05802800e00417e07f02000fe076038818409e03e,0x184517ee178a173416d0165f15d5158c154314fa1489142513ce136a1306126f120b11c2117910ee10bf10430fdf0f7b0f0a0e990e360ded0dca0d810d380cd40c570c0e0baa0b390ae20a6509f60992092108ca0873081c07c607700719069c064505ee058a053304dc0485042103bd032602c30260023101e801ac010800710000) else (0xe283cc1e20d0066832015a0a004f8244021f20f30740360171e60be05e02ec13c09c01d7983c01d20c805479833c1900c506082a414009f04880438010007f03b01c40c205802780f8041e60c806282e8136091046f983701780a004e826812208600e7141e60f106803201600a004f8244118010e283cc1e20cd058028013e09104600428207f03e81e80f206101f00f0070037b803c010007103601a009e030f007003381900b0050024411c08802879833c1900c5058028013e0910444001fe0f3078037819c09f03f5801c008003f81c40c20580278083f01e60e005e028013a09a04a00723807d030811407802000e8017e01e60f00748323cc1900c504e824411bf20f3070832014009904a0244031fa0f307603701797807c02000f20760388194071700b705782a41480910446e03341820bc04e826812201cfc07802000fa07403881b80c204d01e00c3f010007d03a01c40c205e02680f00410007d03d01c40c205e02680f00417807c02000f207402b80e002f7004001c40d0061027810405fe60e006c83201310007f83cc19e0be03f7983141820ba04f027410a04100e4001fe0f3067830415e07ef306282f01740a004f027410a01cc505e028013a09a0428072fc08003f81f40e204f01f00ec03fc80b4056011007402a012005001af00f804001e40ec05d02a80e23804501e008003a01a002c001f20f306c0306f807f03e81e80f205c01e7f83cc1e20de06783040fd0007f83cc1e20c105781fbc419a0c105682a812202cb00380100071030817809a02000edf023807f03e818407602000e806a8007d038810407c03c01800a40417e03f81f40f407102f00f805fe60d00668304160099048823802140038818408203e01e00a4041e60d006683041600af04e8244021fa0f3078837017607cee05d82c015e0a60477303581900c70434041e60c10520250083f00f307003641911804c016008203800e80640112e03700f805e0230075c02c01520a60520223c010007d03881b80d006102f014009a020a002000e204101e00e006e02d010007e000c205e02c014007c02000f806801db00c104e8264110018,0x188017f517b91763172716aa162d15d7156714dc145e13e0137c12ff128f122b11ba114a10e610aa10610ff10fb50f510efb0e980e0e0d910d210cbd0c590c1d0bd30b630b0c0a9c0a4609d50966090208ab086e081707c1076a071406a3063205c1055d04ed0489041903d00387034b030102c50261021701ce014400c600490000)))) else (if page < 17 then (if page < 16 then (0x1cb8e0a0e603372c38b83980cdcb0e060e403271637683900c9c10db60da02d70236c83680b5b68d620d402a6c234c83500a9ab8d0a0cc02657e2aa8248025cb41e00ea03801ab9783c00e1d58e5a0ea03572f07501aaaa022810800a00276b07c01e38a0ce02071409c040e202eb8803ae202db88036ed60fe03f76b07e01f3581a27571a1f44197f43197742196f2f18df2e18d72d18cf1b17ef1a17e71917defd174efc1746fb173ed315fed215f6601267f01e4ee434bd2864755010c0840030012758400101e60e005e02a412207d03881b40c11c04e017007803b010007c03a014f807982d80820398f02780bc03e01b808003e01a00cde01f00f3054026010007d02c0124070018f807982600c2059024ff03cc17c0b804b01f806de60e005f02e00c001f00c805e3009802480e004001900b0053cc15c0a803881040631804c018409203801b808003e01900a798320091f80f307002f014009d04d0267cc1a00cf06403141820b004e8244021e609e04e026c1150007883b01a00cf0578247cc1a00cf06282c01400910460042820fe07982f01760ae04f02000fe06e02f00f8074037017808003e00e,0xd6d0d3b0d090cd70ca50c730c410c0f0bdd0bab0b790b3a0b150ae30abe0a7f0a5a0a370a1409fe09e809d209bc09970972095a0942092a091208fa08e208ca08b2089a0882086a0852083a0822080a07f207da07c307ac07950756073106c10650061405a3051804cf0479041603b2036902eb02c9026601e901ad015600e60000) else (0x75638183cc0c9fe0f907983801820be04f4601e60e004c0180092038010007402d7807c02000f207603a0124071f00f304c01040737807c02000fa0790388160092038f907983c41780b805682a41330007f83cc1c00be04f7982b813c07f02080fee00f307802b013008003e81a00a004100c5801c008003f81840b004f0248083e41e60f106c02e3f01c00dd06d03501397007802000fa071034014008202d8003fc1e60e005f02780fdc00df06d035819c09eea06d033819608aea06d03381980cbda05d027813608ae406a03301900b405602a0088025c80d4066032008802400a0030012a207203501980c8022e405a02b015004401200500180097703901680ac0540095640e405a02b01500255103901680ac0540094340e405a02b01500255d03901680ac05400952c04401200500180091701100480140060025f41b407a02f01700b604a00d5fc1b407a02f01700b604a00d5e41ac07602f01600ae04600b5841ac07602f01600ae04600b5fc1ac07602f01600ae04600b5840e803c01c00c80480148c81d007803801900900291d03a00f00700320120052180fc41a00ca028012bc81cf82f0079cf0dcc1700b201c00ca2d10c41b805c93045b06f017b1a17dc16c036c685f705700bafc173c150028c88140020cb863305d00eae8169414409e011007ae916a4144022ba05a7051008ae716941440229d44c107a01d3821b641c00da030016b811bb41c0060db46af06b03500ac054db46b106b015b6c1b0c1ac056d60685067033009c04cd5c699067013ad315f413801cb5057f04c0062d315f4130018e5c70307303900cc064,0x12a31271121b119d113910fd108c10290fdf0f960f0b0e9a0e5e0e150da40d4d0d040cc80c8c0c500be10b720b280ab90a6f0a2509db0991094708fd08b3084f07eb0787072306bf0668061105ba056e053d04f204c0048e045c042a03f803d403a20356032402f202c0028e0242021001c401920160011400e200b0007e004c0000)) else (if page < 18 then (0x5f010007d03a01c40d603c01dc001e20ee068033415a0910384c0160088024010006802800c004ae05401a007c03b01c00c005e02d014809801da00cd0580288140099049024411c010e202b813c08003f813c07602f010007c0356e08003f81e80ec03e01d80e006e02a013007c03a00f8e02700fa07202d0158076022010007c03a01200500180092e05701c40d603e01d80c005e00ee006682f81700ae054827813806002000ec03f7807c02000fa0790388124070019ae04f01fc09e03e01800bc05402000f806af812c04001f40f407101e00ec05e02dfa07a03c81d80e206c02c00f00710007f03d01d80bc03e010007c034016f207203501a4092022009002800c004f305e02e01480948e82780ec03e01b80c806202f010007c034019f906683241700b705802a414409e04c024812203e01b808003e01a00c8052780fe07d02780f807602f016808003e01d8f02780fe04f01f00bc04001f00d6803341700b705802a41440a004c8248123c505d8100077dc0be05782b41520a2049023810955010804f00f803c0092805401a00600290130023e41e20ee0760340161700b0054829011e087f106783341520a205002481220849e04001c80e206802a013c09203b01800bc04402000f806802400e0026782881240910478213cc14a0990488228113e60e0066830417608103f8180083fa0f9079838019a0c105d81f3f81e60e006f827bf41e60f1070030417609c03e79830417c0b805b827c132041bc03f81f00f307802d813808002c012407001cff07c83cc1b00c105c47013805c020808003a01a00cf9831413809804adc01e008003881b80a004902080a7fc1e60f106f02fbcc18a0ac0540297cc1780b8054826410bfc0f307882ec13a07e03e0133cc1e20bb05b02740f804c01b5e02300f805b826010007903401600700370100067cc19e0be05c02dc13c0980278117cc1780b8054827410b7007983c01bc0dc05f02f010007e03e01c40d005001879838017c0b804f02600c0036bc03e01e60a804e01f40c204901c00738283cc0c91c07c03cc13809803e81e00c203c010006a020f30628304152085020f982701300950427982f81700b704f026006dfc0f305f02e013c09803f00dbfc1e60f1070030417c09e9e04c02000c205e02c012408a03e01b808003e01a00cfc83cc1e00c805e02e014009904a016408b7807c02000fe07d03c8124070037e046c307981840be01f,0x1bbf1b5b1af71a8819f1197418e918381779170816711600157614f81489140c1390135412bc11ca114010cf104510150fa50f590f020eb90e700e000d1b0cd20c890c190bb60b7a0b170ab40a1c09d3096f093308c20886084a0801079e073b0696062605dd052b04c8044a0425039a0343030702b1024e01f8014700bd004c0000) else (if page < 19 then (0x7983c017c0b805702a00e00369402a006e03001780b4052008b9c0fe07981fbb5840418207c03c5ce07e03cc0f9d40b705602000fe07603881ac0c204e01d80dc06002f01680880250007903881b80ca03b01800bc05bc08d5e0f3f3068833c18a0910427983801ba0cc04e7983401920b0056828012208e04200433807a02de406a03200dc05e0270110048014004e086af08f03cc0bc05401f00dc03e01d00d803a000fd07983b0179c506082dc06fc406082ffe01b40d606a02b80f002ee200cebe004af808003f81f40e206501df101c00ae04001c40c0030017807eb80dc06c01f00f006e03001780b4054029f307001a80cc0640306ec34c83681ac0d4f907b03a01700b0054829813c09704902440f0016ae04001c40dc06c02800f806002f013003a5806c01e00c005a02a00647013804d01e008003a01a00a6c03241820b805482741337c04001f40e806c02e00f2fc08003f81e80e206701f00def011c07c027010007903b01c80b405601e00e004402000e806802400a00300125807103280f006002d01547007802d01000740340059c02e011004802000f0050018009f80e406f03501980c804e017008af013a09a04c8244119b80bc04e826412208cec05e02b415209104600b23809c02e013007803b016008804001f00e8040014006bf02000fe07d037017807601fae04001fc0e206702f014007c030017803bcc17c0bc05d82a80752e05701b806e03001780a403e00ec104e826813208cf804c02000fa079038812407002000c80580110007d03c81c40dc05002480c003300079838017c09e03f0182b80dc03e01e00ec06002f016809001c00cae04001f40e206e02800f807603001780b401d760a804001fc0f207101d80dc06002f014de010007f03c81c409203700cf0033417c0b80570278138060020007f8019a0be05c02b813c09c030010005e01f8f02780ee07203501980c805e02a00f804402000f807402400e8003f81c40dc06b02f014007c030015de01f008003c81d80d00589804001e40e8051024811404001900a5e00fa07903881240339a0bc05802b41540a904880b3880f805402000fe07a03c81c40bc03e01800a404001f00d6802c013809804881e807c03b01c008003a01a00c805801e00b9c04001f40e805b01d808003a014,0x1a3b19d819741942190318d117f917891764171b16df1662164015c4152a14ed14bd149a1444142e141613bf134e12c4127b123c1198110e10b710530ffd0fa60f420e420deb0d940d250cb60c6d0c240bce0b1c0ab80a2e09e50974093808a1083107da075006b9062f05cb054e04c403f8037b032402a7025d01fa013b00700000) else (0x1fc0f307802ec15009c04c02000f206101f00ec06e03201780a404c02000ff101fc0f306082b815009103c4041e60c104f01f00f001efe05b827810007f03e8184076037010007c03bfc08003f81f40f206101d80dc04001f00eff03f01f00f307002b815009e04e026010003b01b80a0041e60c10588246000fd07983c018a0bc0564001fa0f307803141780ac0364001f20f307803041517007801e40e206c0278104060029f307802e815c07001680aee20d005602a014009104701b00d003c01c00c005a029e283e01e60f0057024411408403881a409c029,0x6d105df057b0524048d04030345031602bf025b021101a0014a00980000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1230 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<6351 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank) i else 0x4009000000000000080001001100000102000002000000004884824180000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6352 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6352 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6352 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6352 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6352 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6352 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6352 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6352 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6352 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6352 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6352 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6352 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6352 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6352 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6352 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6352 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6352 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6352 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<6352 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 14, refAt (1216+i.val)<6352 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1230) : refAt i<6352 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_10 : i<640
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
    · by_cases he5_7 : i<448
      · by_cases he5_6 : i<384
        · have h := seedPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := seedPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
      · by_cases he7_8 : i<512
        · have h := seedPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
        · by_cases he8_9 : i<576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
  · by_cases he10_15 : i<960
    · by_cases he10_12 : i<768
      · by_cases he10_11 : i<704
        · have h := seedPg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
        · have h := seedPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
      · by_cases he12_13 : i<832
        · have h := seedPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · by_cases he13_14 : i<896
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
    · by_cases he15_17 : i<1088
      · by_cases he15_16 : i<1024
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · have h := seedPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
      · by_cases he17_18 : i<1152
        · have h := seedPg17 ⟨i-1088,by omega⟩
          rw [show 1088+(i-1088)=i by omega] at h
          exact h
        · by_cases he18_19 : i<1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<6352, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1230) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6352, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1230
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b50007c125c001f04e70007c1344001f05750007c267c001f00db0007c005c001f05a10007c05c4001f05df0007c009c001f05810007c008c001f00370007c010c001f09470007c1e84001f079d0007c0104001f05630007c117c001f01810007c05ec001f019b0007c002c001f000f0015c1044005708530015c0fcc0057093b02934001e0faa000782e78001e0fb60007832e8001e0fae0007836c8001e12be000784c78001e0caa000781c88001e08ea000781c98001e063e0007818e8001e0636000782218001e0dba000783ec8001e045a0007805b8001e09b20007825b8001e0bbe00078003800ae04b2099a8003c134c000f06750003c1204000f09590003c1ec4000f081f0003c1edc000f07bd0003c1f0c000f07c90003c1f34000f04df0003c126c000f01710003c12dc000f05a10003c08b4000f00df0003c173c000f046f0003c11d4000f065d0003c19ac000f06690003c11b4000f06670003c1394000f04250003c1384000f01f70003c1dd4000f028d0003c001c005700bd0015c00ac012302810048c0a0c012302910048c1bac012307530048c08f4012308950048c186c012307f704084001e03ee000782728001e09a60007833a8001e0902000784ac8001e0f620007840f8001e0f6e000783de8001e0f86000783e48001e0f9a000784b88001e096e000782ef8001e045a0007806f8001e08de0007833d8001e0cee000783398001e08da000783388001e0cde000784a38001e006a000783528001e09b60007822f8001e0822000781f98001e09ae000780488001e12ea000780358001e1276000784b98001e000e01c983f28072612ce01c98400807260d4201c980e48092e0496090c8146c05c4051b022d0146c037c051b05cf0146c11bc051b00370146c090c051b02850146c1bac051b08a10146c1d4c051b023d0146c09f4051b02810146c0724051b061b0146c064c051b025f042c402de0faa00b78116802de0fb200b7806f802de051600b783ed802de0cba00b783eb802de0db200b784af802de131e00b7832a802de072200b7823a802de072600b7818f802de063a00b7818d802de088600b7836e802de12b600b784c8802de016e028d829880a3611da028d82b980a360992028d825680a360ab6028d821280a360bbe028d801380a360b42028d84a380a360ade028d846e82552016f07d5005bc1f64016f095f005bc1f5c016f0655005bc1b64016f098f005bc1b74016f07db005bc1974016f0393005bc110c016f031b005bc0c74016f031f005bc0e44016f0475005bc0a2c016f0991005bc08b4016f00df005bc0684016f028d005bc02dc0e6700bd0399c09840e670733039ac12fc0e6b0499039ac133c0e6b0993039ac10940e6b027d039ac07dc0995073380d081cce01be073382e781cce0e660735800b81cd60b42073580b881cd60f3a073580218008a0e67022d0399c037c0e6705cf0399c11bc0e6704750399c19ac0e6706690399c11b40e6706670399c19d40e6704b30399c128c0e67049d0399c11f40e6704250399c25640e6704af0399c200c0e6701f70399c206c0e67027d0399c1edc0e6702850399c0a1c0e6702910399c1ef40e67003d0399c00ec0e6707530399c1f0c0e6700190399c006c0e67000b0399c22540e6707c90399c1cd40e6707f70399c1f340e6707a10399c1ccc1021028d80d080a360faa028d811680a360fb2028d806f80a360fb6028d832e80a360fae028d836c80a3612be028d84c780a360caa028d81c880a3608ea028d81c980a36063e028d818e80a360886028d836e80a360d32028d81468241e051e090784c98241e0966090782518241e0932090782128241e0bbe090780138241e095e0907837f8241e0e4a090782258241e00d6090782548241e120e04a084c9c0a441327028304c9c173c1327046f04c9c005c1327017104c9c08f4132705c9001142646045a0991806f826460b9e09918237826460c2e0991812c826461232099184c98264603420991824c826460d32099180b8826460522023c848cc178412330471048cc23b4123304c9048cc12b41233055b048cc009c123305a1048cc062c12330947048cc09b404cd028b83ed80a2e0cba028b83ea80a2e0fae028b836c80a2e12be028b84c780a2e0caa028b81c880a2e08ea028b81c980a2e063e028b818e80a2e0636028b822180a2e0dba028b84ad80a2e0fb2028b84cc80a2e08de028b82e780a2e1232028b823880a2e0bc2028b84c880a2e133e028b811680a2e04b2028b84cd80a2e0516099d82988267600b6099c8145c037c051709930145c0a2c1343005b025f4267e0bc2099f82e78267e096a099f82738267e09a2099f82ba8267e002e099f82d08267e02e2099f80138267e030e099f80118267e006e003484cec036c133b061704cec1784133b047104cec173c133b022d04cec0964133b099b04cec0a2c133b091304cec1324133b04ad04cec156c133b002704cec1684133b018b04cec251c133b026d013340a2e04b2028b811680a2e0b9e028b84c980a2e0342028b824c80a2e0d32028b800b80a2e051600b084cdc185c1337047104cdc11bc133704df04cdc12dc1337049b04cdc061c1337017104cdc099c1337027b011e4246608ea0919848c8266e09aa099b826c8266e09ce099b82728266e012a099b821281382123305cf048cc11d4123300dd048cc24641337042504cdc14441337053704cdc133c1337058104cdc15cc133704b304cdc016c1337002704cdc08b4133701a104cdc005c133700b104cdc02d40f39091984cd824660a1609198298824660aea091982b780256012a091884cdc0374133705cf04cdc266c133b050d04cec1404133b04bb04cec127c133b051304cec005c133b05a104cec05c4133b022d04cec0684133b01f704cec008c133b0283013e4266e01ba099b82378266e1336099d829982676097e099d8251826760a72099d80e982676004e099d80b882676045a099d80d082676121a099d812281e72133700dd04cdc016c1335) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6d90040c0e44010303930040c110c0103031b0040c0c740103031f0040c0a2c010300070040c003c0103002b0040c0244010301a10040c009c010305df0040c037c010304750040c10d4010304230040c1094010305350040c12c4010305770040c23d4010305cd0040c005c010305a10040c1e74010301f70040c15a4010306b50040c0114010300430040c021c010302870040c10c4010309470040c00940103027d0040c09fc0103055f0040c10b4010300a90040c02ec010303c30040c0bbc010304330040402460ae200918211815ca005707d90015c009c005705df0015c1f54005707d70015c19540057098f0015c257c005706dd0015c1f6c0057065d0015c1b64005703910015c0e4c005704430015c0c6c0057031d0015c0c7c0057028b0015c001c0057000f0015c11d4005704710015c0964005709950015c2464005708ed0015c15c4005705c90015c156c005704270015c062c005709470015c15bc0057026d0015c1e8c04c9000f82bf8003e096a000f82738003e09a2000f82ba8003e0846000f82e68003e002e000f82d08003e0bbe000f82c08003e030e000f83d08003e006e000f80118003e0f1e000f822e8003e0f1a000f81f481df2000f07d50003c1f5c000f06d90003c257c000f098f0003c1f6c000f065d0003c1954000f03930003c0c7c000f031d0003c0c6c000f04430003c1b74000f07d90003c19ec000f06770003c11b4000f05cf0003c001c001f05390007c13f4001f) (ReplayFast.packedGroup 1 0x40c1f54010307d90040c1f5c010306550040c263c0103095f0040c1b74010307db0040c19740103))))
def a0 : List (Nat × Nat) := [(3,0x7101fc0f306082b8122079), (7,0x4041fc0f307003041700a904f027013007e03c00ec06e020), (21,0x1c407f03cc1820ae04881f403e01d), (64,0x1c407f03f41e60c1057024403e01d), (72,0x4041e60e006081f00f0060), (74,0x1760a804001fc0f207101d80dc05e029), (325,0x7101fc0f306082b8150091), (1225,0x2fe09804001e40ec06101b808003e019)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf81378003e046e000f811a8003e12ae000f847f82162000705a10001c061c0965000183ed800060cba000183ea800060fae0001836c8000612be000184c7800060caa000181c8800060846000180c580006000e0001823a8000607260001818f80006063a0001818d8000608860001836e800060fb2000180008000e0006000f82d08003e0966000f84ca812d2000705c90001c17140007059b0001c16fc000705c30001c03740007067d0001c19ec0007046d0001c1264000704b90001c1344000704cf0001c005c000705a50001c0684000702590001c099c0007026f0001c0a4c000702710001c09e4000702730001c1e74000706d50001c00e40007092d0001c1a64000709410001c06bc000701b10001c10f4000700b90001c10cc000704690001c082c000701ed0001c0824000702370001c02a4000708590001c007c000703570001c1c540007093d0001c019c000703370001c0c8c09fd000183ed800060cba000183ea800060fae0001836c8000612be000184c7800060caa000181c8800060846000180c580006000e0001823a8000607260001818f80006063a0001818d8000608860001836e800060fb200018236800060cea000180078000608fe0001824c8000609720001826880006099e000184ac800060b9a0001800b800060342000182f080006100e000180158000610360001825d800060f6e000183de800060f86000183e4800060f9a000184b880006017600018375800060046000180128000602d20001800180006000201e380e48078e005a01e380178214a039305e100e4c09640393001700e4c03740393079d00e4c238c0393026f00e4c08d4016d000f83ec8003e0faa000f80c58003e01ba000f83eb8003e0db2000f84af8003e131e000f83ed8003e0cba000f832a8003e0726000f818f8003e063a000f818d8003e0886000f82ef8003e004e000f83d08003e008a000f8007807260b0201c98259807260342079c8007c1f54001f07d70007c1b64001f095f0007c263c001f07db0007c1974001f06550007c0e4c001f031d0007c110c001f018b0007c1f64001f05df0007c1e84001f00790007c0114001f00370007c009c001f00dd0007c001c001f044f0007c0e44001f04750007c0c7c001f031b0007c1b74001f04350007c19f4001f067b0007c19cc001f06670007c19bc001f09950007c13f4001f04b50007c1f4c001f04970007c25ec001f000f00e4c17340393001700e4c1b8c0393078f00e4c1e740393058700e4c1ed40393051300e4c008c0393002500e4c1ba40393058b00e4c1e34039307bb00e4c05a40393000300e4c15b40393093900e4c1f04039303c500e4c10bc0393059100e4c1654039307c700e4c240c0393078700e4c160c0393025b00e4c0d5c039307f100e4c1f9c0393033700e4c2204039307fb00e4c149c039301e300e4c026c1291018b80038062e0fb6018b832e8062e0faa018b83eb8062e0db2018b84af8062e131e018b832a8062e0722018b823a8062e0726018b818f8062e063a018b818d8062e0886018b836e8062e0fb2018b833e8062e0cf6018b833a8062e09a6018b82738062e09be018b82718062e0902018b825b8062e0936018b84cb8062e0846018b82138062e12b2018b82ef8062e0b9a018b82d08062e04b2018b80c38062e09c2018b83d88062e103e018b83db8062e0f7a018b83e18062e0f92018b83e68062e12e2018b80158062e09aa018b806d8062e006a018b821e8062e0172018b81ab8062e066e018b826b8062e0136018b80f38062e0b66018b81328062e04e60074806dc096401b700df006dc09b401b70285006dc2504016d00bb812c802ee01be00bb8135802ee050600bb84a0802da010306690040c199c010304570040c05bc010307790040c0f640ef9002b833e800ae0cf2002b8336800ae0646002b81a9800ae0872002b84a6800ae07d2002b83c6800ae0f26002b80ae800ae02de002b80da806aa000f07db0003c1974000f07d50003c1f5c000f06d90003c257c000f098f0003c1954000f03910003c11d4000f03930003c0c7c000f031d0003c0c6c000f04430003c1b74000f07d90003c19d4000f028b0003c001c0057000f0015c037c0057002b0040c1364010304d30040c137c010304e30040c1204010304b70040c126c010309970040c108c010304270040c2564010305df0040c1734010305a10040c0964010301870040c1384010307b10040c07dc0103081f0040c1edc010307bd0040c1f0c010307c90040c1f34010309710040c020401770281005dc2504017700ab005dc02dc0177026b005dc008c01770793005dc11740177078d005dc0fa40ef900b7812c802de0ce600b78338802de0cde00b784ab802de04ca00b78400802de03b207e48040c061c010305df0040c0a14010302890040c0a4c010306bd0040c239c010302650040c10c4010304d70040c119c1261002b83ec800ae0faa002b83eb800ae0caa002b84c7800ae12be002b836e800ae0fb6002b832e800ae0db2002b81c8800ae0726002b8221800ae0636002b818e800ae063e002b8145800ae000e002b8007800ae01be002b823a800ae086a002b833b800ae00560081825f80206099a0081824c8020609920081821180206084e0081800b80206034200818267802060996008182f08020604b20081838f802060e92008181438020605120081814980206098a0081801c8020611ce008182198020600260081825e80206098e008183238020605a2008181e1802060d8a00818177802060c46088e8015c1f64005707d50015c1f5c005706550015c263c0057095f0015c1b74005707db0015c1974005706d90015c0e44005703930015c110c0057031b0015c0c740057031f0015c0a2c005700070015c003c005700df0015c19b4005706750015c177c005700270015c00ac010300910040c068401030081005bc15f4016f04b3005bc1734016f05a1005bc1e74016f0045005bc010c016f0947005bc1e3c016f0561005bc236c0f19) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1836c8000612be000184c7800060fb60001832e800060caa000181c980006063a0001836e800060722000182118000610ce000183ec8000603160001806e80006000e0001823a80006063e0001818d8000608860001821a800060ce600018336800060cea00018000800260012001f800f800ae004e002b80c3800ae030a002b82c0800ae0966002b82b0800ae0342002b82e6800ae002e002b835a800ae0f3a002b8218800ae0086002b83c7800ae004a002b83c6800ae085a002b81e5800ae05de002b8170800ae0d8e002b816c800ae10be002b81cb80eda003f00dd000fc003c003f066b000fc19a4003f0667000fc19d4003f047f000fc1264003f04b9000fc1344003f04cf000fc2564003f05cd000fc0684003f0259000fc05fc003f0179000fc201c003f081b000fc1edc003f07bd000fc1f0c003f07c9000fc1f34003f07f7000fc2044003f06eb000fc08dc003f0283034c4003e0ce6000f83388003e112a000f82fd8003e0bfa000f83f281ffa001300dd0004c19f40013067b0004c11b4001305c30004c166c001305c50004c1724001305f10004c000c001304990004c12e4001304d10004c133c001305a30004c0684001302590004c060c001301790004c003c0013043d0004c02e40013002d0004c0d5c001303370004c12f4001301e70004c1acc001302930004c09cc001306990004c01cc001302370004c10c40013084b00044003e04b2000f800b8003e01ba000f83ce8003e11c6) (ReplayFast.packedGroup 0 0x18335800060cce000183ea800060fae))))
def a1 : List (Nat × Nat) := [(0,0x1c407f03e41e60c104881e00e2061), (1,0x3f01e6098030817403a015), (3,0x3880fe079830415c091), (7,0xe0a0f3), (64,0x1f20f307803801700a804c0184092019), (91,0x38185f01f80f304001fc0fa071033017007803b), (109,0x38184741f80f304001fc0fa07102e00f0076037), (197,0x7101fc0f306082440f001e), (228,0x38183f01e609e04001fc0fa07102f0170076037010007c034019)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d8013800f6045a003d800b800f60b42003d84ac800f60f62003d840c800f60f6a003d83dd800f60f82003d83e3800f60b06003d801e8019e034a006780d48019e102a006784068019e0fe20067830d8019e02d60067811e8019e04820022801ec199c007b066b001ec19a4007b04f5001ec19d4007b048f001ec2564007b07b1001ec2064007b07b5001ec1eec007b07c1001ec1f1c007b0583001ec253c007b0813001ec15d4007b022d001ec137c007b00dd001ec11d4007b08e3001ec00ac007b0259001ec15bc007b042502b94001e0faa000780008001e0b9e000782378001e0fb60007832e8001e0fae0007836c8001e12be000784c78001e0caa000781c88001e08ea000781c98001e063e0007818e8001e0636000782218001e0fb200078003800f60932003d8268800f6096e003d800b800f602e2003d806f800f6045a003d80d0800f61326003d834c800f6017a003d8357800f60086003d8122800f60046003d82e4808f2000f07d50003c0004000f05cf0003c11bc000f0007001ec1f6c007b065d001ec1f5c007b06d9001ec257c007b098f001ec1954007b0391001ec11d4007b0393001ec0c7c007b031d001ec0c6c007b0443001ec1b74007b07d9001ec10d4007b000f001ec19ac007b0669001ec199c007b0675001ec177c007b003d0033c134c00cf04e70033c120400cf049b0033c037c00cf022d0033c256400cf05a10033c05c400cf07b10033c207c00cf07b70033c1ef400cf07c30033c1f2400cf07cd0033c019c015300730054c029c015301870054c05ec015304e50054c1fdc015304250054c2044015304e10054c1bac015301b50054c0904015302830054c1a740153090d0054c082404f900a782ef8029e036200a780db8029e051e00a7801a8029e017a06988039c11bc00e7061b0039c060400e7023d0039c09440361006782698019e0cea006782408019e12b2006783d88019e103e006783db8019e0f7a006783e18019e0f92006783e68019e0936006780b88019e0b42006782378019e086a006780078019e0cd6006783348019e0cce006780ce8019e0326006780cc8019e09ba006783fb8019e05c2006784088019e0c36006780c08019e047a006781218019e0482006781288019e0062006780108019e0356006782188019e085a0067822d80bba007b07d9001ec177c007b07d5001ec173c007b0673001ec19c4007b0667001ec0374007b0027001ec00f400cf04b50033c1f4c00cf097b0033c005c00cf05a10033c05c400cf001f0033c161c00cf07b50033c008c00cf07bb0033c00dc00cf07c10033c1e8400cf07c70033c060400cf05830033c1fc400cf08810033c161400cf087f0033c17ec00cf05fd0033c1f9c0ff9003d83ec800f6004e003d83ea800f601ba003d82ef800f60b9e003d8237800f608ea003d83eb800f60caa003d84af800f612b6003d8007800f60cfa003d833c800f60cd6003d8334800f608da003d8333800f60cea003d8116800f60342003d84ca800f6003e003d8259800f6093a003d823e800f6084a003d84ac800f6095e003d8401800f61036003d83db800f60f7a003d83e1800f60f92003d83e6800f612e2003d8015800f60872003d8053800f60032003d800d800f606a6003d8191800f6093e003d80e9800f6007a0067801d8019e00ce00738408801ce0fee00738130801ce02f60073834c801ce120a00738479801ce050a00738147801ce0136007382ca801ce0e4a092e8033c11bc00cf061b0033c060400cf01670033c08fc00cf025100d8400f608de003d8122800f6050e003d83a9800f6121a003d813e800f60d32003d80b3800f603e2003d80f6800f604c208588015c08b4005700dd0015c173c0057046f0015c19cc005706710015c19bc005708e30015c00f40057025f0015c02d4005702450015c0a1c005707e50015c02c4005707530015c09f40057060b04004007e0b9e001f800b8007e0b42001f80b88007e0f3a001f80218008a000300070000c1f54000307d70000c1b640003095f0000c263c000307db0000c1974000306550000c0e4c0003031f0000c0c740003031b0000c110c000306dd0000c1f64000304350000c19cc0003066b0000c19b4000306750000c062c000300dd0000c0004003f057f000fc15c4003f04cd000fc12c4003f01a1000fc177c003f0027000fc1734003f0017000fc1684003f06b5000fc1e74003f0431000fc0114003f0043000fc1e84003f0947000fc1e3c003f0025000fc117c003f055f000fc1e34003f042d000fc0f2c003f02ef000fc0b84003f06c7000fc0b64003f085f000fc0e5c076d000183ec800060faa000180c58000601ba000183ed800060cba000183eb800060db2000184af80006131e0001832a8000607220001823a8000607260001818f80006063a0001818d8000608860001836e80006001e00018335800060cd200018333800060cea0001821180006084e000180008007e09ea001f82b98007e0992001f82ba8007e095a001f82478007e0ade001f82f08007e004e001f812c8007e002e001f82d08007e12b2001f83d88007e1032001f83da8007e0f76001f83e08007e0f8e001f82c18007e129e001f84098007e0012001f800f800ae034a002b840a800ae101a002b83f8800ae0312002b806d81e82003f00dd000fc009c003f0573000fc0964003f04ad000fc005c003f0009000fc199c003f066b000fc19a4003f04f5000fc19d4003f048f000fc2564003f07b1000fc2064003f07b5000fc1eec003f07c1000fc1f1c003f0583000fc253c003f0813000fc1684003f05cd000fc11b4003f079d000fc0724003f0043000fc05f4003f0189000fc21ec003f0023000fc213c003f045d00ba40026046e000980d48238a000307db0000c1974000307d50000c1f5c000306d90000c257c0003098f0000c1954000303910000c109c000304230000c062c000304750000c0e4c0003031d0000c0c6c000304430000c1f64000300010004c132c0013057b0004c26540af1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x67840a8019e0f6a006783dd8019e0f82006783e38019e0b0600678033802a602ca00a980b5802a6101a07f08033c185c00cf04ad0033c173c00cf00230033c001c00cf02410033c09ac00cf08370033c08bc00cf023b0033c23fc00cf060304a8400f60cd2003d8333800f60be6003d80b5800f6101a07f08003c008c000f0241011e400060fb60001832e800060faa000183eb800060db2000184af80006131e0001832a8000607220001823a8000607260001818f80006063a0001818d8000608860001836e8000612b6000183ec80006001e00018335800060cd200018333800060cea000180008001e08de000782e78001e000e003d827a800f60992003d826f800f60aea003d8256800f6091e) (ReplayFast.packedGroup 2 0xb5833a802d6097200b5840d8201a015305df0054c06040f41006780078019e0cd6006783348019e0cce0067833a8019e09ea006782648019e09be006782568019e091e006782b98019e0ade006782ef8019e002e006782d08019e12b20067830b8019e0f62006784808019e1032))))
def a2 : List (Nat × Nat) := [(0,0x1c407f03cc182091), (3,0x7c026010007903b01d00b0038010006402c014), (4,0x10007f03d015c07c037010007c034016), (15,0x4f02600f206102f00f806e02000f8074034019), (21,0x38183f81e609e04001fc0f207102f00ec06e032010007c034016), (30,0x1b60d320f303c817c0b2019), (51,0x3f01f00f3078038013c09c04c02000f206001d80dc064020), (57,0x38010007903b01840bc05802a80e004001d), (83,0x38017609c04001fc0ec06102f01700b003e01d808003a014), (84,0x11c04e01840aa03b010007c03a014), (90,0x5d02be83cc13801c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5806e802960f3a00a5805f80296096600a5812c812d2008300010020c11e4008308a90020c193c008300270020c177c008304410020c263c008304350020c19f4008306790020c19b4008306750020c0e4c008306f10020c0bac008300cb0020c10c4008302c70020c10cc008306c70020c230c008306870020c18cc008306350020c0d4c008300a50020c000c008300450020c00ec008300410056c0684015b0017025a4000e087e000380198000e000606a48052c1104014b04a50052c25fc014b088b0052c14fc014b05470052c1684014b015b0052c06840d6d007d8213801f60cb6007d8000801f608f2007d84c7801f6086a007d8336801f60cea007d81bf801f606f6007d81b8801f60fbe007d846f801f60c56007d84b7801f61186007d8175801f600ce007d81d2801f60746077c8033c10d400cf066d0033c199c00cf066f0033c19d400cf07430033c199400cf077d0033c1b040ef10035833c800d60cee0035835c800d60e86040c8005c0004001704790005c10fc001708af0005c009c001705df0005c11040017000b001ac1514006b0655001ac2234006b0455001ac0d64006b0361001ac0d94006b0535001ac15fc006b01a1001ac00d400cf00450033c03dc00cf0067003ec235c00fb05b7003ec1f7400fb00f3003ec0dcc00fb0093003ec023c00fb08df003ec143c00fb06470291400d60962003582d0800d6004e003582ef800d6087e00358449800d200cf04410033c011400cf00c30033c03dc00cf003b0033c235c00cf00c10033c1f7400cf007d0033c21dc01e5003582be800d60cc600358013800d60bbe0035821f800d600020035823c800d6131e0035821a800d60cf60035833b800d60f42003584a3800d60d4a0035822f800d60abe00358218800d6082600358208800d606fe003581bd800d60756003583c181f7a001704b10005c1684001704930005c009c001705df0005c10fc001704410005c11dc0017067b0005c19dc001709610005c16d4001700dd0005c002c006b0893001ac1e84006b0947001ac15f4006b045f001ac157c006b0663001ac104c006b06c9001ac1074006b078d001ac15fc006b0799001ac0684110d000b800b8002e0b9a000b82208002e0cf2000b82368002e006e000b80228002e0166000b83758002e0046000b83ce8002e015a000b80578002e02d2000b80d08002e032a000b83078002e10a202388000c263c0003067b0000c19e40003046d0000c199c000306750000c1f54000307d70000c1f64000307db0000c256c0003095f0000c1954000306d90000c1974000306dd0000c0e4c000303910000c110c0003031b0000c0c740003031f0000c11d4000300010005c11cc0017041d0005c22240017041f0005c00d40017057d0005c124c001704f90005c1f84001704e30005c15c4001704cd0005c12c4001705e10005c061c001709590005c161c001700dd0005c005c001705a10005c009c001705cd0005c1b8c001707b10005c1e84001708190005c00dc001700450005c1ed4001706eb0005c008c001700250005c1e74001706e90005c1eec001701690005c162c001704610005c0654001705690005c1f04001704150005c1f1c001703f90005c160c001705350005c1fc40017000b0033c220400cf08530033c21fc00cf05890033c1874106900358007800d60cd600358334800d60cce0035833a800d60b9e00358033800d6006a00a5825980296093600a5824e8029608fa00a5824c80296095e00a582f0802960c2e00a580c38029601ba00a584ac80296004e00a5840180296103600a583db802960f7a00a583e1802960f9200a583e680296014a00b182d3802c60b5200b1805d802c60e9600b18055802c6102200b183fb802c604ba00b18373802c60db600b18137802c604ea00b18421802c6035e00b1836a802c6007600b1837f802c608b200b182cc802c6028200b1800c802c60c2a00b18423817ba015705cf0055c058c015702310055c06c401570251011e40296096600a582f080296093200a583d08029604da00a5841a8029604c600a582228029608ce00a580f38029603ca00a5825080296095200a5816880d0a006b0067001ac173c006b0171001ac02e4006b00a5001ac02ac006b0017001ac08f4006b04b7001ac090c006b027b001ac1684006900a5803380296017200a580b8802960b9e00a58007802960ce600a58335802960cd200a58236802960ce200a58333802960cde00a58052802c60b8600b182cd802c60b4200b182d2802c612b200b1825c802c6096e00b18267802c6099600b1805a802c601ba00b183db802c60f7a00b183e1802c60f9200b183e6802c612e200b1805d802c601be00b1836a802c60f3a00b183fb802c6017a00b18408802c6046200b1811e802c611ca00b18126802c6107e00b180f0802c603b200b18058805960c22016583f28200201bf0171006fc173c01bf0043006fc06e401bf0245006fc09bc01bf01b1006fc228401bf023d006fc23fc01bf0179006fc181c01bf01cf006fc08c410b100bb8007802ee0cd600bb8334802ee0cce00bb80ca802ee033600bb83fb8204201730667005cc18640173061b005cc185c017304e5005cc133c017307d1005cc25dc017300dd005cc009c01730587005cc1ed40173001f005cc21fc017307bb005cc2204017307c1005cc1fc40173058303e34029602e200a582e780296004600a5813580296048200a5801b802960cce00a5800380296047600a58052802e6006a00b9805d802e60bbe00b98054802e60f4200b9805c8037e030e00df83f88037e12ee00df82c18037e0f6a00df83e38037e0f8207ba805dc119401770241005dc133c017704cb005dc1784017708eb005dc074c01770837005dc1e34017704bb005dc1114017702bf0198402e6006e00b982e7802e60bbe00b98013802e60f4200b9841b802e6003e00b980c3802e60c0600b98440802e60fa200b982c3821fa006b04b7001ac1394006b05df001ac061c006b0267001ac02f40069) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4770020c263c008304350020c1b24008303990020c02b40083077d0020c0e74008303a30020c02940083038d0020c1c44008306f10020c0bac008300410057c10c4015f06370057c191c05a500ad8000802b608f200ad823b802b6073200ad820f802b608c600ad821f802b6115e00ad803e802b6084e00ad8211802b60cb600ad84c7802b607d200ad81d2802b6073e00ad8052802b6071a00ad802081c42014b00270052c177c014b04410052c11dc014b04350052c19b4014b06750052c1f74014b07df0052c234c014b019f0052c227c014b08c30052c0bbc014b04310052c000c014b00450052c030c014b02850052c0294015b088b0056c150c015b05470056c03840e6d00a58220802960b6a) (ReplayFast.packedGroup 2 0x2b6004e00ad82ef802b6088200ad8231802b60cda00ad833a802b600ce00ad8378802b6086600ad8461802b6086200ad8001802b6008a00ad801d802b6034200ad80cf815b20083041f0020c118c008300010020c11e40083043f0020c22bc0083007d0020c109c008304230020c196c0083))))
def a3 : List (Nat × Nat) := [(0,0xe203cc182091), (1,0x2380fc07982600c203c010007403400c), (5,0x7c03cc18209804882000f006101d808003e01d), (26,0x4001f20f307002e0130078), (32,0x10107c83cc1920c104c024410006101d808003e01d), (51,0x1f20f307803801a00c806282e01600a004c024411c084), (62,0x10107c83cc1c00c105f8260128091), (82,0xe283f81f80f3078034017c0b8058026012208804202000c204001d808003e01d), (85,0x3e01c008003c81d00c205e02e015c06e020), (86,0xfe07e03e41e60f0068032018a0b8058028013009104402100c203e01d808003e01d), (92,0x7e03cc13c09c04c01e40ea06101d80dc040019), (93,0xd5e0f3030817c0a801f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5df0041c10fc010704630041c15a4010707df0041c067c010700cb0041c01e40107078d0041c1b24010702bd0041c157c010701850041c0554010701af0041c0294010701b70041c10dc128d007980cf801e60cea007984ac801e60f620079840c801e60f6a007983dd801e60f82007983e3801e60b0600798220801e608f20079823b801e60cd600798334801e60cda00798333801e60cfe00798082801e6020600798083801e602ae00798061801e610fe007983f8801e612e2007983e6801e60f92007983e1801e60f7a007983db801e61036007983d9801e60fda00798467801e60e060079801d801e60232007980b0801e602a2007980dc801e6029e00798406801e60d56007982fb81fd200bb000b002ec196400bb031f002ec009c00bb05df002ec110400bb0001002ec11e400bb0477002ec263c00bb0435002ec19e400bb0677002ec19b400bb0667002ec19bc00bb0675002ec02b400bb06b9002ec103400bb040f002ec1e3400bb045d002ec119400bb067f002ec040c00bb0107002ec02f400bb07df002ec032c00bb00c3002ec199400bb00df002ec1c7400bb0433002ec1b1c00bb0079002ec10b400bb02bb002ec0ad400bb0687002ec10bc00bb005d0041c1c0c0107003b0041c055c010700f90041c14bc010705090041c024c010705d10079401760cd6005d8220801760cd2005d82318017610c2005d833d801760cf2005d8236801760342005d80cf80176032a005d80cd80176015e005d829780176091a005d8279801760a12005d820d8017610a6005d80498017600ba008382348020e119a008380448020a00f3066d003cc19d400f306c7003cc032c00f3043b003cc009c00f305df003cc1bc400f30431003cc0b2400f302d1003cc1a1c00f30633003cc18d400f302ff003cc194400f30437003cc1c2400f300b1003cc1a9400f3019f003cc01e40283052f00a0c14240283051d00a0c024c0d2500df83378037e0cce00df80008037e08f200df84c78037e08ee00df818f8037e0cb200df83c68037e0cfe00df805e8037e018600df83328037e0cd600df82208037e0cd200df82318037e10c200df833d8037e0cf200df83398037e0cda00df83388037e0cea00df822d8037e079e00df84c48037e057600df83b38037e086600df83638037e0e0600df80d08037e015e00df820d8037e08d203fc8061c189c018706250061c18a40187039b0061c1bc4018705590061c116c0187019f0052402f6063e00bd8000802f608f200bd84c7802f6086a00bd805e8030e0c4e00c383128030e0de200c3817280bc2017b0001005ec11e4017b098f005ec10d4017b066d005ec199c017b066f005ec19d4017b0665005ec25bc017b08c3038e402b6063e00ad8000802b608f200ad84c7802b6086a00ad8336802b60cce00ad8337802b60cea00ad8020802b6015a00bd84b7802f6118600bd847b802f60d1a06648056c0c7c015b00410056c109c015b041f0056c108c015b06590056c0004015b04790056c11dc015b098f0056c1f7c015b00af0056c032c015b00ad005ec10dc017b00b3005ec02c4017b00bd0061c0f5c0187039f03be402f6019600bd8058802f608b600bd8013802f60bbe00bd821f802f6088200bd8231802f60cda00bd8236802f60cea00bd83c6802f60ece00bd8081802f6020e00bd8219802f60d8e00bd801d802f60e0600bd8022802f6024200bd83d0802f6030e00bd827d802f6092a00bd829b802f60af200bd82b5802f6012e08c48059c0aec016702f70059c0af40167077903be402c6004e00b182ef802c6088200b1821a802c60de200b18175802c6086200b18219802c60d4a00b18022800ea015b00010056c1f7c015b03850056c032c015b068b0056c107c015b00af0056c0c7c015b00410056c109c015b06590056c10ec015b00270056c263c015b07110056c02b4016300b10059c0af4016703d7017c402c6000200b183ef802c6070a00b1820f802c6015e00b1818f802c6008200b18213802c60cb200b1823c802c608ee00b184c7802c6086a00b18333802c60cde00b183c6802c6110a00b18332802c60e3a00b18219802c60e0600b180ab802c602ba05668056c009c015b05df0056c118c015b04790056c11dc015b04350056c199c015b066f0056c116c015b00a50056c0aec015b03a10056c2304015b02e90056c22a4015b078d0056c2214015b06650056c10bc015b044d0056c19fc015b01070056c06b4015b07030056c0eac015b03450056c06dc015b01b90056c0704015b044b0056c1abc015b00c10056c1674015b058d0056c16ec015b05b10056c23ec0d4900a5821d8029608c600a5817c8029605fe00a5822e80296087200a580d680296037206ae8020c0004008304790020c263c008304350020c189c008306250020c18ac008306290020c1bc4008302f10020c1c44008302e503ef4002e087e000b82208002e08c6000b80008002e08f2000b823b8002e115e000b8005801060cb60041801a801060846004182138010600fa0041820f80106008200a583c6802960cfe00a58056802960fba00a583ef80296033e00a580ab80296113e00a58052802c6073600b182b0802c60aba00b182b1802c60a7a00b180c3802c603ea06848052c0004014b00ad0052c1f7c014b00410052c109c014b065b0052c118c014b07430052c1df4014b07790052c107c014b04790052c10fc014b08af0052c01f4014b04230052c263c014b067d0052c19dc014b066d0052c19d4014b096f0052c230c014b00a50058c019c0163032f0058c0e040ca500ad8020802b6084e00ad832d802b608c600ad83a1802b60efa00ad83bc802b608ca00ad83c6802b6083e00ad8211802b6000200ad823c802b6087e00ad8457802b6004e00ad8220802b6131e00ad8065802b6071a00ad8388802b6112200ad8323802b6065e00ad8056802c608b600b184b7802c60ece00b18219802c6015e00b1801d802c60e0600b1810c802c602de00b18436812ca015f01a10057c067c0ad9) (ReplayFast.packedGroup 4 0x5c009c0017043f0005c1104001704630005c00040017067b0005c19e4001706770005c19ac001706690005c002c010f04750043c02f4010f00890043c1964010f005d0043c1f7c010f08610043c0aac010f02b30043c032c010f00ef0043c0a7c010f057d0043c15ac010f05790043c1604010f040f0043c067c010f08890043c1ca4010f03650043c106c010f03e50043c14dc010f05470043c11a4010f05110043c004c010f09270043c021c00750089823180226087e0089823a80226017a0089801380226088200898041802260962008980448030e008a00c382be8030e054e00c3814b8030e055600c382bb8030e0afe00c383ee8030e111200c381b28030e033e00c3822a8030e0f3a0544805ec19ec017b0677005ec11c4017b0663005ec258c017b0413005ec0ee412d900ad823a802b60cf600ad833b802b608be00ad80c7802b60afa00ad83318104a011304630044c020c011304b10044c1684011300270044c177c0113043f0044c19ec011306770044c224c011307a10044c15f40113045f0044c198c08250083832d800d200bb0001002ec11e400bb0477002ec263c00bb0435002ec19b400bb0675002ec0c7c00bb00bd002ec0e6400bb08c303464002e0002000b823c8002e08ee000b84c78002e086a000b83368002e0cea000b800580176063e005d832c8017600ba0083804180226017a008981cc802261186068c8041c1f84010705870041c13e4010704930041c009c0107))
def a4 : List (Nat × Nat) := [(5,0xf306082440f006101d808003e01d), (32,0x2020f30608280122085), (46,0xf30678304132091), (60,0x1d5838a0f306702e01600a004c8244100061027812407c022010007c034012), (65,0x4001f20f30700304130078), (82,0xb8050026412808804001840bc05001f008003e01a), (86,0x3e01e60c104081e00c205d), (87,0x1fc0f306701840be01f), (88,0x6802c0140091044017807c03b010007c03a014), (89,0x7c83cc1e00b804c8254122089), (94,0x2000fd079838018209c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb00afc22c402bf06e900afc00ec02bf059100afc127402bf074700afc004411e1013b8231804ee0362013b8369804ee02e2013b80b6804ee0952013b836481e32017f011f005fc02e4017f0187005fc002c017f0617005fc118c017f043f005fc02f4017f0087005fc11bc017f0027005fc177c017f0001005fc11dc017f0435005fc11b4017f07dd005fc1754017f00cb005fc02fc02770045009dc03dc027701b7009dc090c0277026d009dc1abc027700f3009dc06c4027706ab009dc1b9c02770263009dc167402770747009dc059c0277016d009dc116c0277013b00afc083402bf084d00af402fe000200bf83ee802fe019600bf8345802fe08f200bf821f802fe018600bf8457802fe017200bf80c3802fe004e00bf82ef802fe088200bf8231802fe0f4200bf8019802fe116200bf82dd802fe086200bf8255802fe02ca00bf8438802fe096a00bf8391802fe04b200bf813a802fa02cb000100b2c11e402cb098f00b2c10d402cb067d00b2c19dc02cb037900b2c0dcc02cb037d00b2c194c02cb078300b2c18ac12dd011f80008047e08f2011f821f8047e0186011f84578047e0172011f80c38047e08c6011f805e8047e010e011f80058047e004e011f82ef8047e131e011f821a8047e0cfa011f833d8047e0cf2011f833b8047e08c2011f80d08047e033e011f83ee8047e0196011f80b28047e023e016b8019805ae1162016b8218805ae096a016b820b805ae06f2016b81b9805ae06fa016b8329805ae0f06016b8315825ba023f0001008fc1f74023f05d5008fc185c023f0477008fc263c023f0435008fc03dc023f01b7008fc090c023f026d008fc03cc023f0267008fc098c023f025b008fc047c02d7017100b5c12d402d7073d00b5c1cac02d704a300b5c025c095d011f83028047e08ce011f82378047e08c6011f82368047e0356011f811e8047e0476011f822d8047e0276011f81068047e08ca011f83038047e023e016b80af805ae080a016b827b8215202cb05d500b2c067c02cb01a100b2c118402cb043f00b2c19ec02cb067900b2c12ac02cb00af00b2c05c402cb05a100b2c22c402cb041700b2c0d9402cb003700b2c14fc02cb001700114030e000200c3823c8030e08ee00c3833a8030e00ba00c3806180596033e016582468059609e6016584ac805960f620165840c805960f6a016583dd805960f82016583e3805960b060165840480596017601658084805960206016582ac805960d92078c8061c00040187005d0061c1f7c018700cb0061c002c018705d50061c19640187031f0061c02e4018701870061c185c018704630061c10fc018700bd0061c021c0187046f0061c009c018705df0061c263c0187000f0061c19ac018706690061c199c018706750061c030c02cb048d00b2c13cc02cb095900b2c1ec402cb081900b2c1ed402cb07bb00b2c1f0402cb07c700b2c160c02cb080900b2c053c02cb043700b2c1e8402cb090100b2c011402cb01b700b2c090c02cb07f700b2c1abc02cb01b100b2c1d1c02cb016704084053e030e014f830b8053e087e014f823c8053e08ee014f80a08053e0d92014f815e8053e01be014f82ac8053e014a014f82188053e0276014f80198053e04da094280a0c10ec0283046f00a0c118c0283078d00a0c1c3c0283016d00a0c0bf4028301b100a0c10e4028301b903574030e000200c3802e8030e0fbe00c380658030e0cb200c3818f8030e087600c3805c8030e030e00c380058030e0c2e00c382318030e087e00c3805e8030e010e00c382378030e004e00c382ef8030e08f200c384c78030e0186014183d08050600660141821b8050608620141806f805060f1a014183878050602da0141817e8050603620141821c80506037206e8806fc10ec01bf02bd006fc0be401bf039d03784030e000200c3802e8030e0fbe00c380658030e063e00c382208030e131e00c3821a8030e0cda00c3833a8030e008a00c380db8030e04da00c3801d8030e0d5600c383698030e04ce00c382198030e002600c3822d8030e02b600c3812c8030e11ee00c382968030e0aba00c383948158a01730463005cc10fc017300bd005cc021c01730027005cc177c01730001005cc263c017307d1005cc13ec01730495005cc161c017300b90061c0c7c018706590061c0174018707df0061c15ac018700cb0061c067c018700790061c1e34018706c90061c0af4018705610061c0614018701550061c1b4c018700a50061c06dc0187043704a3402e608c600b9821f802e6017a00b98043802e6001600b982ef802e6088200b98000802e6096600b982d0802e6017200c380448030e01ba00c382a38030e0fbe00c382b58030e0caa00c384468030e06ca00c380658030e06c200c382c08030e01860536805cc118c017300bd005cc12cc01730171005cc176c01730479005cc22bc01730441005cc19f40173067b005cc19e401730677005cc1184017301a1005cc067c01730581005cc1f7401730417005cc0d9401730373005cc0de401730547005cc194c017305b5005cc005c017300b9006fc111401bf0837001140376096600dd82d080376001600dd80b8803760bb600dd80008037608f200dd821f80376115e00dd804380376004e00dd82ef80376088200dd84c780376086a00dd833e803760cee00dd8044803760a8e00dd832a80376111a00dd81b28037608aa00dd81b0803760b0200dd829b80376018600dd83ee8037606fa00dd81b9803760ca600dd83158037612de00dd83c180376016200dd821880376085a00dd835280376006e00208061c1684018700270061c177c0187043f0061c1104018704630061c235c018700450061c06e4018709470061c1bdc018705610061c1b240f19008980138022608820089806e8007a010f000b0043c009c010f04410043c118c010f00010043c0a6c010f02ad0043c0ac4010f02a30043c1604010f05790043c1f74010f07df0043c2224010f03650043c067c010f005d0043c1154010f05470043c007c0965) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbf823c802fe131e00bf818f802fe0cb200bf802e802fe01be00bf83ef802fe01960140805cc11d40173046f005cc12d4017304a9005cc1084017306c9005cc12bc0173078d005cc05b410e9008780058021e004e008782ef8021e087e008782208021e08c6008780008021e08ee0087805e8021e010e00b9805c802fe0c2e00bf80c3802fe018600bf808f802fe017e015f809d8057e036e015f80dc8057e04a2015f813c8057e0e62015f83d08057e0dce015f83918057e02be016b82d0805ae096a016b83ef805ae0e7a016b83a0805ae0946016b822a805ae0026003a80afc10fc02bf05df00afc1e8402bf059b00afc009c02bf003300afc185c02bf046f00afc110402bf046d00afc175402bf) (ReplayFast.packedGroup 2 0x18701870061c002c018706170061c11c40187019f0061c021c018704750061c009c018705df0061c10fc018700010061c11dc018707a10061c00cc018705bf0061c10dc018705a10061c10c4018700bf0061c04ec018702510061c09e4018702630061c1c8c0187013f005c402fe0002))))
def a5 : List (Nat × Nat) := [(67,0x100079830412206101d808003e01d), (68,0x1300790308178076037010007c03a019), (92,0x1c50bc04041e60c104c01f80fa0790308130070018), (95,0x3cc18209904a024411808003c81840bc05c01d808003e01a), (97,0x4701e60c104881f40c204f01d808003e01d), (110,0xfc079833c18209804881f00c205e01d808003e01d), (111,0xc906282e01600a004c825012208c), (157,0xe285801e609804001e40c205e02e013c04001f), (167,0x1c507983381700b0050026412809104001f40f206102f013807c03c010007c03a01a), (178,0x79833c1820bf04a0244118041)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf82ea802fe02e200bf82d0802fe0e1a00bf801b81a9200f30087003cc000400f3000d003cc1f7400f3038d003cc010400f3037f003cc0e2c00f3000b003cc175400f30027003cc177c00f30441003cc11e400f3098f003cc10d400f3056d003cc017400f3096f003cc222c00f304b5003cc1e0c00f30017003cc05c400f305a1003cc10c400f30023003cc00dc0d4900118000800460fba001182ea8004608f2001184c780046086a00118336800460cea001182b58004600ba001184b780046118600118259800460f06001181758004602e2001182d080046086200118216800460d4a0011801b81c32001b00870006c002c001b00270006c0004001b019f0006c030c001b00790006c003400230011005fc0374017f0581005fc1f7c017f036d005fc032c017f038b00a440046001a0011803c800460186001180cf80046010e0011823a80046001600118013800460bbe0011821f800460882001182318004600020011823c80046131e0011821a80046084a0011820e80046096a001182bd8004602e2001182d0800460112001180ad800460a92001180d6800460caa001180db800461116001184a3800460d4a001181bf8004606f60011808f800460862001183ef80046078607828006c01e4001b00c30006c067c001b00870006c11d4001b000b0006c009c001b05df0006c1104001b00010006c11e4001b04770006c263c001b04350006c19ec001b06770006c0384001b01410006c1f7c001b038b0006c0e34001b037f0006c0e14001b000d0008c050c0023045f0008c0614002301490008c109400230011005fc1044017f00bf00afc031402bf068f00afc10cc0075014982208052609660149800f80526111a054680a1c00340287000100a1c0504028707df00a1c01e4028700c300a1c067c0287008700a1c11d40287000b00a1c009c0287043f00a1c04ec028701b700a1c0704028708b100a1c00440965000d8043800360002000d80a0800360fbe000d81c28003606fe000d81c58003601c2000d803c800360186000d80cf8003608ea000d800580036004e000d82ef80036087e000d82208003608c6000d823b80036086a000d82dd800360b62000d82da80036111a000d82a380036084a000d80068050e0a860143805f8050e0e4a014380db8251a028300e100a0c01e4028300c300a0c067c0283008700a0c11d40283000b00a0c009c028305df00a0c10fc0283000100a0c11dc0283043500a0c03740283066300a0c10940283014100a1c0044028705bb00a1c16c40287000d00a1c02fc0287018500a1c251c028701b7009d40506010e0141806180506033e0141803c8050601ba01418212805060cc6014180708050608ea0141800580506004e014182ef805060882014182318050600020141823b80506086a014180628050603820141801d805060276014180a180506030a014180d680506017e014180b880506093a000c8008c021c002304250008c198c002300e10008c01e4002300c30008c067c002300010008c0074002304750008c002c0023046f0008c009c002305df0008c10fc002304410008c11e4002304770008c10d40023046d0008c0304002306ed0008c16bc0023000d0008c02fc002301850008c04240023010d0008c1b4c002301b70008c06e4002302510008c251c002300330008c1ba40023003b0008c16fc0023059b0008c1724002305930008c0044028307470429400760d1608d28006c0384001b00270006c118c001b000b0006c0004001b06c90006c1e34001b016d0006c021c001b04750006c21ac001b01b90006c1ba4001b04390006c1674001b019f0006c055c001b07030006c0034003b0011000ec0944003b01c5000ec0a3c003b01b7000ec11e4003b0477000ec041c003b0663000ec11bc003b05df000ec10fc003b098f000ec11b4003b0845000ec0504003b0755000ec117c003b07a1000ec16fc003b05c9000ec1684003b06f5000ec1d1c003b022d000e4050608660141823c8050608ee01418083805060d92014182398050608ea0141821a805060d1e014181d9805060756014181c68050605de014183ef80506085a014180a3805060292014180928050604fe0141812f82382017f019f005fc10fc017f0463005fc19ec017f0677005fc19cc017f066f005fc25b4017f04a9005fc13c4017f048b005fc1574017f0411005fc05c4017f05a1005fc056c017f0467005fc0fd4017f0761005fc1c0c017f044d005fc06dc017f0011005fc0034017f0731005fc23ec0d4900798061801e6010e0079823a801e6001600798013801e608c600798000801e6131e00798007801e60cd600798334801e60cce0079833a801e6063e0079832c801e600ba007983ef801e60196007981c2801e6017e0079822f801e60302007980bd801e60fee0079803c80506030a014182b08050609e20141824580506023e014182128050612b2014182ae805060f620141840c805060f6a014183dd805060f82014183e3805060fde014184088050602c60141811581dd200f3019f003cc118c00f30479003cc10d400f306c9003cc1e3400f3016d003cc055c00f301ad003cc1c0c00f301b9003cc10cc00f306e9003cc1a3c00f3059d003cc1d5400f307d1003cc13ec00f30587003c4047e0ac2011f820e8158a017f0001005fc0174017f07df005fc032c017f0659005fc0c7c017f019f005fc021c017f0475005fc002c017f0027005fc177c017f043f005fc047c017f07a1005fc00cc017f0437005fc10c4017d011f821d8047e033e011f82318047e008a011f80db8047e0dd2011f80d88047e0872011f822e8047e02da011f817d8047e057a078c8061c067c018700870061c11d40187000b0061c177c018704410061c118c018700010061c11c4018706170061c061c018700c3008fc06dc023f026d008fc06c4023f06ab008fc1b4c023f013b008fc099c023f016d008fc056c023f005d008fc0964023f078d008fc1f7c023f06c9008fc0dfc023f0563008fc22240ab9) (ReplayFast.packedGroup 4 0x46010e0011800080046001a001183ee80046071a0011802080046070a001181bf80046071600118065800460016001182ea80046003a0011823a8004608de00118013800460bbe0011821f8004608820011823c8004608ee001184c7800460ce600118236800460ce20011833a80046002200338212800ce083a0033803c800ce0342003380198022600ba008982468022609e6008982b3802260dde008984ac802260f620089840c802260f6a008983dd802260f82008983e3802260b06008984048022612e2008980448030e0b6a00c381168030e005600c3800c8030e003600c380618037601ee00dd807c80376020200dd8127803760e6200dd801d803760dda00dd8060803760b2a093e8061c19b4018706750061c03cc0187071b0061c1c14018700970061c14240187051d0061c14bc018706c70468402260cfa0089833c802260a7e008981a880226069e0089821c802260d5e0089807c8022601e60089838d80226012e00898284802260646052e8019c032c006700270019c177c006704410019c00cc011304ab0044c02240187088d029f400ce087e0033821a800ce0cf60033833b800ce0cda0033833a800ce12de00338461800ce0f0600338175800ce086200338216800ce017e00338257800ce0186003380198037608be00dd80c280376082200dd8347812a2018704630061c10d40187066d0061c19d4018700f70061c06dc0187071b0061c1c940187049f0061c1b040951))
def a6 : List (Nat × Nat) := [(6,0xf306082440c204f01d808003e01d), (8,0xf306082440f806101d808003e01d), (14,0xe2830417603b), (60,0x1fc0f306082440fc06101d808003e01d), (95,0x2600f206102080f004001d00d0064018008), (143,0x4041e60cc06081f80f804c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4410044c19cc011306710044c199c0113066f0044c154c0113065d0044c1dec011304550044c0de40113037f0044c0d6c011303590044c0d7c011300bd0044c14d4011305450044c1e7c0113057f0044c15f4011300130044c081c011302990044c1e04011303fb0044c03cc0113008f0044c025c011300930044c148c011305770044c143c011306470044c237c011308af0044c18a4011302bb0044c1a9c01130665003cc0f3c11f900338005800ce087e00338220800ce08c600338000800ce08f2003383ee800ce00660079803c8022600ba0089845780226010e008982a9802260cba008983bd8022606f200108043c0174010f00010043c11e4010f098f0043c19b4010f06750043c196c010f00830043c109c010f038d0043c1c44010f00410043c25bc010f08c30043c003400cd007982f2801e6087e00798220801e608c60079833c801e60cee007982a6801e60ad20079832e801e60cb6007983bd801e608aa007981bf801e606b6007981ac801e606be0079805e801e6081a00798041801e60a5e0079829f801e60ada00798057801e60ad60079822e801e60b960079814c801e6030e007980d8801e6038600798079801e6011e0079804b801e601260079828e801e60ace0079843981422006700010019c1f740067000b0019c10fc006704410019c118c0067000f0019c19ac006706690019c199c006706750019c11bc006705d50019c0ac400670033003cc10ec00f3031f003cc196400f3005d003cc153400f3048d003cc13cc00f3065d003cc256400f3077b003cc1ec400f30455003cc0dfc00f30359003cc0d7c00f30819003cc02f400f3053f003cc15b400f300af003cc1ed400f3056b003cc08b400f307bb003cc185c00f30187003cc1f0400f300ab003cc1f1c00f30583003cc202400f3006f003cc117400f30167003cc05b400f30811003cc1e3400f307f7003cc0af400f30029003cc095c00f302fb003cc10e411c5006f8237801be08c6006f811e801be04a201b08019c0004006707dd0019c0ac4006705d50019c11bc0067000b0019c10fc006704410019c118c0067006f0019c00cc00f3054d003cc12ac00f3065d003cc05c400f305a1003cc1dec00f3037f003cc0d6400f3035f003cc02f400f3053f003cc15b400f3056b003cc005c00f3022d003cc185c000d006f8158801be0baa006f8237801be087e006f8220801be08c6006f8324801be0716006f832a801be06f2006f83bd801be017a006f8438801be0a76006f8253801be0aaa006f82ab801be002e006f8116801be02e2006f82d0801be0c2e00068019c002c006700330037c01bc00f30663003cc19740aa9006f8019801be0002006f823c801be087e006f8457801be0022006f8158801be0baa006f8005801be0882006f8231801be131e006f821a801be0cfa006f833b801be0cda006f833a801be0ef6006f8329801be094e006f82aa801be0c56006f80b8801be017a006f84b7801be1186006f81c6801be084a006f820e801be05d6006f8006801be0aa2006f82ab801be085a006f83c6801be0342006f8386801be02ba006f80da806b2006700010019c11e40067043f0019c22bc006700110019c0ac4006705e50019c002c006704410019c118c0067098f0019c10d40067066d0019c19d4006701870019c00cc00df04730037c1d0400df08890037c0e3400df03850037c1c4400df00410037c1dec00df096f0037c230c00df04a70037c154400df07830037c003400df01710037c168400df04310037c1e3400df015d0351400ce030e0033830b800ce08e200338158800ce0baa003382f2800ce08c600338019801be0cba006f832f801be094e006f82ab801be0a32006f80b8801be0b42006f806c801be0342006f80d8801be036e006f80e1801be04f2006f835e801be01e6006f80378098a006701870019c185c0067046f0019c10fc006704410019c118c0067067d0019c19dc0067077b0019c194c006704a70019c155c006704450019c05c4006705a10019c0684006701b10019c06d4006702510019c20e4006700230019c08f4006700a10019c22340a75001180008004608f2001184c780046086a0011833e800460cee00118336800460cce00118337800460cea001181b98004606fa001180b2800460ca6001183138004612de0011846180046001a00118332800460d8200118168822a2001b00010006c11e4001b098f0006c10d4001b096b0006c1b341151000b821f8002e0882000b80008002e08f2000b84c78002e086a000b83368002e0cea000b82ef8002e004e000b800580036010e000d823a80036001a001183ee800460baa001181c580046071a001181bf80046008200118008800ce08e20033830b800ce030e00338019801e6115e00798388801e6088a00798044801e612de00798461801e60f0600798175801e6086200798216801e600060079805f801e6048600798136801e604c600798133801e604b20079803c802e6017200c382108030e03ca04ae8044c177c0113043f0044c12ac011305a10044c22c4011308350044c16d40113088d029f400ce002200338043800ce000200338006800ce0fba003381c6800ce07160033823a800ce00160033823c800ce08ee003384c7800ce001e00338335800ce0cd20033833a800ce00ba00338246800ce09e6003384ac800ce0f620033840c800ce0f6a003383dd800ce0f82003383e3800ce0b0600338404800ce0066008980ca8022603360089805d802260fee00898407802260212008980818022610160089836481e32006704f30019c19d40067048d0019c2564006707b10019c2064006707b50019c1eec006707c10019c1f1c006705830019c2024006701870019c185c006707dd0019c032c006705d50019c11bc006700270019c177c0067043f0019c118c0067000f0019c19ac006706690019c199c0067014f0019c10dc006707a10019c2404006700450019c06dc006702430019c1fdc006706af0019c06c4006707470019c059c1021) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc3805c8030e115200c3805f8030e073600c381e78030e0e3a00c383638030e018600dd832e803760ef600dd81af8037611be00dd817b803760de200dd81d980376119600dd823480fea018705e50061c1554018705050061c14640187052b0061c061c018702ab0061c1744018700990061c03540187069f0061c070c01e500bf833e802fe0cee00bf8333802fe0cde00bf8332802fe0a9600bf8314802fe0cba0652805cc00040173078d005cc19fc01730479005cc199c0173066f005cc197c017300a1005cc19940173062b005cc18a411bd00a18226802860ce600a183358028607e200a1816880286079e00a1839380286076a00a183218217a011300010044c11dc011304790044c11ec0113) (ReplayFast.packedGroup 2 0xc380198030e0f1a00c380ab8030e000200c3833f8030e063e00c3822e8030e0cd600c383338030e087e00c382318030e10ce00c3832d8030e08ee00c3823c8030e08f600c380cf8030e001600c382208030e131e00c3821a8030e0ce600c383368030e0ce200c3833a8030e07ca))))
def a7 : List (Nat × Nat) := [(5,0x79830412206101d808003e01d), (6,0xf306803241820a5050024411c084), (8,0x79833c1820bf05c0250122041), (25,0x798304122061027008003e01d), (55,0x10007903b01d00c205e02e0160070020), (60,0x4001e20ee06682b4122070), (67,0xf9079838019e0c104a02440f0041), (68,0x1f00f3070030413809103c017809e04101e00e804001f), (80,0xf3078837019c0cd06082b412204c), (92,0xf3078837019c0c806082e015a091), (95,0xf3066032018a0c105c029009803a), (97,0x3f01f20f307883a41b20c80608264122061020808003e01d)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x149805e8052606fe0149820e805260ef6055680a1c00cc0287019f00a1c030c0287078d00a1c055c0287008900a1c0ac40287046300a1c05b4028701ad00a1c0a3c028701c300a1c00040287047700a1c11e40287010300a1c0414028705d500a1c11ec028705e500a1c002c0287043f00a1c11040287098f00a1c19cc0287066d00a1c19c40287067500a1c11cc028700d900a1c03cc0287013f00a1c198c028700bd00a1c0e340287037f00a1c10940287004100a1c1dec0287055100a1c1bbc0287068100a1c1c6c0287009700a1c08b40287050500a1c14ac0287053b00a1c1b1c028703230379404fe033e013f80ab804fe08c6013f80b6804fe035a013f813c804fe04a2013f8237804fe08da013f809f8050e09de014382448050e0aaa0143830b8050e030e014383968050e10f20143812a8050e04ae014381158050e04520858809fc11cc027f019f009fc055c027f0463009fc05b4027f01ad009fc09e4027f0251009fc0a3c027f01b9009fc11bc027f043f009fc1104027f046d009fc1974027f077b009fc0d6c027f0359009fc0454027f0617009fc061c027f0883009fc1cb4027f0879009fc14a4027f04ed009fc121c027f0255009fc08a4027f001304884030e011200c381588030e0baa00c383358030e088200c383348030e08c600c380008030e08ee00c3823c8030e006600c3823d8030e10c200c382f28030e033e00c380058030e087e00c383398030e0d9200c384b68030e10ba00c38061804fe0cba013f83bd804fe06b6013f81ac804fe06be013f822a804fe06f2013f81bf804fe06fa013f805e804fe0f4a013f809f8050e0a5a0143829e8050e0ac6014380098050e040e014383c08050e01e60143804b8050e011e014380498050e0aba0143828d8050e0a0e0143815f81a9a027f02b1009fc067c027f0185009fc0554027f06d3009fc06dc027f028f009fc09e4027f013f00a1c04540b01013f80c2804fe1046013f83d4804fe0f56013f8158804fe0baa013f82f2804fe0cfa013f833b804fe0c2e013f840b804fe04c6013f83a5804fe0f5e013f809f8050e026e014384158050e0df20143835b8050e105a014382dd8050e086e014384178050e1062014383d68050e1066014381ce8050e0586014381e88050e05f204ae808ac14dc022b0547008ac081c022b022d013e4030e000200c383648030e011200c381588030e0baa00c382f28030e006600c380cf8030e001600c3821f8030e08c600c3823c8030e08ee00c3833a8030e09de00c382448030e0a9600c384ac8030e030a00c380858030e021200c383698030e0f6200c380dc8030e103200c383da8030e0f7600c384108030e0f9200c383e68030e0186011582a8804560282011582ab80456022a014382aa8050e084a00bc808ac25c4022b0279008ac0944022b046f008ac003c022b0673008ac19ac022b0669008ac19c4022b0667008ac19bc022b0617008ac1cb4022b0255008ac095c022b07e5008ac1fdc022b0801008ac2044022b0229008ac04540287016300a1c1d1c107901418277805060cea014182448050612b2014183d8805061032014183da805060f7601418410805060f92014183e6805060882014180078050608e601418444805060842014183948050608aa014181b2805060a560141829d805060026014184b2800ea018700010061c1b240187000b0061c152c018701850061c0224018702b10061c00cc018706d30061c070c018705d50061c17940187019f0061c1104018704630061c030c0283014100a1c11540287087100a1c10740287055500a1c185c0e95014180008050608f20141823b8050607320141823180506131e0141821a805060cda0141833a8050601e60141838d80506012e0141804e805060a0a01418295805060a320141832b80506057e014181b4805060d8e014183238050610e20141819880506071a014181cf825aa018700010061c1b240187000b0061c152c018701850061c0224018702b10061c00cc018706d30061c0a3c018701c30061c1754018705e50061c155c018700d90061c03cc018706810061c1c6c018700970061c02740187022d0061c14140187052b0061c14640187053b0061c195c018702bf0061c191c0ea1008982f2802260066008980cf8022600160089821f802260882008982318022600020089823c8022608ee00898007802260ce600898335802260ce200898337802260cea008980448030e01860141823a8050608460141820f80506084e014181bf80506070a014183bd8050609de01418244805060aa2014182aa805060aae014184ac8050602b6014180c38050601b2014180fa805060f62014180d780506103201418147805060f6a014183408050604fe014183dd8050604aa0141812b805061042014183f2805060fee014183e4805060f9a014184b8805060202014183c6805060d92014182a580506021601418383805060c0e08008080c25c4020304790080c11dc020306690080c19c4020306670080c19bc020301050080c040c020308010080c08cc102100c382318030e087e00c380058030e006600c380cf8030e0bca00c380448030e0cb600c380008030e08ee00c3823c8030e08f600c382208030e131e00c3833c8030e0cee00c383368030e0cea00c3805e8030e0d7200c382068030e081e00c380418030e0f1a00c3822e8030e08ca00c3818f8030e0cfe00c380ab8030e0186010184c4804060576010183b380406020201418327805060cba0141805f805060aa2014182aa8050607360141815980506030e0141836380506036201418113805060e8a052a8080c0c7c020304630080c263c0203066d0080c19d4020303950080c229c020306c70080c03dc020303650080c0d64020305570080c1544020305550080c14ac020302990080c1d840203022703a2403de057600f78334803de0cda00f7806e803de0ca200f78344803de087200f7831980bca01bb0449006ec19c401bb0675006ec0cd401bb08c9006ec111c0651) (ReplayFast.packedGroup 3 0x35f005cc115401730539005cc1524017304b5005cc004c017305cd005cc168401730017005cc00e401730043005cc008c01730171005cc15fc0173065b005cc01f400690089801980226033e0089800580226087e008982208022608c6008980008022608f20089823b802260cd600898333802260bca0089823d80226011200b982ea802e6056200b98061802e60f1a00b980b6802e6020600b980ab802e6035a00b980e1802e6037200b98128802e6028600b980a4802e610ce00b980a0802e60cba00b983bd802e606b600b981af802e608aa00b981bc802e60a7200b98079802e6012e00b98047802e60af600b9805c8149a0283046f00a0c15540283055700a0c21d40283014102a8405260cc6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x25100a0c09e40283075d00a0c1b840283002300a0c08ec0283026300a0c099c0283001500a0c181c0283060100a0c184c10ad00c382a98030e0cb600c3820f800d201730001005cc11e40173043f005cc0224017307df005cc0174017308af005cc00cc0173019f005cc002c01730441005cc118c0173065d005cc1dec0173035b005cc0d640173) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5a100a0c1224028304ef00a0c067c0283043f00a0c11dc0283046d00a0c15540283018700a0c17b40283061700a0c0a8c0283006f00a0c04ec028301b700a0c06d40283) (ReplayFast.packedGroup 0 0x28304a700a0c176c0283017100a0c11bc0283))))))
def a8 : List (Nat × Nat) := [(68,0x798304122061020808003e01d), (92,0xf306082ec12207e030808003e01d), (97,0x7f83cc1c00c105d02600f003a), (110,0xf305c02d81600ae054829011e088), (123,0x3cc1700b605802b81520a004f026412208f), (128,0x3971b68d5e1c507981fc0ee049), (138,0x17e07f03f01e60b605702000fe07c03c817809e03e), (159,0x1f80f306082000fe07903201840a804f02480f807803a01c008003e01d), (160,0xe283f01e60ba04c01e40c204f01d008003e01d), (164,0xfd079838018209e04e01f808203a)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc3822a8030e097e00c382608030e09a200c380d08030e0186011583c6804560d9201158262804560216011580848045600460115808a8045e017a011782678045e03060117808b80476052e011d801280476051e06d2808bc0004022f06c9008bc0074022f065d008bc11e4022f098f008bc1f74022f04c7008bc0df401c501158000804560d920115800e804560cba0115823c80456131e011581bf8045606f60115807181f7a0187065d0061c0074018704410061c1dec0187035f0061c1344018703590061c13040187035b0061c12fc018704550061c11fc018709590061c02d4018707b70061c1ef4018707c30061c1f24018707cd0061c25c4018704b90061c118c018704790061c11dc0187067f0061c0414018701030061c13140187087f0061c161c018700230061c02e4018704cf0061c22f4018700bd0061c22e4018707e10061c11d40187037f0061c132c0187022d0061c05b40187077503ee402e6034200b98231802e6001e00b98335802e60cd200b98236802e60cce00b9814b802e6004a00b98147802e6011200b980bc802e60fee00b98408802e6046e00b980b0802e6003600b9841d802e6022e01ac8044c118c011301af0044c047403610025813e8009604fe0025811b80096046a0025812a8009604ae08588011c19cc004706710011c19bc004702030011c07f4004707e504004002e0882000b82318002e0002000b823c8002e131e000b833e8002e0cee000b83368002e0cea000b821f8002e0016002380198008e0112002383ef8008e00ba002384578008e017200238011800960cba002583bd8009606b6002581ac8009608aa002580128030e008a00c3805e8030e027e00c381ba8030e0ca600c383158030e12de00c384618030e022a00c383c68030e0186013b82e7804ee0bb604a4808ac11e4022b062b008ac0a6c022b043f008ac1104022b077b008ac1154022b019f008ac10d4022b066d008ac19d4022b06c9008ac050c022b02ef008ac0afc022b02b9008ac22a4022b0687008ac1134022b033b008ac0d14022b0467008ac045402770187009dc17b402770617009dc04ec029f027901314045605360115823980456033e011582b080456022a014f80c28053e051e06d280a1c19f40287067b00a1c10c40287014100a1c1e1c028702d300a1c0cfc06a90141833e805060cf60141831d805060c720354809fc118c027f043f009fc0004027f0089009fc1f7c027f0479009fc0174027f08af009fc008c027f065d009fc002c027f0441009fc1dec027f0045009fc02f4027f0025009fc1154027f0359009fc0d6c027f00b9009fc00cc027f098f009fc0e3c027f0451009fc030c027f078d009fc1b2401c703c50071c10d401c7067d0071c19ec01c7066d0071c19d401c707830071c10c401c706270071c230c01c7096b0071c0b4c01c7063b0071c18e406a900c3814d8030e08e600c380cf8030e08c600c3823c8030e08ee00c380b68030e020a00c380818030e10d600c3809f8030e051e00c382f680452008b00010022c11e4008b098f0022c10d4008b067d0022c19dc008b066d0022c199c008b066f0022c19d4008b03770022c0dec008b06530022c0104008b096f0022c230c008b07830022c0034008b06650022c1b04008b02d104544009600460025832e8009600160025821f800960882002583bd8009608aa002581ac8009606b600258000800960112002583ef8009600ba0025801980096033e002582318009608f2002584c780096086a00258336800960cea0025802280096017a002582118009606f600258258800960a6a002582a2800960082002582d0800960026002582e680096002e002584b78009611860025801c8009605d60025802180096085a00248022c008c008b065d0022c002c008b043f0022c1104008b077b0022c1154008b03590022c0d6c008b00b90022c0004008b00890022c1f7c008b005d0022c00cc008b019f0022c118c008b00450061c020c018704b10061c14d4018705450061c15f4018705a10061c004c018705cd0061c005c018701870061c0a5c018700390061c010c018701b90061c1e4c018706d30061c1e34018706c902af4011600460045832e8011600160045821f801160882004583bd8011608aa004581ac8011606b60045805c8011608e6004580008011608f200458044801160fbe0045802e80116115e0045801980116033e0045823180116131e0045821a8011608ea0045803e801160856004581bd8011609620045829a801160a8a004582be801160792004582d08011600260045800b801160bda004583c18011600720045821880116008a06bc8011c02e4004704730011c0004004704790011c10fc004700890011c1f7c0047005d0011c22bc004700330011c067c0047000b0011c1104004704630011c11dc0047000f0011c19ac004706690011c199c004706750011c13bc004704890011c129c004709590011c1684004707b10011c2064004707b50011c1eec004708210011c1f24004707cd0011c030c004705530011c196c004700350011c11d4004704230011c109c0047007d0011c1554004705510011c227c004701870011c056c004701f50011c14ec004701af0011c1734004700e30011c005c004701b50011c0a3c0047027f0011c008c028306eb00a0c095c0283016900a0c1fdc102100c380008030e011200c383ef8030e00ba00c380058030e094e00c382d08030e017200c3823c8030e087e00c384578030e006600c382208030e08c600c384c78030e086a00c3833e8030e0cee00c383368030e0cea00c380b88030e0bb600c380a08030e053600c383318030e017a00c382128030e0aa200c383b08030e036a00c380118030e004200c3800b8030e085a00c3829d8030e0caa00c384468030e0ca600c381bd8030e0c5600c384b78030e118602ea805cc000401730089005cc1f7c0173005d005cc00cc0173000b005cc10fc01730463005cc02e4018705570061c030c0287014100a1c10740179) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x67b0016c19dc005b06730016c19b4005b066f0016c19d4005b04cf0016c02f4005b04110016c0dfc005b04250016c0dec005b04670016c1f7c005b03f50016c25bc005b08c304b54006608aa0019825c8006608fe001982208006608da001981b28006606d20019826080066097e001980098006600720019801d8006600360019800c800b6005a011780178214a022b0673008ac19c4022b066f008ac24b4022b01fb008ac0804022b07e504004030e001600c3823f8030e12b200c3805a8030e0f6e00c383de8030e0f8600c383e48030e0f9a00c384b88030e097200c382208030e08c600c380008030e08f200c3823b8030e08da00c3832e8030e003a00c383bd8030e06b600c381ac8030e06be) (ReplayFast.packedGroup 2 0x45e03060117823f8045e12b20117805a8045e0f6e011783de8045e0f86011783e48045e0f9a0117805d8045e12e2011783698045e0372011781478045e00320117808a81342005b00010016c1b24005b096d0016c11e4005b04770016c0e64005b098f0016c10d4005b))))
def a9 : List (Nat × Nat) := [(5,0x3cc182091030808003e01d), (12,0x23c0ff079830417e09c02f015009e03b010007c038004), (17,0xe060f303f81bc0c802f), (18,0x2fc0fe04001fc0fa07203701900bc05401f00dc044012), (22,0x1e60e0064830417e0bc04e02440f801c), (34,0x8083cc19e0c105f82f0128091), (68,0xb002000c205e02e012408a020), (92,0x6af07f03cc0fe07d03701900c2054024811407c037011008003e012), (97,0x79830417609c048818404001f), (113,0x79833c1980c906282f01760b0050027012203a), (138,0x1c0c2fc0f304001fc0fa06402f013c07601f), (139,0x79830417e09c04001f40c806102a013c09a03b010007c038004), (160,0x1e60bc05d823411603a), (161,0x1e60cc05e02ec14a09e04e023410803a)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19821a800660cf60019833b800660cd600198333800660cde0019839d800660cca001981ee800660616001982088006610b60019831e81a3a0027000b0009c1104002704630009c0004002704790009c11dc0027047f0009c2564002700b50009c1edc002707bd0009c1f0c002707c90009c1f34002709710009c030c002704c30009c00b40027078d0009c0414002701030009c21fc002700bb0009c161c00270013000cc133c003300bd000cc11d400330423000cc10940033041d000cc25e4003304cb000cc13440033016d000cc0574003301d1000cc1a74003300e1000cc045c00330251000cc1f74003304c7000cc04740033090d000cc0e2c003305d5000cc01740033022d000cc22341169001380058004e08fe001384ac8004e016a001383db8004e0f7a001383e18004e0f92001383e68004e12e2001380008004e08ee0013823c8004e005a001383c68004e020a0013843f8004e0b0e001380818004e0176001380838004e0186001382618004e08c600138009800660fba001983ef8006602ae0019802e800660932001980b780066005e00198268800660032010980d980426031e06f6800cc1104003301b9000cc0944003300190084c21f4021308890084c1f84021309090265400be052e002e8009c002c0027047f0009c2564002700b50009c1edc002707bd0009c1f0c002707c90009c1f34002709710009c0004002704770009c11e40027002d0009c1e34002701050009c21fc002705870009c040c002700bb0009c041c002700c30009c130c002704630009c003c0027066b0009c19a4002706670009c04bc002701090009c0174002704c70009c004c029f011500a7c0a3c029f008900a7c21ac029f017900a7c0584029f07f704084004e098e001380ab8004e0cd6001382208004e0cd2001382318004e10c2001380978004e08fe001384ac8004e016a001383db8004e0f7a001383e18004e0f92001383e68004e01760013833d8004e0cf2001382688004e029e001381bf8004e06d20013800c8004e08360013825f8004e02a2001380dc8004e08d2001380098057e035a015f808c8052a029f012f00a7c118c029f087d00a7c2224029f07e100a7c132c029f016d00a7c185c029f05d500a7c07440d050109800580426025e0109823f8042612b20109805a804260f6e010983de804260f86010983e4804260f9a010984b88042600020109823b8042608f201098016804260f1a010980828042610fe010982c38042602060109805d804260cfe0109826280426020e01098061804260986010982208042608c601098457804260932010982e9804260212014f82688053e029e015f837b8057e0372015f81288057e0032015f843e8057e1112015f83f08057e11d604ca80a7c1344029f000100a7c11dc029f047900a7c0e6c029f098f00a7c10d4029f066d00a7c19d4029f04c700a7c0474029f03c300a7c230c029f074100a7c0e34029f071100a7c1e0c029f06c100a7c0b441151010980058042609320109809780426018601098261804260196010980008042608ee0109823c80426005a010983c6804260cfe010982628042607360109823f8042612b20109805a804260f6e010983de804260f86010983e4804260f9a01098081804260176010980828042612e20109825c8042608820109823180426131e01098336804260cea010982398042611760109801780426098e0109808e804261186010980848053e0172014f82608053e0caa088c8084c131c021303c30084c11fc021309590084c02d4021307b70084c1ef4021307c30084c1f24021307cd0084c25c4021304350084c19a4021306710084c11a4021300230084c0f04021303bf0084c12fc021303a70084c1c4c021306f30084c18c405dd002f8231800be0dee002f814780452005b000b0016c030c005b04c30016c11fc005b09590016c02d4005b07b70016c1ef4005b07c30016c1f24005b07cd0016c1104005b04630016c0004005b04790016c11dc005b066d0016c19d4005b06c90016c0e64005b04c50016c25b4005b010b0016c0424005b00bb0016c00b4005f002f00a7c1f74029f04c700a7c1774029f005d00a7c25bc029f08c300a7c22bc029f049900a7c04bc029f013b00a7c02f4029f087100a7c133c029f04d100a7c060c029f025900a7c04fc029f00870266404fe08c6013f80b8804fe0e5a013f813c806c202770001009dc11e402770477009dc0e640277038d009dc00340e21012f8231804be08ea012f8155804be017a04ce8017c11fc005f09590017c02d4005f07b70017c1ef4005f07c30017c1f24005f07cd0017c02ec005f04410017c118c005f002f0097c04bc02770475009dc0a5c027708630268404be0306012f82f0804be08e2012f823f804be12b2012f805a804be0f6e012f83de804be0f86012f83e4804be0f9a012f84b8804be10fe012f82c3804be0882012f8231804be0da6012f8147804be022a012f8268804be10fa012f8444804be0fc2012f8265804be0c2e074a8017c0554005f047f0017c2564005f00b50017c1edc005f07bd0017c1f0c005f07c90017c1f34005f09710017c21fc005f05870017c02ec005f04630017c003c005f067b0017c19ac005f06690017c199c005f04cf0017c1b7c005f00bd0017c1f84005f04750017c1094005f041d0017c132c005f04d10017c07d4005f00e10017c045c005f01630017c2044005f07f70017c00bc025f01770097c0984025f012f009dc210404fd011780fa8045e08c6011783398045e0ce2011783378045e035a011783ba8045e051e011781148045e04fe011784008045e04be07e48016c0004005b04790016c11dc005b000b0016c1b24005b04c50016c0434005b01090016c042c005b00c30016c130c005b04630016c0474005b01170016c133c005b066300164045e0cf20117833b8045e022e013b823a804ee0546013b8266804ee0cb606b8808ec0004023b0479008ec1f74023b04c7008ec0de4023b0011008ec0174115d) (ReplayFast.packedGroup 4 0x97c263c025f00010097c11e4025f031d0097c11dc025f03990097c0384025f04f30097c19d4025f048d0097c2564025f07b10097c2064025f07b50097c1eec025f07c10097c1f1c025f05830097c2024025f09710097c1b24025f05590097c042c025f056b0097c1f74025f04350097c19b4025f04310097c0b34025f02c50097c1474025f06870097c178c025f02b90097c0bac025f04330097c1b1c025f052f0097c008c025f008f0097c045c025f011d0097c1534025f006b0097c2474025f00850097c16f4025f00ff0079404760cc2011d833e804760cf6011d800e804760212011d818280d52022f0673008bc19d4022f044b019e404260cf60109833b804260ce6010983378042608220109838b8042608ce03f48070c10d401c3066d0070c19d401c3096f0070c230c01c307830070c0bac01c302c50070c0ae40d0d00c3818e8030e0cc200c380008030e08f200c3823b8030e131e00c3821a8030e08ae00c380178030e005a00c382b58030e078607888016c1d64005b002d000c400be0002002f823c800be08ae002f83ac800be0cfe002f818e800be131e002f821a800be0cce002f8337800be0ab2002f8332800be0f12002f8312800be05ca02f08016c10d4005b067b0016c19dc005b066d0016c19d4005b03dd0016c0e6c005b030b0016c1044005b03030016c1a3c005b03ab0016c1a1c005b062d0378400660eb2))
def a10 : List (Nat × Nat) := [(9,0x3cc18209c048818404001f), (12,0xfd079832018a0bc05d02c014009e04e82440f801c), (22,0x1fa0f3066832018a0bc058028013c09d04881f008a01c), (23,0x3cc1980c104e824409c049), (97,0xf3060827813a09103e013809201c), (112,0xf3067832418a0b00500274122084), (132,0x7e83cc1b80cc05e02ec15807c), (139,0xf305702b015608a), (142,0x7141fa0f306603041760ac055027411a07c), (151,0xf3068032418209d048823410007f03e013807c020), (157,0x10107983401920c104a024411c041), (159,0x2000fe07d03d01e40c205e02e00f0040019)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13300ba401b60002006d8009801b6025e006d8166801b6059e006d84c7801b608f2006d818e801b60eb2006d8165801b601c2006d8336801b60cea006d8162801b60d0e006d815c801b6086a006d80d0801b60fbe006d806c801b602c6006d8175801b60866006d8363801b6022e006d809e801b608e6006d8339801b60ce2006d81fd801b600da0169808e805a6026601698292805a60a2a01698212805a6012601698203805a607ce04fe8099c023c026700990099c14dc026705010099c1094026703e70203404760a66011d80478148200db098f0036c000400db04790036c004c00db031d0036c1d6400db02cb0036c038400db066d0036c19d400db02c50036c1a1c00db02b90036c10d400db01a10036c04bc00db07df0036c036400db01630036c0bac00db06c70036c11cc00db06730036c19c400db03fb0036c0b3400db02cf0036c10cc00db01170036c04f400db029f0036c198400db01690036c01b4023b014f008ec15e4023b0533008ec1484023b0755008ec0474026709850099c117c026700850099c06fc0da5006d8009801b60002006d84c7801b608f2006d818e801b60eb2006d8165801b601c2006d83ef801b601b2006d80d0801b6025e006d80b1801b6059a006d8167801b60cda006d833a801b6058a006d8343801b60572006d821a801b605d6006d8219801b60d8e006d808b801b6027a006d8239801b60ce6006d8338801b607f6006d80b4801b6053e006d8036804ce0a4a0133808e804ce02ea013382ee8146200db012f0036c004c00db00010036c263c00db04790036c0c7400db07590036c0b2c00db00e10036c1f7c00db00d90036c068400db01630036c0b3400db02cf0036c19b400db06750036c0b1400db06870036c0ae400db04350036c0bac00db04330036c1b1c00db01170036c04f400db04730036c19cc00db06710036c0fec00db01690036c055400db04770036c043400db010b0036c0a7c00db05e30036c05d400db07d10036c13ec00db04950036c161c00db087f0036c25c400db07cd0036c1f2400db07c30036c1ef400db07b70036c206c00db07b30036c1fb400db07e30036c04cc00db014d0036c054c00db05370036c01b4010901758000805d6131e0175823c805d600260175818e805d60eb201758165805d601c2017583ef805d6059a01758330805d60cf60175833b805d6084a01758209805d6080e0175822f805d6060e017581f3805d60da601758454805d603860175846f805d608a200f280b4c0b3402d302c500b4c19b402d302cb00b4c19d402d3000100b4c11e402d3075900b4c1a1c02d302b900b4c0c7402d3098f00b4c10d402d302eb00b4c1b1c02d3011700b4c10cc02d300e100b4c1f7c02d302cf00b4c10c402d3056100b4c146c02d3055d00b4c14b402d3011d00b4c178c02d3042500b4c152c02d3040700b4c247402d303e700b4c16cc0a0d013d83ef804f6053e013d806c804f60862013d80d0804f60cc2013d823c804f608ee013d833e804f60cee013d8235804f603ea013d80a7804f602d6013d809b804f60ac2013d828d804f60a5a013d84c6804f60eaa013d808e804f60bc6013d81c5804f6060e013d82a5804f60ca6013d822282472026f015b009bc05a4026f0695009bc04f4026f013700bac1aac02eb01c700a6405ae013a016b804b8145202d3022500b4c089c02d3014d00b4c04d40da5016380008058e131e0163823c8058e063a016383ac8058e0596016380708058e0fbe0163814f8058e059e016381668058e08620163822d8058e07a2016380b1805a60ac201698292805a60af2016982f1805a603ea0169804e805a603d201698108805a604420169810e805a601e6016982de801c202cf044100b3c233c02cf07e300b3c053402cf0597001d4058e059a016381678058e00020163823c8058e0eb2016381e88058e029e016381ce8058e073e0163822d8058e131e0163818e8058e0596016380708058e0fbe0163814f8058e0cda0163833a8058e058a016383438058e0572016382398058e0cc20163833e8058e0cee016384c68058e0eaa016382118058e07160163822f8058e060e016383558058e0ca6016380e18058e051e016384548058e0892016384a28058e06660163843b8058e064a016381938058e02be016382918058e0a2e016382908058e045a068080afc178c02bf00f300afc027402bf008f02994053e0ce6014f83378053e08ce03f48097c0684025f00130097c0c74025f06610097c002c025f04410097c0004025f04790097c11dc025f098f0097c10d4025f06730097c19bc025f06750097c1f74025f00d90097c0a7c025f00c30097c1e34025f06c90097c0e64025f00e10097c1234025f04f30097c15ac025f05590097c2564025f010b0097c1ec4025f08190097c1ed4025f07bb0097c1f04025f07c70097c160c025f08090097c25c4025f087f0097c161c025f012f00a7c116c029f02c300a7c0f44029f056700a7c053c02bf02f100afc0b3402bf051d00afc263402bf05e300afc027402bf01e900afc25e402bf03f500afc175402bf075500afc03cc02bf045f00afc070c0d55014f82b38053e09e6014f833a8053e091a014f84ac8053e0f62014f840c8053e0f6a014f83dd8053e0f82014f83e38053e0b06014f84048053e12e2014f83398053e0cda014f83388053e0cde014f82198053e0d8e014f82978053e0046014f804b8053e1256014f84008053e0fca014f80ed8053e121e014f81088053e043e00848097c263c025f00010097c11e4025f00130097c0c74025f04410097c002c025f00c30097c1e34025f04770097c0e64025f00e10097c1f74025f029f0097c0364025f01a10097c1984025f04630097c10d4025f066d0097c19d4025f012f00a7c1bc4029f02ed00a7c10b4029f02bd00a7c18b4029f03a300a7c0e94029f04ab00a7c1a1c029f05d300a7c18f4029f030b00a7c0c34029f045f00a7c1934029f043700a7c1df4029f056900a7c05c4029f01b100a7c06d40041) (ReplayFast.packedGroup 3 0x435009ec19b4027b0675009ec0e64027b03d1009ec1b1c05d90133823c804ce08ee01338338804ce0cde0133833a804ce0a6e01338275804ce090a01338212804ce12b2013384b1804ce0f62013381f6804ce103201338296804ce0f6a01338085804ce104e01338400804ce0f86013384b8804ce0f9a07c88036c04bc00db01a10036c004c00db031d0036c000400db04790036c263c00db04350036c19b400db06750036c0b2c00db02cd0036c0b1400db02cf0036c1d6400db00e10036c1a1c00db07df0036c0ae400db00d90036c0a7c00db01630036c0bac00db04330036c1b1c00db01170036c04f400db006d0099c11a4026702070099c14dc0267052d0099c1454026705330099c178c0267))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x67f00bac055c02eb016900bac0f2402eb03cf00bac1f7c02eb066500bac036402eb029f00bac1cfc02eb062500bac18ac02eb073900bac007402eb02f100bac02fc02eb043d00bac10cc02eb065b00bac196402eb07990381405a6063a01698000805a608f2016984c7805a6086a01698333805a60cde0169838c805a60de20169831281992027b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1a10099c004c0267031d0099c19840267000b0099c1104026700010099c11e4026704770099c263c026704350099c199c0267066f0099c04cc02eb013d00bac1e3402eb) (ReplayFast.packedGroup 0 0x99c19cc0267012f0099c07ec026707e50099c0804026702070099c01b40267))))))
def a11 : List (Nat × Nat) := [(54,0xf3060824411a07f03e018404001f), (142,0x3cc1e00ae05601c0082031), (151,0xf306082440fe07c030813804001f), (153,0x1e60f106082440fe07c037818404001f), (155,0xce04001c40dc06102f013c09a045018008003e00e), (158,0x1e60f106483141600af0500244118045), (167,0xf307803b41980ac), (175,0x2800f307802b810004101f00e005a020), (177,0xf3068830413a09104681fc0f806102f013c07c020), (179,0xaa814e08f033811408403701780a004f01f008003e004), (180,0x7983401900c1057827412208c), (181,0x1e60ae05601c4082031)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47b0086c04dc021b015b0086c11ac021b006d0086c004c021b031d0086c1984021b000b0086c263c021b017f0086c0844021b06ad0086c119c021b010d0097c047c025f096302b040436033e010d82208043608f2010d823b804360d92010d8016804360f1a010d8099804360242010d821e81c0a01b3067b006cc19e401b30563006cc047c0835006d8009801b6063a006d8330801b60016006d8000801b608f2006d823b801b6131e006d821a801b60cda006d833a801b60342006d8097801b600da00d9808680366053a00d980ad8036603ea00d9809a803660d9200d981cc8036601c200d983ef8036601b20151809e805460de201518176805460c5a0151815f805460746015181d280546086601518363805460d0e015183c88054602fe0151831e80546026e0151835680546061a01518283805460c9a015180e9805460efa055e809ec0004027b098f009ec11e4027b0013009ec0c74027b0477009ec0e64027b00e1009ec1f7c027b00d9009ec1b24027b01f5009ec056c027b029d009ec11ac027b01a1009ec1984027b000b009ec10d4027b066d009ec19d4027b039f009ec0b0c027b02f1009ec10cc027b06c7009ec05f4027b0137009ec13c4027b052d009ec05fc027b048b009ec0844027b0959009ec1814027b07b1009ec0544027b0819009ec25c4027b013d03da405fe0882017f8231805fe0432017f8113805fe0076017f80d7805fe087a017f822f80c2a02fb009f00bec1e4402fb016b00bec195c02fb064701984054601b2015180fa8054602b60151814e805460342015182208054608c601518339805460ce20151833780546012e01518495805461002015183f280546121e0151847480546010a0151821e80546037e015181858054608be01ae809ec1eec027b07c1009ec1f1c027b07cd009ec1fbc027b07c9009ec04dc027b07c3009ec025c104d01358097804d6021a013580ad804d608d601358036804d600260135818e804d608c601358000804d608f20135823b804d6131e0135821a804d6026a013d8312804f60736013d8378804f605e2013d817280f52026b0001009ac11e4026b0477009ac1e34026b0107009ac0414026b012f009ac0434026b01f5009ac056c026b029d009ac01b4026b0013009ac0c74026b0661009ac002c026b0441009ac263c026b0435009ac19b4026b0667009ac19bc026b0675009ac1994026b002d009ac1f44026b04fb009ac1254026b0587009ac21fc026b0971009ac1f34026b07c9009ac1f0c026b07bd009ac1edc026b081b009ac1ecc026b07ed009ac233c026b0135009ec0f0c0f11013580d0804d608820135823c804d608ee013583ef804d601b201358099804d6087a0135801d804d60e06013580a8804d60232014a8099c118c0267075f0099c1e2c0267030b0099c10dc026704b30099c0ea4026705d30099c05bc026706f70099c1bc4026701b50099c10b40041010d803680436025e010d80d08043608e6010d800980436063a010d8330804360016010d82208043608c6010d80008043608f2010d823b80436131e010d821a804360cda010d8333804360cde010d833a804360266010d8086804d60262013583c6804d6026a013d8332804f6005a013d81e7804f60f12013d8378804f605da013d83ef804f6085a013d8316804f6053e013d8343804f60c7a013d83af804f60f16013d821b804f60966013d82e9804f602de013d837b804f6036a0020809ac04bc026b0463009ac002c026b0013009ac11cc026b006d009ac04cc026b098f009ac0004026b0661009ac0c74026b010d009ac04c4026b078d009ac055c026b067f009ac0684026b0441009ac11e4026b0477009ac10d4026b0677009ac1894026b073b009ac18ac026b0629009ac0e6c026b0739009ac1bc4026b02f1009ac0074026b00bf009ac1b14026b043d009ac0f24026b0433009ac196c026b0659009ac228c026b07df009ac1e64026b00d1009ac0a7c0e050131818e804c60cc201318000804c608f20131823b804c6131e0131821a804c60ce601318335804c60cda01318338804c60cce0131833a804c60d92013181cc804c607a20131809e804c601c201318378804c605da013181fd804c60c5a013181d2804c60d0e01318203804c60c7a01318212804c606160131822f80f7a021b01a10086c1104021b04790086c11dc021b06730086c19b4021b066f0086c19d4021b04910086c13dc021b01750086c1b24021b03990086c04c4021b055d0086c0384021b05fb0086c17fc021b010d009ac0554026b07df009ac1fac026b00d9009ac0a7c026b07fb009ac25c4026b07cd009ac1f24026b07c3009ac1ef4026b07b7009ac206c026b07b3009ac1fb4026b08cf009ac05dc026b06d3009ac117c026b013500bec0c2c02fb014d00bec10f402fb0151001d405de08e601778147805de038e0177813e805de0c1a014a80bac15e402eb047900bac11dc02eb078d00bac00b402eb067f02ae404c60cce01318335804c60cd20131827b804c60cea01318248804c612b2013183d8804c61032013183da804c60f76013183e0804c60f8e013182c1804c6129e013183f4804c6034201318220804c608f20131823b804c60ce601318336804c60ce201318337804c60d92013181cc804c60aba01318070804c6021601318086804c602aa013183ef804c61002013183fc804c601b20131814f804c612e2013183fe804c60f9a013183f5804c60f9201318098805d60f86017583de805d60f6e0175840d805d60f66017583f6805d6119e017580a6805d602a2017580e3805d6007601758369805d6087a0175822f80c2a0267012f0099c0004026704790099c11dc026706730099c19ac026706690099c19c4026706670099c19bc026706750099c07ec026702010099c04cc02eb049100bac13dc02eb07eb00bac256402eb07fd00bac1ec402eb081900bac1ed402eb07bb00bac1f0402eb07c700bac160c02eb094f00bac1fe402eb010b00bac041402eb055d00bac1b240f19) (ReplayFast.packedGroup 3 0x53700a8c107408350135823c804d608ee01358336804d60cea01358364804d6073601358016804d60d8e05368097c0364025f012f009ac0d240a59010d8335804360882010d83348043608c6010d80008043608ee010d823c8043608f6010d84308043608d6010d80cf804360866010d8036804360026010d8005804360ce6010d8336804360ce2010d833a80436026e010d809a80436021a0151816580546059e015183638054607fa00d8809ac0c74026b0661009ac1104026b0001009ac11e4026b0477009ac263c026b066d009ac19d4026b0455009ac0354026b012f009ac1b24026b039b009ac00b4026b06c7029b404be0ac6012f808f821c2021b00010086c11dc021b019f0086c11e4021b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x46b0086c01b4021b00130086c0c74021b06610086c002c021b04410086c118c021b00010086c11e4021b04770086c263c021b067b0086c19e4021b06730086c19ac021b06690086c19b4021b06710086c19d4021b047b0086c2184021b010d0097c025c025f01350097c04bc02a3067f00a8c1e3402a3039900a8c1b1c02a303fd00a8c14e402a3) (ReplayFast.packedGroup 0 0x21b))))
def a12 : List (Nat × Nat) := [(54,0x79830412207f03e018404001f), (108,0x7983b81bc0cc06081f80f804c), (134,0xf3060824411e08003e01c40dc061027810404001f), (152,0x7f03cc1e20e0064830413a09104601c00dc01c), (153,0x7e03cc19a0c505e02c014009d04d024411808003e01840bc04f024810404001c), (158,0x7983441920c104882300fe071030813c04001f), (186,0x1c507983c01900bc058028013c09d04881f00e001c), (187,0x58419c08003f81b80ce05e028013c07c00e), (190,0xf307403041600ae04401c4082031)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xef823c803be08ee00ef84c7803be086a00ef8339803be0cd600ef8334803be0ce200ef8333803be0cde00ef80778042e0eb2010b81768042e05e2010b83128042e12de010b83328042e10c2010b80168042e079e010b82c08042e0266010b84388042e06d2010b823480ff201df031d0077c198401df00010077c11e401df04770077c263c01df04350077c19cc01df066b0077c19a401df06710077c0e6401df00e10077c218401df00e90077c0b0c01df03d10077c0bc401df02cd0077c263401df05810077c04cc01df04690077c0ff401df03690438403a6086a00e98336803a60cea00e98176803a605d600e98162803a6057206868073c19e401cf06770073c196c0d710019803680066002600198330800660016001982208006600020019823c800660cf20019833b800660cce0019833780066025e001983ef8006602160019823a8006601d2001981598006601ce001980778006605620019809a800660032010d82c0804360af6010d82bf8043612c6010d832d804360d72010d81f6819920033066d000cc19d4003306c7000cc19ac00330441000cc19a400330463000cc04bc00330861000cc0004003307df000cc10cc0033031d000cc198400330479000cc263c00330673000cc19c400330667000cc19bc00330133000cc21c400330469000cc0ff400330379000cc0d7c0033010d000cc067c0033008b000cc1d6400330665000cc0064027303cf009cc15f4027306f1009cc020c0273062d009cc24d40273063d03434022e08ee008b833c8022e0cee008b83358022e0cd2008b83338022e0d92008b835c8022e0afa008b84ae8022e0abe008b82a98022e12c6008b80aa8022e08ce008b81f78022e0a46008b80358022e010a008b8045804e602a6013984a4804e60272014c8086c19e4021b06770086c030c021b05690086c1ae40f19010b83358042e0882010b83348042e08c6010b80098042e025e010b84308042e0002010b83ef8042e00da010b818e8042e0cc2010b80058042e08f2010b823b8042e131e010b83398042e0ce2010b8085804360ad6010d8061804360ada010d820e804360f1a010d80998043610e2010d84b1804360732010d82348043608aa010d81bc8043606ca010d81b48043606be010d8233804360a7e010d82978043607fa010d82a68043602a2010d81e88043607de010d82ee80436058a010d828e804360de2010d80478043600d6010d815f8043612a605088085c19ac021704410085c19a4021704630085c004c0217012f0085c21840217006d0085c0c74021706610085c0004021704790085c11dc0217067b0085c19dc021706730085c19b4021706710085c199c0217066f0085c19d40217010d0085c11a4021701330085c25ec021707d30085c1604021707b50085c161c021707bb0085c1f04021707c70085c160c0217094f0085c056c021709630085c104c021703af0085c03640217067f0085c042c02eb078d00bac1fe402eb039900bac1b1c02eb053900bac07fc02eb020500bac1f9c0ff9015b83368056e0cea015b80208056e084a015b83638056e0af6015b80fc814e20267067b0099c19e40267041b0099c0db40829010d8335804360882010d83348043608c6010d800980436025e010d8430804360002010d83ef8043600da010d8005804360cf6010d833c804360ce6010d8336804360ce2010d833a80436021a0133809a804ce0d8e013380998056e0af6015b82bc8056e07fa015b820e8106a026700010099c004c0267012f0099c1f7c0267010d0099c04cc02b706c900adc19b402b7067500adc110402b7000b00adc01b402b7013500adc1b1c02b7019f00adc198402b7046300adc263c02b7067b00adc19dc02b7067300adc19c402b703d100adc056c02eb058100bac158c02eb053900bac0fec02eb013100bac109402eb096300bac104c02eb015500bac101c02eb043100bac0b3402eb046700bac117c02eb06ab00bac0f9c02eb052700bac06f402eb051300bac023c02eb096900bac16cc00e1015b80008056e0026015b80978056e0fbe015b80868056e0266015b81e88056e0d92015b83368056e0cea015b82208056e0016015b80368056e026a015b83638056e0cd6015b83348056e08c6015b84308056e0866015b818e8056e0cc2015b823c8056e131e015b833d8056e0cf2015b83338056e1112015b82108056e08aa015b81bc8056e06ca015b81af8056e0836015b80a88056e058a015b831e8056e0de2015b84928056e0616015b815f8056e0746015b81d28056e08be015b83978056e080a015b81ef8056e10ee015b81f78056e02b6017580bf805d602ea01818049806060132051480bac03cc02eb01c300bac05d4030306d30296405fe0bba017f82f18146202eb00ff00bac070c02eb092700bac1b4c0a79015b82808056e0a0a015b827f8056e0a0e015b80478056e00d6015b83698056e037e008480a8c0f4402a3066d00a8c19d402a306c700a8c19f402a3067b00a8c19dc02a3066b00a8c1a1c02a3085b00a8c0ae402a3063500a8c1bc402a3043100a8c0b3402a3015100adc258c02b7041300adc0ffc02b7030700adc194c02b708a900adc112406650151829b805460ebe015182a3805460aaa01518292805460ca2015182e5805460bba01518047805460d2201518464805460b6605108099c11040267000b0099c004c0267006d0099c04d40267019f0099c00040267012f0099c1f7c0267031d0099c1984026704630099c11e4026704770099c263c0267066b0099c199c0267066f0099c1e34026707590099c05d4026706650099c00b40267013300a8c160402a3063d00a8c216c02a3035f0444404d6025e01358219804d6063a01358330804d600020135823c804d608ee013584c7804d60c3e01358310804d60e76013581cc804d6008201358171804d60f1a013580ba804d60cfe0135839482292025f00010097c11e4025f04770097c263c025f04350097c19b4025f06750097c230c025f02e50097c0e640f11) (ReplayFast.packedGroup 3 0x1bd0085c111400e100c381c58030e0cd600c382208030e0cd200c382318030e10c200c380998030e083a00c382348030e0ad600c382bc8030e0afa00c382928030e033e00c380f48030e0dae00c380b88030e0d5204b28016c004c005b031d0016c118c005b04410016c002c005b006d0016c0064005b00ef0016c0104005b04750016c1984005b00010016c11e4005b04770016c263c005b04350016c199c005b066f0016c1e34005b07590016c1994005b00c30016c0bb4005b02f10016c00b4021703c30085c0ea40217019f0085c10b4021705810085c1f7c021709330085c0c240217041f0085c12cc021704370085c1e64021708770085c1bdc021701b50010403be063a00ef8330803be0002))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4750016c0104005b002d0061c1b24018700e10061c03a40187011f0061c1f7c0187045b0061c0e7c0187039d0061c0b0c018703d10061c0e2c0187077d0061c0bc4018704310061c0b340187014f0061c030c0217056d0085c16040217057b0085c149c021707550085c0274021701e90085c25a40217045f0085c0c1c021706d30085c1c440217) (ReplayFast.packedGroup 1 0xcc004c0033031d000cc19840033000b000cc110400330463000cc000400330479000cc263c00330435000cc01b4003300190016c03bc005b))))
def a13 : List (Nat × Nat) := [(12,0x3cc18209103e018404001f), (69,0xe284001e60f106703241780ba05c02b80f807803701840bc04f01f00f006000e), (115,0x2000f90798324182078), (116,0xf306803241600a004e824411c084), (151,0x1e60cf060827412208f), (153,0x1fe0f3077037818207e), (191,0xf305d02b008203d)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf58219803d60c7a00f5831680b8a002b0001000ac11e4002b0463000ac002c002b0013000ac1984002b031d000ac0064002b0471000ac00b4002b0759000ac01b4002b0477000ac1e34002b0107000ac040c002b0105000ac1104002b098f000ac10d4002b03af000ac0ea4002b0789000ac1c64002b02ed000ac1bc4002b07df000ac10cc002b042d000ac18b4002b05e7000ac0aac002b02e3000ac10bc002b063d000ac18fc002b0925000ac0c34002b0651000ac10dc002b0347000ac005401eb052f007ac12ac01eb051d007ac035401eb05d3007ac05bc01eb008f007ac008401eb00f50079400560cd600158220800560cd2001582318005610c2001580cf8005602ae0015804480056036a001580dc80056037e001580e380056002a010b82518042e0ba6010b80b780082002b0441000ac11b4002b00d5000ac00ec002b0039000ac167c002b00fd000ac11a4002b0207000ac07fc002b0205000ac04cc002b04fd000ac12d4002b0015042b403f60b3e00fd80a6803f6029600fd8385803f60bf200fd82c7803f6021e0852807cc055c01f301f9007cc1d1401f3011b00a5401b60cd6006d8333801b60cde006d8332801b60c52006d8184801b608be03de8016c0064005b04710016c004c005b031d0016c1984005b000b0016c118c005b00010016c11e4005b04770016c263c005b066b0016c19b4005b06670016c19d4005b06c90016c0e64005b002d0036c01b401f300f9007ec1bc401fb062d007ec1a1c01fb063d007ec1dc401fb045f01ef403e60cda00f98000803e608f200f9823b803e6073200f9833a803e6005a00f98363803e60d9200f98005803e6002600f98330803e6063a00f9800c803e6131e00f98070803e60fbe00f98036803e601f200fd807e8042e0a5a010b83358042e0882010b83348042e08c6010b84308042e0ce6010b83388042e07a2010b82ae8042e027a010b80fc8042e0ac6010b81fe804ca01fb019f007ec10cc01fb02ab007ec11c401fb0441007ec118c01fb067d007ec19e401fb066b007ec19b401fb0667007ec19d401fb06e5007ec060c01fb01b9007ec0f7c01fb030b007ec0c2401fb043d007ec18f401fb064d007ec00ec01fb003f007ec1a1c01fb0455007ec035401fb00d1007ec10e401fb0635007ec0d4c0a5100f98336803e608f200f9823b803e6073200f9833a803e60d8e00f98070803e60fbe00f98155803e60bce00f98364803e608e200f98231803e60cd600f98333803e60ab200f98297803e6030600f9806a803e607be00f98185803e6126600f98184803e60c7a00f98255803e60ca200f98326803e60d0e00f982e9803e6119200f9815c803e60a1200f98378803e6012600f9822d803e6073e00f981ce803e607a200f98079803e60efa00f982b3803e6130200f98110803e603ca06968036c19b400db00010036c11e400db04770036c0e6400db06750036c00b400db06c70036c10cc00db00190036c263c00db00130036c0c7400db00e10036c1f7c00db02ab0036c179c00db06c90036c002c00db04310036c0b3400db02c50036c0b9c00db06870036c18cc00db06350036c01b401f30559007cc147401f3052f007cc035401f3008f007cc03bc01f300f3007cc114401f305cb007cc030c0a7d00ef80f5803be055600ef82f3803be08e200ef807e803be04ee00ef8038803be0b8e06d08061c19f4018706790061c25840699006d8155801b60bce006d8238801b60cc2006d8220801b608c6006d833e801b60cf2006d80cf801b600da00c38061803be0a5a00ef806a803be011e00ef8077803e601e600f9807c8042e0076010b801c8042e087a010b83af8042e0f16010b83268042e0952010b800b8042e069a053c8077c19f401df06790077c114401df05cb0077c0d340a7900c381558030e0bce00c382388030e0dca00c380c18030e03d600c38061803be037a00ef813c803be04c600ef82e3803be00e200ef808e803be013200ef8047803be0a0200ef832b803be07ce03328036c067c00db02ab0036c11c400db04410036c118c00db067d0036c19e400db051b0036c145400db06e50036c035400db01b90036c00ec00db00390036c10f400db075f0036c1e2c00db064d0036c128400db00170036c0d340a2d002d800c800b60002002d84c7800b608f2002d8009800b6063a002d823b800b60732002d8070800b60fbe002d8155800b60bce002d8364800b608e2002d821a800b601d2002d822d800b6073e002d81ce800b60586002d81e8800b605e2002d8218800b6059a002d8016801b60e5e006d8036803be033e00ef80778042e0a42010b828d8042e0a46010b830b81d2a01df02ab0077c179c01df04710077c03bc021705770085c1574021706170085c1b94021702790368403be033e00ef8155803be0bce00ef8330803be03ce00ef804e803be018600ef82af803be0baa00ef80778042e0d3a010b80b88042e0e0204a88077c070c01df01bd0077c03cc01df09490077c115401df00cb0077c112c01df092902a54030e013a00c380f38030e033e00c381558030e0bce00c382388030e0dca00c383a58030e037a00c382e3801c200db02ab0036c179c00db066b0036c110400db06690036c118c00db08610036c11c400db05670036c15a400db05590036c147400db009d0036c185c00db074b0036c1d3400db01a10036c02bc00db04690099400b60556002d82f3800b60cd6002d8220800b60cd2002d8231800b610c2002d8238800b60716002d83be800b60856002d8239800b60266002d8234800b6005a006d82b3801b60ad2006d82ac801b60a3a006d804e801b60c2e074c8016c0aac005b05e70016c11c4005b019f0016c00b400db05210036c146c00db05230036c185c0e95002d8155800b60bce002d8238800b6005a006d82bb801b60aba006d830b801b60dca006d813c81b42005b02ab0016c179c005b01e70016c0274005b02110016c0874005b02270016c01c4005b06e50016c1114005b05b30016c0cc40a0d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x10d80da8043604a2010d801081e6a021700190085c0004021704790085c11dc021704630085c002c021700130085c19840217031d0085c11c40217002d0085c1d640217006d0085c0e6c021704410085c00540217030b0085c03d40217096f0085c1f7c021702ab0085c0f3c0217045b0085c0c24021704370085c1934021706510085c24cc021707430085c1e340217098f0085c19b4021706750085c18f4021706870085c18cc021706350085c2324021700c30085c1de40217077d0085c1e64021708770085c06ac021701b50085c09440217079b0085c00840217078f0085c00140a0500f58000803d608f200f583ac803d6063a00f584c7803d6086a00f583c4803d60e3200f58176803d60de2) (ReplayFast.packedGroup 2 0x8dc0aac023705e7008dc11c4023704ab008dc12bc023704a1008dc129c0237019f008dc079c0237009d008dc032c02370089008dc070c02370279008dc03cc023705c10131404360556010d8231804360e86010d83c6804360ef2010d83be804360f32010d843b804360356))))
def a14 : List (Nat × Nat) := [(10,0x798374182091030817004001f), (22,0x3cc1920c1048818404001f), (54,0x3f01e60e0066032018a0bc050027411801c), (97,0x7141e60c105c02dc14c096), (119,0x14105601f40c204d02080c005a00c), (122,0xf306803341900c104f0274136091), (124,0x1700a70338100071030817809e049022810405e00e), (126,0x14e09703380e406e02f01500a004f02480f805e01b00b8038014004), (133,0x79830412208f030817004001f), (134,0x1e60f006402e015009803e81840b80500208080028008), (141,0x3cc1e00ce05d02b013007d0308170092045020808003e018)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x675007cc134c01f30481007cc207c01f307b104ac4024e0c4e009383128024e0736009381ea81bc2005b00010016c1f7c005b04570016c002c005b04630016c11e4005b04770016c263c005b01ad0016c06dc005b01c30016c089c005b01bb0016c0714005b01c70016c0944005b002d0049c0c7c01270093007cc03e4021b06270086c1894021b039b0086c0f540de100f9818f803e6000200f983ef803e608ae00f98231803e608ee00f984c7803e60cda00f9833a803e6021a00f983b3803e6086600f98363803e601f20135816b804d605b60686807cc138401f300f9026c40436063e010d8000804360fbe010d823c8043608ee010d808380436020a010d822b8043608c6010d8335804360cd2010d8336804360cea010d821680436056a010d815d804360d0e010d83bc80436085e010d8086804d60efa01358059804d613120135817a804d606fe0135820f804d60e22013581f0804d6088a0135808d804d609c20135826a804d603aa0135804f804d60ba20060808dc0b5c0621010d80868046e0baa010a8086c115c021b046d0086c15dc021b04930086c13e4021b050f0086c22b4021b01d50086c07cc021b01ef0086c0494021b0113042b4042e0c2e010b843a8042e0dfa050c8068c138c01a304e10068c175410e90093818f8024e0bce0093822b8024e0016009382318024e00020093823c8024e131e0093821a8024e0cce009383378024e01a2009380498042e0e1e010b80648042e0cca010b81e78042e0eda010b83788042e09c6010b815d8042e0c2e010b82ea8042e0dfa04d48064c189401930629017c4024e063e009380008024e0cfe0093822b8024e08f2009384c78024e086a0093833c8024e0cee009383338024e0cde009382378024e10d2009382138024e081e009381f28024e02160093826d8024e0cca009382838024e0c4a009383158024e0ba2009381788024e017e0093816e8024e0a5a0093804980326019200f28085c11e4021704770085c10d40217066d0085c19d40217039b0085c0f3c0217076d0085c0bb4021706f10085c1354021706c70085c0bd4021705d10085c1364021700930085c03cc021704550085c21bc021700cf0085c21c40f2d00d1821a803460cda00d18333803460cde00d1833a80346086200d183ac803460c4e00d1833280346079e00d181648034611ee00d183438034605ce00d1816d803460c6600d1825b8034605fe00d1821b81af2005b02510016c06dc005b05e70016c0004005b067f0016c115c005b000b0016c118c005b04790016c11dc005b098f0016c10d4005b066d0016c19d4005b07430016c12a4005b049b0016c0e6c005b031b0016c00b401a304310068c0b3c01a303ad0068c0b2401a304990068c1a1c01a306bd0068c0b6c01a305bf0068c1b0401a3079b0068c21a40029002d8000800b608ee002d823c800b6020a002d833a800b6093a002d823e800b612b2002d8401800b61036002d83db800b60f7a002d83e1800b60f92002d83e6800b612e2002d843f800b60b0e002d818d800b60cfe002d8254800b604a2002d8113800b6131e002d821a800b60eda002d8257800b60026002d801680346116600d183be803460fa600d182328034603ea02148016c21dc005b0875025840056095e0015822b800560ef20015824f800560efa001582e88005610ea04b08009c12bc002706750009c12740027047d0009c2564002708030009c206c002707b70009c1ef4002707c30009c1f24002707cd0009c25c4002706730009c19c40027066f0009c119c002701d90009c079c002707e50009c1284002708010009c1b2c002701f30009c22b4093d000b82318002e0002000b823c8002e08ee000b80078002e0cd6000b83348002e0cda000b83338002e0cea000b82208002e001600138009800560cc20015818e8005600320015823880056005a001583c6800560eb20015808180056020e001580368005607360015800a8034608be00d180c78034602f200d1818580346126600d18184803460fee00d1821e8034601ea00d18326803460fe600d1822d8034612de00d183e7803460fbe00d183e5803460f8a00d183df803460f7200d1808580346095600d1823e80346093a00d180cf8034612b200d1840e80346100600d1840280346103600d183f6803460f6e00d18467803460f7a00d183e1803460f9200d183e680346102200d180b0803460e0600d1822a8034601a2010d844681292021700010085c11e4021704630085c002c021700130085c19840217031d0085c0064021704710085c00b4021707590085c01b4021704410085c00540217045f0085c0c2c021700f50085c0f3c021704770085c0e6c0217096f0085c116c021703090085c1934021709330085c1d0c0217018f0085c1e340217016f0085c042c021b01b50086c0904021b01ad0086c067c021b00af0086c159c021b08b30086c24240ad1010b80168042e0f1a010b80b78042e0002010b823c8042e08ee010b82318042e0016010b80098042e0cc2010b818e8042e0032010b82388042e0eb2010b80368042e0736010b82208042e002a010b822f8042e0616010b807a8042e12de010b83ef8042e0ba6010b81848042e086e010b83268042e0ca2010b84998042e131e010b821a8042e0cda010b833a8042e0042010b83c98042e0f1e010b82168042e000a010b821c8042e05e2010b831e8042e0d0e010b831a8042e1192010b80618140a002b0001000ac11dc002b0479000ac118c002b000b000ac004c002b0661000ac0c74002b0019000ac11c4002b002d000ac1d64002b006d000ac0e6c002b078d000ac1104002b098f000ac10d4002b066d000ac19d4002b00150085c0c2c021709330085c0c24021706510085c1934021704370085c03d40217045b0085c25bc021703cf0085c0eac021707df0085c0aac0217010b0086c0bc4021b042d0086c0434023702b7008dc1a1c02370303008dc190402370347008dc046c026b05d3009ac05bc026b0021009ac06d40355) (ReplayFast.packedGroup 3 0x493009cc094c0215006382d58018e0b5a0063827e8018e09ee006382748018e0266006380ea8018e013e006382e88018e08d200638031804e6043606ac809ac2564026b07b1009ac10bc026b0667009ac19a4026b000f009ac19ac026b07f7009ac2044026b07cd009ac1f24026b07c3009ac1ef4026b07b7009ac03e4026b0673009ac11b4026b0671009ac19d4026b0853009ac2064026b07b5009ac2094026b07bb009ac1f04026b07c7009ac160c026b07f1009ac2034026b07f5009ac21fc026b0587009ac1f4c026b036b009ac04cc026b08b7009ac0c4c026b0469009ac20a4026b0641009ac0ff4026b005f009ac113c026b032b01a5404360cda010d833a8043605ae010d816d81a1a01f3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7c30031c1ef400c707b70031c03e400c707df0031c041c00c701050031c115c00c704630031c263c00c7066d0031c19d400c700930031c043400c707670031c10b400c702b50031c0aec00c706870031c018c026b0135009cc125c02730483009cc124402730133009cc1d8c027305d1009cc07540273009f009cc11a40273041f009cc1ab40273) (ReplayFast.packedGroup 1 0x31c0c7c00c700010031c11dc00c704790031c040c00c706670031c19a400c7000f0031c19ac00c707f70031c204400c707cd0031c1f2400c7))))
def a15 : List (Nat × Nat) := [(5,0x1e60c1048818404001f), (9,0x5c01e60f0060826011808003e81b40c80500278124082018), (10,0x17807983c01b00b8054026010007d02c0124082018), (22,0x3cc19c0c105c024410007d03081780b00500278124040018), (49,0x1e60f006f03381820b804c824410007e03e81840b405802b014009201e), (73,0x3c01c00ce06403141600a004882140a0045), (100,0x36018a0b8050026410a018), (104,0x5e01f00f3078027810007d02c012408201e), (124,0x2e803cc13c01e), (133,0xbc03e01e60f005402000fa0790308160092038), (134,0xf304f824411e084), (141,0x6f02f814009f04b024411601e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98f0016c10d4005b002d0063c1144018f065b0063c195c018f06590063c12c4018f04a90063c0234018f02a30063c1e6c018f02510063c031c023707dd008dc1f7c02370157008dc0f0c023701ab008dc1e2402370187024c4031e005a00c7832b8031e0cb200c7832d8031e001600c780008031e0cfe00c780468031e096200c781518031e08a200c783cd8031e04a200c781218031e093600c7823b8031e08f200c782548031e073600c780868031e08e200c7818d8031e093e00c780eb8031e0c2e00c7822b8031e131e00c7821a8031e0bce00c781c58031e06f200c780638046e0956011b81e18046e0eca011b83c48046e0f06011b82168046e0932011b82188046e0582011b80018046e0c5e011b821e80c5a018f04b10063c118c018f067b0063c19e4018f01570063c21ac018f06830063c12d4018f0461020b400b60002002d833f800b608ae002d8005800b608f2002d823b800b6131e002d821a800b60cda002d833a800b6005a00c780318031e0fbe00c780468031e063e00c780678031e073600c780638046e09ba011b82728046e02ae011b83318046e01f6011b847b8046e0d8e011b826c8046e0226011b82338046e07da011b81f98046e1316011b82708046e09ae011b820e8046e03f2011b82738046e033a06d68089c1394022706630089c055c022704630089c19ec022706770089c258c022704110089c11d4022704250089c265c0227045f0089c1384022701d10089c06ac0227022703a2403ee0cf600fb833b803ee075600fb81d481042019f06670067c19bc019f06650067c1584019f062b0067c18a4019f0663046f4031e063e00c780008031e0fbe00c7823c8031e08ee00c780838031e020a00c7822b8031e08c600c784c78031e086a00c781cd8031e021a00c7809a8031e0d1e00c7838e8031e08b600c7816a8031e075200c783b38031e085a00c7815a8031e057600c780678031e08a600c783318031e0cba00c7832f8031e06e600c782bc8031e0a2200c782aa8031e0a4a00c7845b8031e03aa00c7804f8031e0ba200c782d98031e0a8e00c780308031e018e00fb807d81c6a019f04570067c118c019f067b0067c19dc019f066d0067c19d4019f04110067c24cc019f07d10067c13ec019f04950067c15ac019f05790067c1444019f04cf0067c161c019f02b30067c0754019f009f0067c1794019f087f0067c25c4019f07cd0067c1f24019f07c30067c1ef4019f07b70067c206c019f07b30067c1fb4019f07a70067c044c019f01250067c04b4019f02230067c0714019f071b0067c06b4019f086b0067c1154019f0461044d402360002008d823c8023608ee008d84c780236086a008d8259802360952008d824d802360cc6008d81cd802360636008d8086802360d1e008d83aa802360762008d81d480bb200c700010031c11e400c7098f0031c10d400c7005d0031c12cc00c704a90031c126c00c706630031c0f0c00c7031b0031c0b7c00c707830031c1a3c00c703b103aa400b608c6002d8000800b6005a0063823a8018e0556006381518018e0fbe0063802e8018e010604b08016c0004005b067f0016c115c005b000b0016c118c005b04790016c11dc005b098f0016c10d4005b002d0031c017400c704a90031c126c00c7039b0031c0f0c00c7031b0031c0b7c00c707650031c1e2400c707830031c1ddc00c7042d0031c126400c708af0031c0b4400c7049f0031c22a400c702c10031c061c00c704a10031c237c00c7062f0031c18c400c7065d0031c030c00c707730031c129400c703150031c0c5c00c704610031c0d9c00c701b10031c128c00c701bb0031c023412f9002d8000800b60cfe002d8005800b608f2002d823b800b6131e002d821a800b60cda002d833a800b6005a0063822d8018e02ae0063826e8018e0ab2006382558018e0636006381cd8018e021a08f68016c0004005b07df0016c179c005b04770016c11e4005b01050016c19fc005b04570016c002c005b04630016c263c005b066b0016c19a4005b046d0016c00b400c704dd0031c13cc00c705590031c12ac00c7031b0031c0e6c00c7010d0031c04d400c705670031c1d9c00c7042d0031c0aec00c705090031c075400c7009f0031c04e400c708b70031c14fc00c700630067c1184019f03e10067c06b4019f04730067c070c019f02270067c0714019f071b0067c22b4019f06970067c0494019f00cf008dc1824023701d9049b4018e0002006383ef8018e0bce006380058018e09ba0063818d8018e08ae006382318018e08ee0063823c8018e0cfe006382ac8018e0736006380868018e131e0063809a8018e0ece006382168018e0576006382b38018e0a12006380ea8018e013e0063809c8018e0ef20063808d8018a02730509009cc174402730455009cc0d9c02730363009cc03cc0273052f009cc14fc027300fb009cc016c1199011b80008046e0fbe011b815d8046e0a12011b82e88046e0cda011b833a8046e056a011b83438046e0016011b826e8046e021a011b818d8046e0bce011b845b8046e023601398189804e60a7e0139817a804e60d7e01398069804e60efa013982a6804e601e6013982b4804e604b2076a8031c142400c705d10031c159c00c7067b0031c19e400c7056d0031c0dac00c701330031c105c00c704690031c107c00c708ad0031c15a400c702530085400b60002002d823b800b608f2002d8081800b60016002d8007800b60cd6002d8334800b60cce002d833a800b6005a006382308018e0322006380cb8018e033a006383fb8018e1022006383e68018e0f92006383e18018e0f7a006383db8018e00c60139823e804e6093a013984ac804e6103608028031c000400c704770031c11e400c701030031c199c00c706690031c003c00c7066b0031c1fdc00c708110031c1f3400c707c90031c1f0c00c707bd0031c1edc00c700f90031c19fc00c70063009cc04e4027b0563009ec0e6c027b010d009a404e606d608aa809ac263c026b0435009ac0f3c0e39) (ReplayFast.packedGroup 4 0x105002fc1f8400bf0587002fc21fc00bf0971002fc1f3400bf07c9002fc1f0c00bf07bd002fc1edc00bf081b002fc1ecc00bf07ed002fc1e9c00bf0569002fc19ac00bf0161002fc19a400bf0103002fc256400bf07b1002fc206400bf07b5002fc1eec00bf07c1002fc1f1c00bf0583002fc1fc400bf080d002fc1fd400bf0191002fc1f7c00bf0577002fc0aec00bf050f002fc027c00bf02b3002fc10d400bf071d002fc0ea400bf02d5002fc1a3c00bf0123002fc0e1400bf037f002fc24cc00bf0755002fc22dc00bf04cd002fc15f400bf0829002fc061c00bf005f009cc0224027301bb0466404b60002012d802e804b60fbe012d818f804b608c6012d84c7804b60cda012d833a804b610d2012d83be804b61166012d8397804b60ef2012d823a804b60576012d83b3804b60866012d8363804b6021a012d826c804b609ba012d8270804b609ce012d83a2804b603f2012d80ce804b6044a014a808dc031c0237045d008dc00040237067f008dc115c02370463008dc11e402370477008dc263c02370435008dc19b402370675008dc12a40237049b008dc1e640237039b008dc0c6c02370869008dc1df40237072f008dc043402370067008dc1de4023702d5008dc25bc023703a9008dc0bc4023707df008dc0cbc023702b7008dc1c4402370385008dc1a1c023708af008dc10fc0237030103b84031e0cb600c7832c81e62005b00010016c19fc005b04570016c002c005b04630016c11e4005b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1002fc11e400bf002d002fc031c00bf045d002fc002c00bf011b002fc0c7c00bf00c9002fc11dc00bf0107002fc049c00bf0457002fc118c00bf066f002fc199c00bf0665002fc05b400bf0119002fc048400bf012d002fc138c00bf010d002fc04d400bf098f002fc017400bf0767002fc0ad400bf0493002fc19b400bf0675002fc13e400bf) (ReplayFast.packedGroup 0 0xbf))))
def a16 : List (Nat × Nat) := [(22,0x79830412206102c0124040018), (47,0x8083cc1820910308124040018), (49,0x79833c18209103e013003c018), (70,0x79830413009103e013003c018), (99,0x1e60c105c81840b2049), (103,0x7983301900c506082e00f804c), (125,0x3f41e60d1066831417807c), (137,0xf3076030413c07c030816009e04902080bc04001e), (141,0xf3060826012206102c812403c018), (150,0x1f20f306c03201820b804c8244108068030814008c01e), (154,0x3cc1e20cd060826412208e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4790049c040c012701050049c19fc012704570049c263c0127066b0049c19a4012706670049c19bc012700d90049c044c0127031b0049c024c021706650085c0eb40217006d0085c0eac021703a90085c042c025b07df0096c10b4025b070d0096c06d4025b01ab0096c05ec025b01ad0096c0464025b07d10096c25dc025b056b0096c161c025b07b50096c065c025b087f0096c1eec025b07f50096c1f04025b080d0096c1f1c025b07f102c1404660cf60119833b804660cc604108089c19ec022706770089c136c022704e50089c0eac022703a90089c198c0821010b82378042e005e010b80168042e02de010b80058042e08b6010b822b8042e0002010b823c8042e131e010b821a8042e0cda010b83338042e0cde010b833a8042e0126010b80368042e05e2010b83328042e0fbe010b80868042e0d8e010b81d58042e09ba010b80898136201b305a1006cc176c01b3046f006cc05bc01b3043b006cc118c01b30617006cc061c01b301ab006cc06d401b30251006cc1b3c0475009380168024e0bb6009382378024e02de0093821d8024e08c6009380008024e0cfe0093823c8024e08ee009381cd8024e0082009382628024e017a009382d08024e0ac20093830b8024e030e009380d58024e036a009381288024e0d9e023a8036c10d400db02e50036c25bc00db06250178400be08ae002f8000800be08f2002f84c7800be086a002f818e800be0eb2002f8017801b60fbe006d8097801b60f12006d8178801b60c4a096e8017c002c005f01190017c0004005f04790017c115c005f07590017c0c74005f06610017c10fc005f002d0017c176c005f016f0017c19fc005f04630017c11dc005f098f0017c10d4005f06670017c19bc005f012d0017c04e4005f01350017c042c005f04db0017c1994005f006d0017c141c005f002f0049c1894012700410049c11c4012701d70049c11ec012706f10049c0bc4012709630049c031c01270093006cc0c3c01b30403006cc067401b1010b80058042e005a010b80b78042e0bb6010b80968042e0cc2010b818e8042e0002010b823c8042e08ae010b83ac8042e0232010b809c8042e026a010b823b8042e0206010b833f8042e131e010b821a8042e0736010b8085804f605da013d8086803d2021704570085c1d640217043f0085c176c0217016f0085c10ec021704630085c11b40217096f0085c0f3c021703ab0085c0ea4021703090085c1d54021704370085c0084021701b50085c0904021701ad0085c06ac0217010b009ec17d4027b0495009ec15ac027b018d009ec065c109101358000804d608f20135822b804d60eb20135818e804d60cc20135821f804d60876013584c7804d6086a01358336804d60cce01358337804d60cea0135832b804d6113a01358332804d6026a013d815b804f60d0e013d831e804f60602013d8347804f60d82013d81e7804f60752013d8184804f60eaa013d821b804f609ca013d8010804f6048200d0809cc10fc0273043b009cc118c0273030b009cc0c340273045f009cc10dc027301ab009cc06d4004101358337804d60cce0135844e804d60cca01358224804d60eb20135821f804d60de2013581e7804d60752013583ad804d606120135832880cc2025b000b0096c0464025b00010096c11e4025b04570096c1d64025b031d0096c1984025b002d0096c05bc025b067f0096c11dc025b098f0096c10d4025b066d0096c199c025b066f0096c19d4025b042d0096c0014025b06f10096c0bc4025b012f0096c049c025b06570096c2274025b06650096c0434025b06c70096c0f3c025b03ab0096c1374025b04d90096c1384025b01f90096c044c025b009704904049e09aa012782838049e0736010c8091c174c0247043b0091c0004024704350091c0904024702470091c00840247070d0091c1714024704b70091c1314024700610091c0c6c0247009f0091c0264024704cb0091c12f4024703cf03bf4017e005a005f82318017e0a1e005f80028017e00be0123805e8048e024201238155815f200bf000b002fc138c00bf031b002fc115c00bf0001002fc11e400bf098f002fc198400bf0759002fc017c0729012180058048609c6012180008048608ee0121823c804860cfe012182af8048607360121808680486063601218016804860ba6012180b78048608760121823180486131e0121821a80486017a01218266804860afa012180c3804860bda012182d0804860e1a0121801b80486036a0121835e804860356012182188048608b602ec808cc000402330479008cc115c02330759008cc0c740233098f008cc10d40233045b008cc055c0233015d008cc1e24023304dd008cc1dbc0acd00c7821d8031e08c600c7834d8031e0d0600c780da8031e0b920020802fc115400bf0001002fc19fc00bf000b002fc263c00bf0435002fc138c00bf055f002fc143c00bf0367002fc0d7400bf036b002fc1db400bf0535002fc154c00bf057f002fc15dc00bf01f7002fc177400bf029f002fc057400bf071b002fc08841159002d8000800b608ee002d823c800b60206002d8082800b608ae002d8005800b608c6002d84c7800b6086a002d8335800b60cd2002d8333800b60cde002d833a800b6005a005f822e8017e02da005f808c8017e024e005f80b08017e0242005f80638017e0236005f818f8017e00ba005f80648017e0fbe005f83328017e025a005f82b48017e09c6005f827c8017e0926005f83f08017e021a005f84ac8017e0b0e005f809a8017e0e3a005f83b38017e0f62005f843f8017e05aa005f81d48017e0576005f840c8017e0a1e005f83da8017e0f76005f83e08017e0f8e005f82c18017e0fe2005f84068017e0fea005f80c88017e00be01238091804e6087e01398330804e60c8a03088091c15dc024702b30091c118c0247067b0091c19e4024700bd0091c13340247057d0091c061c024705ed0091c0224024701c30091c089c0247071b0091c22b4024704550091c11a4024701f50091c10640afd) (ReplayFast.packedGroup 3 0x10049c19fc012700930085c0ac4021702ad0085c1f7c021703c90085c0f0c0ab9009380168024e0bb6009382378024e02de009380058024e08c60093822d8024e00020093823b8024e08f2009380818024e0cfe0093822b8024e131e009380078024e0cd6009383348024e0cce009380178024e0126010b825b8042e08fe010b82628042e0636010b84ac8042e0736010b81e18042e079e010b805a8042e021a010b82638042e0ece010b82658042e0f6e010b82168042e03a2010b83de8042e018e010b83e18042e0322010b80cb8042e0f92010b83fb8042e102207cc8049c11bc0127002f0049c00b4012705db0049c05bc0127043b0049c002c012704630049c116c012700010049c11dc0127))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x12d8184804b6026a012d821b804b60582012d8010804b60c5e012d80da804b60622012d8230806b200bf000b002fc138c00bf031b002fc00b400bf05d3002fc05bc00bf0121002fc10fc00bf0661002fc0c2400bf030b002fc193400bf0135002f4042e0002010b823a8042e0e5e010b82af8042e0786010b81e78042e0fbe010b8159815da0127) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x12d8000804b608ee012d823c804b60736012d8005804b609c6012d8086804b60636012d8016804b60ba6012d80b7804b60876012d8231804b608ae012d8266804b60e9e) (ReplayFast.packedGroup 0 0x12d8216804b600be012d81bf804b6070a))))))
def a17 : List (Nat × Nat) := [(22,0x3cc1820910308124040018), (23,0x1f00f3060827412208003c8184092020), (47,0x2000f8079837018209104602000f00610248104040008), (54,0x79834419e0c5058028012208c), (73,0x79834418209103c8184092020), (99,0x7c02000f206803081780b005001c0080032008), (108,0x10007d03c81840a0049022808003a019), (133,0xf306c034418209104081e00c204c), (137,0x79834418a0c104f01f009801e), (140,0x1fa0f3076037018207c), (144,0x10007c03cc18209c04882000f00610248104040008), (145,0xbc83cc1900c1054027012206802c01300820290100078032008), (147,0xf306282a012208f026011405001e), (150,0x7c03cc1b80cd060824411808904001e00c2050024810404001c), (156,0xbc050027413408c04001840b005001c0080032008)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa383298028e0cb600a3832a8028e0cae00a382af8028e0a7a00a382838028e03a200a384848028e000a00a3804f8028e049e00a381238028e124600a380798028e014608cc8065c1574019702a90065c179c019705d30065c115c0197066f0065c199c019706650065c18ac0197045b0065c19e4019706770065c19240197065f0065c02fc0197051b0065c0274019700b30065c157c0197040f0065c1cbc019704650065c0f8c019708650065c0884019700f30065c032c019b00cd0075c136c01d7076303e9402ce055200b380e8802ce121200b3812982192012700010049c19fc0127055d0049c11e4012704570049c19bc012706670049c1994012706290049c18ac012703210049c12a4012706590049c1d5c012700c90049c033c012708df0049c157c0127045d0049c0aa40127065f0049c1754012701d10049c21d40127051b0049c094c10c9005f80098017e08b6005f80008017e0cfe005f822b8017e08f2005f83338017e0cde005f82218017e00be009382ad8024e0cca009381e38024e07a6009383158024e0c52009383ef8024e0ab2009382ae8024e01d6009380788024e012600b38254802ce0cb200b383ab802ce019200b38067802ce11be00b382af802ce08ba00b3832f802ce03a200b3843a802ce0a3600b3812982192012700ed0049c03c4012704350049c263c012700010049c11e4012704570049c19bc012706670049c1994012706270049c110c012706250049c0bc4012706290049c18ac0127067f0049c19f4012706770049c014c0127004d0049c1314012704db0049c1984012702dd0049c194c012703090049c14b40127065b0049c0f6c012701f90049c157c0127092102b04017e0026005f80008017e08f2005f81e68017e0756005f81d48017e0126005f82568017e00be00b3808c815ca012700010049c11dc012704790049c0414012700130049c0f34012703c30049c1594012703cf0049c15bc012700150049c1f7c012700ed0049c03c4012700eb0049c0b54012703a90049c0eac0127039b0049c110c0127045b0049c115c0127098f0049c0234012704c90049c0124012704df0049c0434012707670049c10b4012702bb0049c142c012701d50049c22b40127021b0049c0184012704450049c16cc0127051f0049c197c0685008d8330824ca00bf0001002fc11dc00bf0479002fc041400bf0013002fc0f3400bf03c3002fc159400bf03cf002fc15bc00bf0015002fc1f7c00bf00ed002fc03c400bf02d5002fc0ea400bf039b002fc110c00bf045b002fc115c00bf098f002fc19b400bf0675002fc10ec00bf0053002fc013400bf0921002fc1d0c00bf04c9002fc137c00bf0571002fc198400bf030b002fc043400bf065b002fc1df400bf0301002fc1d9c00bf0779002fc0adc0d0d001580f98005603de09508009c116c002700010009c11dc002704790009c04140027067f0009c115c0027098f0009c19b4002706750009c118c0027005f0009c110c002700930009c0e6c002703c30009c0f3c002703ab0009c0ea4002702d50009c1f7c002700eb0009c03c4002700ed0009c0144002700570009c0164002700b30009c1d0c0027049b0009c02340027011b0009c1264002704ab0009c12bc0027010d0009c1984002703090009c0c2c002707670009c1934002703010009c1a1c002702b70009c127c002700150009c0754002702530009c004c0ed100b38000802ce0fbe00b38231802ce08ae00b3823c802ce131e00b3832c802ce021600b38499802ce0166012d8265804b6096e012d8263804b6088a012d8086804b60ece012d8216804b60576012d8460804b60976012d8454804b603aa012d8030804b6089a012d81a2804b60436012d819c804b60e8a04be8085c0004021707df0085c118c021704570085c263c021706630085c197c021706610085c0e14021704bd0085c132c021704b70085c131c021704cf0085c079c0217010d0085c1d9c021702bb0085c2624021708970085c12ec021704cd0085c094c130d00b38231802ce08ae00b383aa802ce11be00b38499802ce099600b3825b802ce099e00b38086802ce0ece00b3815d802ce0166010b844b8042e0976010b82668042e04a6010b80eb8042e10ca010b81a1812f20127005f0049c110c012700010049c19fc012704570049c11e40127098f0049c199c0127066f0049c1994012706270049c18ac012706290049c01b4012707df0049c015c012700590049c1314012704a90049c198401270659046f4017e08c6005f80008017e0cfe005f822b8017e08f2005f83338017e0cde005f80058017e005a005f821d8017e0e86005f80498017e00be010b826d8042e0cca010b82af8042e0636010b802081cba00bf0001002fc19fc00bf0457002fc118c00bf002d002fc10ec00bf0743002fc024c00bf010b002fc05bc00bf000b002fc116c00bf0479002fc11dc00bf098f002fc10d400bf039b002fc0f0c00bf03cf002fc0eac00bf03a9002fc0b5400bf07df002fc017c025b065b0096c1df4025b00810096c22cc025b072f0096c0e34025b04230096c04d4025b032f0096c04b4027b02f1009ec043409c101358000804d60fbe013581c2804d6071a013582e9804d6087601358005804d608c60135823c804d6131e01358336804d60cea01358388804d6086e01358457804d6087e01358185804d6025e013583b3804d6085a0135815b804d6004201358343804d6036a01358180804d6035a0135826e804d6033a04e68097c19b4025f06750097c2324025f063d0343404b6086a012d8197804b60c8e012d8178804b6021a012d8272804b609ba012d8273804b609ae012d80ce804b603ea012d80f381b5a00bf002d002fc000400bf07df002fc174c00bf0477002fc11e400bf039b002fc05bc00bf043b002fc002c00bf0463002fc115c00bf098f002fc138c00bf031b002fc043400bf0767002fc10b400bf005f0096c0e14025b07550096c15f4025b012d0097c1c34025f01870097c06d40355) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x56f0051c0004014703c30051c1f7c014704790051c0eac014703a90051c024c014702a90051c179c014704770051c0414014705650051c0054014702d50051c017c0147045b0051c115c0147067d0051c19e40147043b0051c174c014707430051c028c019b05710066c196c019b00830066c1df4019b08b30066c0e14019b037f0066c1194019b07790066c15d4019b07a30066c0854019b02210066c032c019b009d0066c03cc019b00d30066c035c019b05410066c14c4019b032301a84032e0d96051e8051c15bc014702a90051c02cc014709210051c147c0147009f0051c1b2c0a150093808c815ca0083005f0020c004c0083045b0020c0004008304770020c11e4008301050020c19fc008304570020c19ec008306770020c199c0083066f0020c19d40083055b0020c1994008304f10020c122c008303210020c0f1c008303d30020c0104012709590049c1f7c0127055d0049c1ec4012708190049c1ed4012707bb0049c1f04012707c70049c1fbc012709710049c21fc012705870049c024c0147043b0051c174c014700a30065c1f44019700cf0065c198c019704130065c258c0197065b0065c195c019703db0065c119c0197055f0065c141c019704c50065c05cc019701d10065c0abc019700050065c027c0197070d0065c085c041d00a382e98028e087600a382ae8028e08ae00a383378028e0cce00a383328028e0c5200a383158028e0cfa00a3833b8028e0bce00a381548028e0196) (ReplayFast.packedGroup 0 0x14700130051c0104014703cd0051c0f3c0147))))
def a18 : List (Nat × Nat) := [(9,0x1e60d106082440c2049), (10,0x3cc1c007103781900c004f), (32,0x1e60d10660304122049), (47,0x1e60d10608244092021), (70,0x1b80c104e826412208c), (73,0x3cc1d80e006e03040f8060), (81,0x1e60d10608244092019), (89,0xf003e81e40e2050024810405a019), (101,0x7983b01c00c105482300c002c), (151,0x7982e01600a9052026c11e084)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56f001fc1f74007f0159001fc040c007f0667001fc13d4007f048f001fc2564007f07b1001fc2064007f07b5001fc1eec007f07c1001fc1f1c007f0583001fc1fc4007f000f001fc19ac007f0669001fc147c007f005f001fc197c007f02d1001fc0d0c007f050b001fc1de4007f0783001fc0bbc007f064b001fc0754007f05d7001fc0014007f077d001fc110c007f031b001fc0b04007f0571001fc137c007f062f001fc18c4007f0173001fc030c007f0021001fc1504007f0043001fc04a4007f0017001fc0494007f0147001fc0514007f010f001fc00fc009b080d0026c00a41029004182b78010600020041833f801060ab60041800980106131e0041821a801060cda0041833a801060082004d8032801360a16004d82e88013603aa004d802480136009a0053828f8014e0cbe005381688014e068a005381a18014e088a00538029801c60ae200718157801c600d200718256801c6063e0071847b801c60de20071831f8230200a7064b0029c115c00a707790029c004c00a7098f0029c10d400a709890029c1df400a7038d0029c1d0c00a706f10029c0bb400a7063f0460401360092004d82b7801360a16004d80ea8013608ae004d83bc801360002004d823b8013608f2004d8082801360cce004d8335801360cd2004d827a801360cea004d82478013612b2004d83d8801361032004d83da801360f76004d83e0801360f8e004d82c180136129e004d84098013610fe004d82c3801360026004d84c780136089a004d82f1801360b66004d845480136013a004d82b8801360cb6004d84c4801360efa004d823a80136071a004d84bc801360e22004d83a18013603ce004d817b8013600ba004d8378801360aca004d8218801360ed2004d810e801c2009300010024c11dc009304790024c19fc0093055b0024c0e6c009300130024c115c0093098f0024c10d4009304430024c0124009b04ad0026c014c009b004d004fc1324013f04df004fc1d64013f010d0176401260886004980008012608ee0049823c801260cfe004982ad801260736004980098012608ae004984c780126086a00498336801260cea0049847b80126021a0049826f801260092009f82648027e0cc2009f83ac8027e01ea0934804ec0abc013b050b004ec16cc013b05e3004ec0754013b05d1004ec0004013b0477004ec11e4013b067f004ec156c013b039b004ec004c013b098f004ec10d4013b066d004ec19d4013b0069004ec12b4013b031f004ec0174013b08f7004ec1594013b010d004ec1b1c013b04df004ec14c4013b00d5003f401a608de0069821d801a6000a006980b9801a600c20069803480276048e009d8010802760b92023a8032c000400cb067f0032c156c00cb056f0032c010400cb00130032c115c00cb04790032c263c00cb06570032c017c00cb044d0032c0194013b0077004ec1d0c013b04ad004ec174c013b009d004fc110c013f031b004fc0c74013f038d004fc0df4013f0383004fc137c013f04c9004fc1cbc013f098d004fc247c013f0795004fc2264013f0571004fc15cc013f0295004fc21ec013f0241048b40276131e009d80098027600ee009d8256802760ba6009d82f1802760002009d823b8027608f2009d8082802760cce009d8335802760cd2009d827a802760cea009d82478027612b2009d83d8802761032009d83da802760f76009d83e0802760f8e009d82c180276129e009d84098027610fe009d82c3802760cfe009d82ad802760736009d821a802760cda009d8360802760f06009d8086802760d8e009d82b28027609be009d82988027602b2009d80268027601aa009d803f802760ae2009d804180276083e009d823a8027612f2009d82ba802760d76009d8110803ca00ff01d1003fc0abc00ff06c3003fc088401e50077818f801de057606f08032c000400cb067f0032c156c00cb005f0032c178c00cb044d0032c15bc00cb00410032c11dc00cb04790032c0e6c00cb00130032c115c00cb098f0032c10d400cb066d0032c19d400cb04310032c1d6400cb02c90032c0ec400cb04c90032c1a1c00cb00930032c079c00cb0065003bc194400ef0445003bc01c400ef0077003fc087400ff0249003fc01fc013b031f004ec23dc013b06330344401fe0ade007f8154801fe0002007f823b801fe095a007f8029801fe0ba6007f82d0801fe0d9e007f8484801fe0ed2007f82b8801fe010e05648032c0adc00cb06570032c112400cb00130032c115c00cb098f0032c10d400cb066d0032c19d400cb03310032c232400cb075b0032c1c7400cb06c10032c11bc00cb038d00414017e0a3e005f81688032a0083009f0020c02740083050b0020c147c008302d100654004e00020013823c8004e0026004180208017e079a005f81e18017e079e005f81d58017e05aa005f83ef8017e0ade005f802f80196013e0065804e801960a16006583658147a00bf0041002fc0f3400bf0013002fc028c00bf04ad002fc196400bf031f002fc0f3c00bf056f002fc000400bf03c3002fc1f7c00bf0479002fc0eac00bf03a9002fc024c00bf02a9002fc179c00bf0477002fc041400bf0565002fc005400bf02d5002fc0e6c00bf005f0032c116c00cb098f0032c10d400cb066d0032c19d400cb00cd0032c142c00cb05d10032c075400cb08ad0032c088400cb021b0032c087400cb07210032c019400ff051f003fc197c00ff0345003fc0d0c00ff0651003fc111400ff0061003fc10b400ff02f1003fc0bfc00ff063f003fc18cc0d0d0065828580196086a00658336801960cea006582268019603ce006582d98019600c20065803a8019600ca007f8216801fe00fe00d381788034e0d8e05308066c1964019b031f0066c0aa4019b00010066c263c019b04350066c19f4019b06790066c19b4019b06750066c0aec019b00cb0066c0bc4019b01e70066c10cc019b010d0066c1b1c019b00f70066c137c019b05310066c2584019b00d50066c252c019b091b0066c111c019b054f0066c0d6406a1) (ReplayFast.packedGroup 3 0x6581298085200a704ad0029c05cc00a7056f0029c074400a705db0029c132400a705a10029c005400a701590029c115c00a700210029c04a400a702170029c090400a701250029c242400a701110029c15cc00a709510029c02f400a701dd0029c11d40429004d80b9801360ade004d80e8801360bb6004d800a8013602b2004d822b801360a16004d804d80136000a004d82d98013600c2004d810d801360256004d810980136024a004d80ee8013602220950801fc0004007f0041001fc1f7c007f005d001fc12b4007f0457001fc11e4007f0435001fc004c007f098f001fc1e24007f04c9001fc1684007f0743001fc11dc007f067f001fc156c007f039b001fc19b4007f0675001fc230c007f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4d802e80136095a004d823b8013608f2004d833f801360ab6004d81cd801360cda004d833a801361186004d822b80136086a004d800980136131e004d83c480136020a004d82b7801360fba004d800a8013602b2004d80e880136009a006583608019608860065802980196085a00658177801960762006580498019603ce00658484801960542) (ReplayFast.packedGroup 0 0x4d801f801360002004d8020801360fbe))))
def a19 : List (Nat × Nat) := [(9,0xf30688304122049), (31,0xf307803b01c00c1048818009202c), (32,0xf307803b01c00c10488180092041), (36,0x7983801820910300124082021), (38,0xf307803b01c00c104881e40c0049), (41,0x1e60f0070030413809803c81900c004f02480b4040008), (47,0xf3076038019a0c105482440c002c), (52,0x2a010007903401240700300148090040019), (59,0x3401820b0054826412208c), (63,0x1e40e204f024810407c03c01c00c005e020)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5828f8001600be0005832f8001605a2000581a1800160a160005832580016008e0005802e800160f06000583a1800160636000584348001609be000582b88001603ae000581f580016000a04048023c0b44008f065f0023c004c008f00010023c19fc008f04570023c10d4008f066b0023c19c4008f06670023c19bc008f00a10023c011c00b70465002dc0fac00b70869002dc109c00b70743002dc258c00b7031f002dc219c00b7077f002dc03d41269004782358011e00260047822b8011e131e004783358011e0cce004782028011e009a004782128011e02d20866801fc005c007f046b001fc0004007f0477001fc11e4007f067f001fc156c007f039b001fc004c007f0105001fc263c007f066d001fc19d4007f044d001fc00fc008f005b0023c12b4008f05db0023c011c00cb04650032c075c00cb01cd0032c101400cb050b0032c254400cb04750032c109400cb04210032c15cc00cb05750032c17ac00cb06170032c077c00cb02550032c09a400cb026b0032c019400e307df0038c013400e306c7003e40196095a006580008019608ee0065823c801960cfe006582ad801960736006580098019608ae006584c780196086a00658336801960cea006583c480196118e00658264801960886006582d081b3a008f003f0023c016c008f04ad0023c11bc008f044d0023c005c008f046b0023c0004008f04770023c11e4008f067f0023c156c008f039b0023c004c008f04570023c263c008f04350023c19f4008f067b0023c19ac008f066d0023c19c4008f06670023c19bc008f06750023c0194008f00710023c1f74008f07df0023c1e24008f04c90023c0214008f04df0023c011c013b0005004ec1024013b0405004ec1e14013b00bd004ec0fdc013b03bb004ec0fac013b0531004ec15cc013b0867004ec15d4013b03b5004ec195c013b06c1004ec244c013b00e5004ec2364013b02c9004ec0dbc013b054f004ec1e1c013b011701aa4001608ae000580008001608f20005821a800160026000584c7800160f120005826480016095a00058023800160b42000584578001602e6000582ed8001608de0005823a80016084a00058022800160ae60005830b800160476000581208001600420005843d80016000a009d83ca802760cae050a8042c0004010b04790042c115c010b04350042c004c010b098f0042c1e24010b08af0042c11ac010b06710042c19bc010b04410042c0c6c010b07770042c1d94010b03eb0042c10b4010b02c10042c1014010b040b0042c18bc010b03bd0042c0c44008b03710022401c600ca0071801f801c600b600718237801c6089a0071800b801c608d600718000801c60cfe007182ad801c600260071822b801c6131e0071821a801c60cda00718338801c60cde0071833a801c600fa00718202801c600e2008581f580216063606c0803ec004c00fb0457003ec000400fb0479003ec263c00fb0435003ec19b400fb0675003ec0e3400fb06c1003ec0bb400fb08a9003ec1d6400fb08af0388401c609be00718024801c600b600718256801c60bb600718237801c6002e00718235801c600020071833f801c60ab600718009801c608ae007184c7801c6086a00718336801c60ce200718337801c60cea00718202801c607d60071832b801c60d820071818e801c606fa00718264801c6017a0071844c801c6123e007183ca801c610f6007182b9801c6052a007181208220a00cb003f0032c016c00cb04ad0032c176c00cb046f0032c005c00cb046b0032c000400cb04770032c11e400cb067f0032c156c00cb039b0032c004c00cb04570032c263c00cb066d0032c19c400cb066f0032c19d400cb04330032c230c00cb010d0032c1b1c00cb07df0032c25a400cb04df0032c14c400cb004d0032c012400cb00d50032c023c00cb03eb0032c195c00cb00650038c102400e304690038c14c400e3008f0038c137c00e300d50038c25a400e306730038c19c400e303fb0038c222400e3035f0038c0dcc00e3054f0038c258c00e3006b0038c15cc00e300850038c0a9400e300ff007940196095a006582ed8019608de0065823a80196084a006581bf80196084200658079801960ae60065844c801960aea006581278220a00b7046f002dc005c00b70001002dc11dc00b70479002dc19fc00b7055b002dc0e6c00b70013002dc115c00b7098f002dc10d400b7066d002dc19c400b7066f002dc19d400b7031f002dc196400b7005d002dc23dc00b7010d002dc1b1c00b70041002dc142c00b7004d002dc075c07d5004d8235801360ce6004d833880136080a004d8205801360842004d823480fea008304350020c19b4008306750020c23dc008308d5007b400fe002e003f8000800fe08ee003f823c800fe0cfe003f82ad800fe0736003f8009800fe08ae003f84c7800fe086a003f833c800fe0cee003f8339800fe0cda003f8338800fe0cea003f82b8800fe0cb6003f8434800fe084e003f8465800fe0e86003f8207800fe08d2003f818f800fe00ba003f847b800fe08ca003f81f2800fe0fbe003f8219800fe021a003f8363800fe0a16003f826f800fe0a62003f81fd800fe0ba2003f804c800fe01aa003f8444800fe06be003f81b2800fe0a9e003f82a0800fe00b608f8800bc0004002f0477000bc11e4002f0105000bc199c002f066b000bc19a4002f04f5000bc19d4002f048f000bc2564002f07b1000bc2064002f07b5000bc1eec002f07c1000bc1f1c002f0583000bc253c002f0813000bc21fc002f0587000bc19fc002f055b000bc0e6c002f0013000bc115c002f098f000bc10d4002f066d000bc15bc002f0041000bc1f74002f07df000bc0564002f0015000bc0174002f0789000bc230c002f0743000bc12b4002f04c9000bc22bc002f003f000bc0134002f0571000bc196c002f072f000bc1df4002f0067000bc11d4002f007d000bc25e4002f0465000bc110c002f031b000bc2264002f01e7000bc137c002f05cd000bc005c00cb02150032c085c10f5) (ReplayFast.packedGroup 3 0x571000bc15cc002f0173000bc0084002f0241000bc075c002f00170023c24240add003f818d800fe09be003f8000800fe08f2003f802e800fe115e003f823b800fe0736003f8336800fe0cea003f8461800fe131e003f833e800fe0cee003f81c6800fe008a003f81c3800fe0702003f848a800fe0ca6003f8227800fe0696003f81a0822a2002f046b000bc12b4002f050b000bc175c002f0457000bc1d0c002f0671000bc19bc002f072f000bc15c4002f03eb000bc05cc002f0617000bc101c002f0021000bc0fdc002f0241000bc15d4002f0295011d4001600020005833f800160ab6000580098001608ae0005823c80016131e0005821a800160ce20005833780016002e0005823580016007e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x98f000bc10d4002f0001000bc11e4002f067f000bc156c002f0005000bc0ecc002f0013000bc11dc002f039b000bc19b4002f0675000bc230c002f02ef000bc10b4002f005d000bc12b4002f0457000bc1e24002f04c9000bc1684002f0783000bc110c002f0743000bc142c002f02c1000bc175c002f0631000bc00fc002f072f000bc02f4002f) (ReplayFast.packedGroup 0 0x2f))))
def a20 : List (Nat × Nat) := [(2,0x3cc1d80e006082440c0049), (11,0x79838019e0c105402440c0049), (32,0x3cc1a00cd05c02c015c0a90500278132091), (34,0x4041e60cf06082fc128091), (38,0xf307883b01d00d006703041600ae), (62,0x2020f306683041580980488238092041), (66,0x1f00f307883b019e0c104f826012208e04201a009e049)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29838e800a60f320029822b800a6063600298176800a60eb200298016800a609320029802b800a60fba0029801481f7a006304570018c1d0c006300130018c0004006304790018c263c0063065b0018c21a400cd00298009800a6131e0029821a800a600020029823b800a608f2002981cd800a6021a0029838e800a6063600298176800a605a200298250800a60cea00298336800a60d820029824f800a60b6600298175800a6085a00298347800a60962002982ec800a603ae002983cd800a6010a00298123800a6095e0029804d80182004f04750013c0a8c004f072f02584006e030e001b82f68006e005a001b80b78006e0b42001b83588006e0d46001b801b8006e08ea001b81518006e0042001b83978006e0bae050e8001c0004000704790001c115c0007098f0001c0c6c000700130001c10d4000702ed0001c1d64000708af0001c0bac0007042d0001c10c4000704410001c19fc000700630001c0464000705110001c14940007016f0001c0154000705a10001c175c000705e90001c0084000700370001c06d400070003000dc00c40037043d000dc0c5400370317000dc118400370319000dc01140037069b000dc16040037072f000dc0a6c01590017822b8005e0026001784c78005e086a0017838e8005e0e86001780028005e00ae0017803e8005e0bca001780168005e0e5e0017805e8005e02de001782e98005e0b42001783868005e006e001783588005e0afa001782888005e0a4a001781588005e0b660017804c8005e03ae00688002c004c000b00010002c19fc000b04790002c11dc000b098f0002c10d4000b055b0002c0e6c000b0005000bc0ecc002f0017000dc0c6c0037010d01764005e008e001780008005e002e001b83ef8006e0092001b80028006e0cfe001b82ad8006e0026001b822b8006e08f2001b84c78006e086a001b826f8006e00a6001b821f8006e017a001b82b98006e00360027838e8009e0d1e002783a18009e095a002781be8009e0712002783978009e0ba6002783ca8009e123e0027844c8009e0ae20027843d8009e0532002781208220a00370001000dc11dc00370479000dc040c00370667000dc13d400370675000dc123c00370959000dc1ec400370819000dc1ed4003707bb000dc1f04003707c7000dc160c003707f1000dc005c00370565000dc137c00370065000dc011c00370053000dc10fc003700bd000dc15cc003707df000dc179400370049000dc00140037067f000dc156c0037039b000dc04140037000f000dc19ac00370669000dc19b400370433000dc1b1c00370531000dc03540037003b000dc00a400370027000dc20540037054f000dc20340037065d000dc1dec00370359000dc01d400370541000dc0a1c0037001b001c400ee09be003b8298800ee01aa003b823b800ee08f2003b8081800ee0cce003b827a800ee0cea003b8247800ee12b2003b83d8800ee1032003b83da800ee0f76003b83e0800ee0f8e003b82c1800ee0fe2003b8032800ee0cfe003b82ad800ee020a003b801d8010e050e00438021801ae0a9e006b832e801d2008704df0021c14c4008700d50021c11dc008704790021c040c008706670021c13d4008706750021c123c008709590021c1ec4008708190021c1ed4008707bb0021c1f04008707c70021c160c008707f10021c01940087003b0021c03140087007b0021c119c0087067f0021c156c008701070021c04140087006b0021c147c008703f10021c15bc008702a90021401ae011e006a803ac137c00eb00d5003ac199c00eb04f5003ac19d400eb048f003ac256400eb07b1003ac206400eb07b5003ac1eec00eb07c1003ac1f1c00eb0583003ac1fc400eb0065003ac11b400eb054f003ac1dec00eb035f003ac0d6400eb0575003ac150400eb08bf003ac081c00490071831f8045a00d7044d0035c007400d7006b0038c030400e305b9003a40196001e00658335801960cd2006580d180196034e0065840a8203200bf067d002fc19ec00bf035502a74016e085a005b832b8016e0cb202c08029c000400a704790029c19fc00a7055b0029c001400a703b30029c0ebc00a700130029c115c00a704c90029c198400a7031d0029c03d40615004780008011e002e004783ef8011e0092004782b28011e08f20047833f8011e0ab6004780028011e0766004781d78011e08ee004781cd8011e0026004780838011e0206004780828011e131e0047821a8011e0cfa0047833d8011e0cda0047833a8011e071a004781bf8011e070a004781768011e0de2004782198011e021a004783638011e0c5a004783438011e0c7a0047831f8011e06ae004782a78011e008e0053818581322008f04df0023c14c4008f00d50023c11d4008f04670023c009c008f00430023c0fb4008f03f10023c1084008f05730023c147c008f08d902ba4010e09be004382988010e01aa004382478010e09ea004382368010e0ade004380ac8010e002a0043804b8010e0422004384628010e043e004380e58010e11de0950800bc0004002f0479000bc19fc002f055b000bc0014002f03b3000bc119c002f0477000bc0e6c002f0013000bc0414002f0457000bc263c002f0435000bc19f4002f0677000bc19b4002f0675000bc0174002f0789000bc230c002f0783000bc1d0c002f08af000bc0bbc002f0443000bc0c6c002f042d000bc137c002f00170021c195c008700430023c0e34008f00450023c0e04008f07dd0023c2454008f06530023c191c008f032d0023c0cbc008f051f0023c1bec008f077d0023c1004008f005302b84010e095a004382648010e0b420043822b8010e0e86004383978010e017a004382b88010e0ae6004380b98010e0bb60043830b8010e0bda004380108010e0086004781208011e04d6004784848011e0ade0047801f8011e052a0047811d8011e04d2004780e68011e04aa0950801fc137c007f0575001fc247c007f072b001fc0d7c007f0455001fc0d94007f0461001fc153c007f0541001fc009c0f39) (ReplayFast.packedGroup 3 0x29833a800a60cda00298360800a60d1e00298220800a6000a00298014800de0072003783ee800de006e07de801cc001400730013001cc263c00730435001cc1c7400730799001cc00040073067f001cc115c00730059001cc01f400730017001cc21dc00730121001cc12ec00730897001cc075c024500378009800de0636003784c7800de086a00378086800de05d600378216800de00020037823c800de08ae00378176800de0eb200378218800de02ae0037800d800de09760037825e800de099a003782eb800de0b66003780eb800de112e00378042800de048e00378265800de01360060800dc0154003500298009800a6131e0029821a800a600020029823b800a608f2002981cd800a6021a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x431000dc1d0c00370675000dc19b4003706c1000dc001400370029000dc0a8c003702ab000dc009c003704cd000dc1f7400370157000d400a6063600298000800a608ee0029823c800a6073600298086800a60026002984c7800a6086a0029838e800a6006200298175800a6085a00298176800a605a20029822b800a60eb200298218800a60e86) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x31b000dc000400370477000dc11e40037039b000dc043400370013000dc263c00370435000dc1c7400370031000dc0bac0037042d000dc115c003702ed000dc1d640037) (ReplayFast.packedGroup 0 0x37))))))
def a21 : List (Nat × Nat) := [(1,0x1e60ec06e036019e0c105602a013e09804b024411c07c030814009201d), (2,0x1e60e006082440c0049), (11,0x1e60e006683041580a804e024411c0490208074018008), (13,0x79838019a0c104f82440fa049), (24,0x1f20f307003041400980488238108049), (31,0x11e08003cc1e20e0067830413c07e030008003a019), (45,0x1900c105c822410c084), (47,0x3cc1c00bc05502680c003a), (50,0x1b0c1e60e0030017c09e01f), (56,0xf305702b015608f)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1b821d8006e00360037800b800de073600378009800de131e0037821a800de096e00378014800de09ca0037805e800de084a0037820e800de09c2003783e9800de006e00398347800e605da003981d88009a006f066d001bc19d4006f08c3001bc1b1c006f07df001bc1374006f04d9001bc21bc006f05e50018c025c00fd002180008008608ee0021823c80086020a0021800180086000a002180058008601f2002183db800860f7a002183e1800860f92002183e68008612e20021843f800860b0e0021822b80086005a0021821d800860e86002180b78008600360021800b80086073600218336800860cea0021832d8008610d200218397800860efa0021820f800860062002182708008608ea00218232800860fa600218461800860d8e002183ef8008609ba0021826c8008610d60021811381d1200370001000dc11dc00370479000dc005c0037039b000dc000c00370005000dc004c00370105000dc115c0037098f000dc10d40037066d000dc19d400370443000dc0c740037031f000dc002c0037002d000dc12dc003708af000dc1d0c003700f9000dc05bc003705a1000dc1edc003707bd000dc1f0c003707c9000dc1f3400370971000dc21fc00370587000dc006c004308c30010c0084006f02ef001bc10c4006f03b3001bc0b44006f03b1001bc135c006f05e9001bc009c006f0029001bc1ac4006f07e1001bc06dc006f065b001bc21a4006f072f001bc107c006f0087001bc1384006f0475001bc1f4c006f076103ee4009e023204e48010c11dc004304790010c0414004300f90010c1edc004307bd0010c1f0c004307c90010c1f34004309710010c21fc004305870010c12dc004305a10010c05bc004308af0010c110c0043042d0010c009c004304e30010c176c00430021001bc00a4006f01b5001bc1394006f00bd001bc1094006f041d001bc11d4006f038d001bc1384006f07d3001bc1d840fb9002982d0800a60c2e00298151800a6121600d88013c115c004f07430013c196c004f08690013c1cbc004f077d0013c0204004f03810013c0cbc11bd001b825b8006e0886001b823b8006e0fbe001b826e8006e071a001b80ab8006e0e5e001b805e8006e09c6001b82728006e056200d8800bc000c002f0005000bc004c002f0001000bc19fc002f0457000bc11e4002f098f000bc199c002f066f000bc1994002f04db000bc189c002f0625000bc002c002f044303784000e00260003822b8000e00020003823c8000e131e000383338000e0cde0003818d8000e0006001783328005e0c4e0017831281bc20007031b0001c0014000700130001c115c000700010001c11e4000704770001c263c000704350001c19b4000706750001c0e6c0007010d0001c1c740007068f0001c1b04000702ed0001c0bac000707430001c10c4000707590001c0b24000702d10001c0ec40007042d0001c1a1c0007062f0001c006c000701190001c133c000700170001c1f74000707df0001c055c0005) (ReplayFast.packedGroup 4 0xdc11f400370959000dc200c0037081b000dc1edc003707bd000dc1f0c003707c9000dc1f3400370971000dc21fc00370587000dc127c003708a9000dc000c00370321000dc004c00370457000dc263c0037067d000dc19dc00370671000dc19bc00370755000dc194c003707d1000dc11440037065b000dc1f84003701d7000dc0fac00370017000dc12bc003702a100024005e08d60017821481012000b049f0002c1284000b04af0002c0564000b009b0002c079c000b098301074000e00260003822b8000e00020003823c8000e131e0003821a8000e000a0003800d8000e0006001780258005e00a2001780278005e0fbe0017802e8005e0f1204988001c006c00070003000bc0014002f0001000bc005c004304b70010c0154004300570010c126c0043005d03ef4005e00360017800b800860006002180028008600260021822b8008600020021823c80086131e0021821a800860cc2002183ac800860f120021807a800860fbe0021849a8008600b2049a800dc000c00370005000dc004c00370457000dc000400370479000dc263c00370435000dc002c00370021000dc138c0037001b0016c1e24005b002f0016c0ac40fbd001b80028006e005a001b80018006e0016001b80108006e09c6001b82ed8006e0002001b823b8006e08f2001b80828006e01f2001b83db8006e0f7a001b83e18006e0f92001b83e68006e12e2001b843f8006e0b0e))
def a22 : List (Nat × Nat) := [(1,0xf30700304122049), (2,0xf307803401580a8050026012208e04001f40d004f02480f0070018), (11,0x3c41d80e807083401820b0), (13,0x3cc1d80dc06283041780ac054028813009404882380c804f02480f0044018), (19,0x3cc1d80dc06082780f801e), (20,0x9803e81e40c2049022808003a019), (24,0xf2071027812408203e01e00e005e020)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1233 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1233 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1233 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1233 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1233 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 5, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1233 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<325) : outRef i%2≠0 → outRef i/2<1233 ∧ newAt (outRef i/2)=i := by
  by_cases he0_3 : i<192
  · by_cases he0_1 : i<64
    · have h := routePg0 ⟨i-0,by omega⟩
      rw [show 0+(i-0)=i by omega] at h
      exact h
    · by_cases he1_2 : i<128
      · have h := routePg1 ⟨i-64,by omega⟩
        rw [show 64+(i-64)=i by omega] at h
        exact h
      · have h := routePg2 ⟨i-128,by omega⟩
        rw [show 128+(i-128)=i by omega] at h
        exact h
  · by_cases he3_4 : i<256
    · have h := routePg3 ⟨i-192,by omega⟩
      rw [show 192+(i-192)=i by omega] at h
      exact h
    · by_cases he4_5 : i<320
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<325 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<325 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<325 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<325 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<325 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<325 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<325 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<325 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<325 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<325 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<325 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<325 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<325 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<325 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<325 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<325 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<325 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<325 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<325 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 17, newAt (1216+i.val)<325 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1233) : newAt i<325 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_10 : i<640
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
    · by_cases he5_7 : i<448
      · by_cases he5_6 : i<384
        · have h := newPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := newPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
      · by_cases he7_8 : i<512
        · have h := newPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
        · by_cases he8_9 : i<576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
  · by_cases he10_15 : i<960
    · by_cases he10_12 : i<768
      · by_cases he10_11 : i<704
        · have h := newPg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
        · have h := newPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
      · by_cases he12_13 : i<832
        · have h := newPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · by_cases he13_14 : i<896
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
    · by_cases he15_17 : i<1088
      · by_cases he15_16 : i<1024
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · have h := newPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
      · by_cases he17_18 : i<1152
        · have h := newPg17 ⟨i-1088,by omega⟩
          rw [show 1088+(i-1088)=i by omega] at h
          exact h
        · by_cases he18_19 : i<1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<6352 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<6352 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 64, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<6352 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg3 : ∀ i : Fin 64, outRef (192+i.val)%2=0 → outRef (192+i.val)/2<6352 ∧ wantedMask (192+i.val)=rootMask (outRef (192+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg4 : ∀ i : Fin 64, outRef (256+i.val)%2=0 → outRef (256+i.val)/2<6352 ∧ wantedMask (256+i.val)=rootMask (outRef (256+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg5 : ∀ i : Fin 5, outRef (320+i.val)%2=0 → outRef (320+i.val)/2<6352 ∧ wantedMask (320+i.val)=rootMask (outRef (320+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<325) : outRef i%2=0 → outRef i/2<6352 ∧ wantedMask i=rootMask (outRef i/2) := by
  by_cases he0_3 : i<192
  · by_cases he0_1 : i<64
    · have h := oldPg0 ⟨i-0,by omega⟩
      rw [show 0+(i-0)=i by omega] at h
      exact h
    · by_cases he1_2 : i<128
      · have h := oldPg1 ⟨i-64,by omega⟩
        rw [show 64+(i-64)=i by omega] at h
        exact h
      · have h := oldPg2 ⟨i-128,by omega⟩
        rw [show 128+(i-128)=i by omega] at h
        exact h
  · by_cases he3_4 : i<256
    · have h := oldPg3 ⟨i-192,by omega⟩
      rw [show 192+(i-192)=i by omega] at h
      exact h
    · by_cases he4_5 : i<320
      · have h := oldPg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
      · have h := oldPg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2.H2 := by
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
