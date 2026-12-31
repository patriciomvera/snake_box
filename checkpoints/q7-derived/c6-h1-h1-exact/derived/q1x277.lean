import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x5fbd7d2094c24b091d7ee204c1d713fc1f307681df1c581b606d470f06c97d004784f4047c124048016116040f903e057515d00f50fb411104481ce046c1160a0c2800a540ee06ac2860a080ea03a01a806982270850226086821608541a2067c19d056c152058c158055015303780dd else 0x1568553163ca811620d9d0ffc3f52c943f40fe0c1e0fdcb1f0fc8b1e0feccb60fe8b20305cc166129833605d7d5098826a099d8166020a1c07e41fa08b4b6106f4b5d60557d304cca1404d8a7429c43ef1ae43dd0f708110f9c3e61aac8f50fac3ea1abc6ae0f64808201c3e31aa1806) else (if page < 3 then 0x5fd8142050417105c0f5c3d60f5705d017305b8f523d44f503e301073e08f8102a8f663d90f63029cf5d3d680a43d54f54616184d60d981a60317f55f60926249ccd925b0d08257cddb2588cfc2594cff259cd01368490b369890139446f31c80b6d1c6c71a393071d606054f1540a52 else (if page < 4 then 0x208481c207904a439d046208c81d208912041206c81b40fe01b306cb43906cd43dc40c10184051024408102c40a42284043f5cfd6101d0414100fd26249879616d81d5f6c27509e427809dc2a70aac2ae0a942a9412c204082420808c8f653d842353fe02303d7c1c73ff01c33fd0ff3 else 0x6048dd13738dc9372cdca36c0db236cd0ff46e18c3629d87b614981f5f750b433acce9332109a4270cd342751b54764c2d30c505030c104f41391d72cbcb343f9cfe43f98b323f951b262998a161e986860798105fe17dc42cc945253494b2524913245c910246491124690921eb881f))) else (if page < 7 then (if page < 6 then 0x4f5d2f44e7539c4de01454dd93664ba53204c7c0cb3ca4f223c9518a3ca918c4894f2b463522649b98d663558d263198aa629587e61d186c618185560f582260517fc5f80e9d3a60e963a5514e47e98d463458c561f58215fece7d39e8e7939d8e593974e5e449d1dc63418c461f1853 else 0x51495c757d945757d4cac32a95e656bd5ad2fecc0d3000bfe4fb13ea577d3b74ed53b45770b0c2c54b122c455a94de53404cfd5a628b556a53a9440549944553914e350ec7ec1fe07f01fb87ef4f815074eb14eb1a7068d1a3d37053114a815b133451843c50f183cb0f253274fa13e6) else (if page < 8 then 0x53f150153ed6d551b14655b3d4685bd16c95b216fb40e103b4fd56a94fd16a65a953855a893845a7cf713dc130c5574f0a3c58f103d015640004f393cf4f433ce8f443cecf3f3d04f42583960f584563c5408e3b38dce633998e6852f0d923630db736f5626572d45957e15c4517160c else (if page < 9 then 0x3450c322dc8b352a18a4425dc8251c946d2165453d0acc23a072417804352ca4b1d2c65a3168d5a4175b5a396915d716935d7978a4a7d74f49a9269499921a487521c486d62f58ad71a479560158016065c0577657515d357656dc45f918346051805d3153054d952f5be973b441d104 else 0x19d066c197c65618f4621184860317c85dc172c5b313b84ec13a44e4137c4d6133c4bf127c4921210474114c3c00ef43b90eb43a60e703930de436d0d803510d083300c7030a0bdc2e10b20da25a5cf4f4b3d2a649bd23c48b11fd47bd1cd463d13c445d0ce41450063e54eb73a40de3)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x3140bf32fc0beb2f80bd72f30bc32ea4b9d2e40b812c28b082c14afd2bd8aeb2b8cacc2ad0aa72a58a102838a0b28189fe27e09f127849d727349c026cc9a423888df23648ce231c8b922b8898222c87e21b885d21308381f887dd1f4c7cc1f047b81e8477a1da87581ce06861a0c67f else 0x11041b9069419c03f00ef03ac0e5038008b01e047506e81af03f40e664c592a646d27b4969256484d20f482d17345bd169457107741d1070419905d40d903340b9024407100f3becef63bacee23b54ecc38c4e213864e0e3814d8435ecd723578d5534d8ca13274c923228c7e31c8c5d) else (if page < 13 then 0x2dbd00347611d63e511b63e491b3290919e2804a001c8472240005941644f911648f8f14ec53a4394f69438c4d913610f9061c0c83a2481a3934819392cdda1b08b2936786bf2c9cd9c14f0a4314d4e8e14e0de014dcd2714d8d2534880a328f0a3828d89a52658534025052f14b4454 else (if page < 14 then 0x3c556873a6c92d09749323a453183f556365e3d78e5e355905dfd7715da14a15d257355ca52e63d2966d54ad5fc597952a57e965d59494f5573963b53d15cd58e94a452c94b552d159e59413094c215964c012ff52ad39e4e5d32d4c7930a4be92ef4c952f243a50ec46990eb4695244 else 0x53c4bf51a5c6ef043842403c86b824cd4001accf0e344d34c1ac01d25c08545206024d0494dbc24e8daa250c54a23cc0c91d7475c2ffd6ca4b694a5393926507781d61520ce825306963c1cf122c4c6933c181d81a492964a5069007dc93d3734e94252094a33745301b789254b44b38))) else (if page < 18 then (if page < 16 then 0x641d9066415904640c0340fe4da43a4850137786a53f844f24cecfce0939391049c3e2537938d0f843c40f94e3c24f07f3366544353e09425911643240c7f93919668373d351394090402dc40f0fb168a39ed4f2247cd8b38e92934ffd6c504a155e049813a097d3585bb86a95004251 else (if page < 17 then 0x3658d9532b8cad303cc0e2c58f183c5ce423904827264c992264518743bd0d0433d0f542090841ffc69e1a7519246c1199447911d43790dc40f42b410f91ce47511d501000bb49b4f1a5a1165a391163836612c24a95927647591c64659176459914644d912644190f643990c642d90a else 0x36d06d91b614314c4d33c4b65528011c1394cb135a1fa928e1b6938c52a93053411285565530324dc6a64b90d8d21c8d825380d9a5388dc628486db3aac92e35c4b8f250164e4e596b01094018261c986005843310c8436142ca2a28886fe1c107011c146f81bd856415a851d1468515)) else (if page < 19 then 0xff81ff13f94e508f0cde39e0da50034b3702686a702d92e14f113c51050bf927042b524251620f5c24c390025b304c25e4d6d3c908f85400755921012090d3c3c11c01149780800416293417a392426130243cd091824000202551b592900a30252151857a004809100541cb07354a6 else (if page < 20 then 0x587c8de581d2a140c88ee52f526b09cc05857d12881adc90810544233fa0e0439b151e497c6dc49787fd13cc54315117921a8cd9f391d1631ab48d4201080329395c004f15bf4b0525549512a45e40c1d547cc2609581db59a8dc059e4c9c34a443f396ccd82c68cda15fca4a4549720 else 0x64c86f13c78d073c7551c45d91754abc7f71fd97914638f5b203490a1610254160c042100024f5bbc29851891672015689465896b32c10e03a2d5be079553d44e93cd54801e64fa55c253dcc7f095d688498d68609a160918fc12904b108d)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0x252030406680a51b44039c01d8121006613bc0868c7e00ce15b404e8097012201bc04c880000be00b41368021011a02c42a880770a6000a426804c0025e032c25904ae093c0c9c083800108080fa01e803cc07940f181e2030002b20a3812f025804a400440c100d701d2008c0818025023a021003c0007 else (if page < 2 then 0x18e009cf2700d90016012c02280a90006756808d9d1e3a2c02bcde21bb8013600bc018806301fa006c034801333246608cc0196e31440204c1404e7009214dc266812b0afe50d8077814725ac4b5095a012500ca491010480b301aa03248ff011701720254002913401fe036c00f9012200402ac7f70fec else 0xbc8800aadde5a2cb44968800f3007eb4316852ce85824b0415da2b8456f8002553d000d5480a8e951c2a3653dc01054dc00575188a23003980ad50c09f493cd27844bf4003d2d525a80232027c05e85054850014d1eb232c00a2048d1750043026289d017381014380159d08d20a4))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x2ec0bb02ec0bb00900bb02740bb00b80bb02ec06900cc05301b00bb00ac0bb02ec0bb02800bb023808b02ec0bb01e805f02ec07902200a202cc0bb00e40bb02ec0bb00dc06d01b802a02ec02201f8004001802801140bb01a80bb02ec0b901a000a02580a801ec0aa000004901dc018 else 0x11c06b02ec0bb02ec0bb02d00bb01640bb02ec00700e80bb02ec0bb02ec0bb011807c002004f02ec0bb02ec03d007804e01fc0bb02ec03e02ec09102ec04b02ec0bb014002601c809c010807802ec03c02ec0bb024803101bc02d00c004a02ec02f02ec02702ec0bb02ec0bb02ec062) else (if page < 3 then 0x2ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec00f02ec0bb02ec0bb02ec0bb02ec0bb01600bb02ec0bb02ec0bb02ec0bb02ec0bb02ec087007c0bb017003f02ec054022803802ec00301d409301300bb02ec0bb02ec03502ec0bb00640bb0014084 else (if page < 4 then 0x2ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb else 0x2ec0bb02ec0bb02ec0bb02ec0bb02ec02902ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec05102ec0bb02ec0bb))) else (if page < 7 then (if page < 6 then 0x2ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02140bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb else 0x2ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb00680bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb) else (if page < 8 then 0x2ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb else (if page < 9 then 0x2ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb else 0x2ec0bb02ec0bb02ec0bb02ec0bb00d80bb02ec0bb01800bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec05d02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x16c0bb02ec0bb02ec0bb02ec0bb02ec03202ec0bb02080bb02ec0bb02ec0bb02ec0bb02ec0bb02ec02502ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb01780bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec09002ec0bb else 0x2ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb) else (if page < 13 then 0x2ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb else (if page < 14 then 0x2ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb else 0x2ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb))) else (if page < 18 then (if page < 16 then 0x2ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb else (if page < 17 then 0x2ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb else 0x2ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb)) else (if page < 19 then 0x2ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb else (if page < 20 then 0x2ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb else 0x2ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x11f08cc7c2231e04f017807c02000f806801d1e04f017807c02000f805801d1e04f017807c01f00d005801d1d08ce102e808403b1c04e00f004001d00d00500191c04e017007802000e80680291c04e017007802000e80680191c04e017007801d00d00500191c04e017007802000e80500196c07601f00ddb00f806c017d807c03600bec03e01d00dfc03a01b005c642231804c00e004001900b00500111804c016007002000c80580291804c016007001900b00500111804c016007002000c80580111804c016007002000c805001164032017004d701b807c02f5c03e017003ee01f00b801eb807c032017dc03e01900bfc032017003c101880840231004800c0040011007003001110048014004001100700300111004801400600200088038019100480140060020008803801110048014006002000880300118808402200f8403e011007cf017807c01f3c03e00f003cf00f803c0173c05e011007cf00f804401f3c02200f003fc02200f003cf008803c017f008803c0177409a01d006c201d0088036680b403a00d9a02d00880366807402200db403a011006cd00e80340173402200d005f402200d005d10248044013080640220099202900c8026480a4022009920190088026900c804401348044012007c8044012007,0xed50ebf0ea90e450de10d7d0d670d390cd50c710c0d0ba90b450b170ae90abc0a8f0a630a4d09e90985092108bd0859082b07fd07cf07a207740747071b06ed0689062505c1055d04f904cc049f04710443041503e703b9038b035f0331030502d702aa027c024e022001f301c50197016b013d011000e200b400860059002c0000) else (0x4d816c07601f00e006e03200b4d816c07601f00e006e02600b5b81dc06e017b703b80dc04f6e037013805edc0ee03901bf102080c4023c4062029008f102080c405304062029008f101880b4023c4082031016c101880b4023c406202d014e202d0148046080c405a029e203101780478810406202f820310178046080c405e029e203101780b6080c405e02d9784b65e12997847e5e1119702b807c03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00e96847e5a11d9602b00d803c01800b40540249602b00d803c01680a804800c9602b00d803c01800b404800cda02d0158037580ec05a02bec05a02b005f602f01680ae5211f948446500a801c00c00520260120022500a803400e00600290130092500a803400e00600290120023380dc052027dc05e029013e102080840238408202100ce1010806402304042019008e1020808403b8404201d008c101080740230404201d00ce1020808403f8404201f008c1010807c0238404201f00cc1010807c0330807c032011c202100f80760808403e01d8403e01d008c201f00e80663e11d,0xcf70c930c2f0c000bd10ba20b730b450b170ae90abb0a8d0a5f0a310a0309d609a8097a094c091e08f008c20894087e08680852083c07d80774071006fa06e40680061c05b8058a055c052f050204ec04d60472040e03aa037c034f032102f302c502970269023b020d01df01b101830155012700f900cc009e0070004300160000)) else (if page < 3 then (0x5242334806401a00b005002481180114806401a00b00500248110011a4092045004d90248114013a40b2049022e9028812408b640a2049022e9024811c01364092047004c90238114013a4092047022d9024811c08b44092047022e702b813c08f3c092047003e7027812408f5c09e049023e2813408a005c5032813408b8a05502681172815409a045c5024811400b8a0650248117140aa049022cd024811400b9409a049022d5026812408b41097d0425b41094d0423f4108ed0423341088d0010004101f00f007003001050018004101f00f007003001050018008002080f8078038018608204082021c104081040638204101880870410204101ce08104072021c102080e40638204101e80870408203d018e0810407e021c102080fc063fc07e03b01bff02080fc03ffc08203f01bc101f80dc03ffc08203f01dce817407a01f00f007603200d5d81ec07601bbb03d80ec0577603b015806fd80ec05601bbb03d80f40777603d01d806e6e11f9b01d807c03801b80c804c0169b02d807c03801b80c804c0169b02d80ec03e01c00dc064026,0xca30c8d0c290bc50b970b690b3b0b0d0adf0ab10a830a550a2709f909cb099d096f0941091308e408b508860858082907fa07cb079d076f0741072b071506ff06e906d306bd06a7064305df057b054c051d04ee04bf049004610432040303d403a503770349031b02ed02bf025b022c01fd01ce01a001710142012c00c800640000) else (if page < 4 then (0x3e81740aa01dba05502680770817409a01dfa06102e8137e81840ba055c205d02a8137e81740b601dba05b0268077081740b601dfa06102e816f081740b604df20590248067c81840b2019f206102c8127c81640aa019c205902a8067c81840b2055c205902b8067c81840b2057e2061028804788144092011c205102480478814409a011c205102680478814409e011c20510278047881840a204fa204f02480478814409e049c205102781268813c09a011e205102781370814409e04da204f02681269e149a785069e12fa7847e9e111a703380bc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00ea703380dc05e027812808c00ede04f023803f7813c09600fde051027803e8813c08e00fa204f025803fe81b40ba04da603300b8050026812808800ca603300d805c028013409400ca603300d805c028013408800cba04d02280376817409a045ba0510268116e813409600dda05d026812e6812c08a00dba04d02581175813c09600bd605b027812e7813409600bd604f026812ed813c09a04b,0xc820c540c260bf80bca0b9c0b6e0b400b120ae40ab60a880a5a0a2c09fe09d009a209740946091808ea08bc088e08600832080407d607a8077a074c071e06f006c2069406660650063a0624060e05f80594053004cc0468043a040c03de03b00382035402f0028c022801fa01cc019e01700142011400e600b8008a005c002e0000) else (0xbc8476f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f803c81d80e806802c00e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e3f81dc0ae037fe07703380dff81e40ee037fe07903b815ff81e40ee067b88586e214fb88506e212db8847ee2111b803c010007103701b00d0050b803c010007103701b00d0030b803c010007103701b00a0030fe06f02780bff81bc0ce04ffe06f035813ff81c40de02ffe071037813ff81c40de067fe07103781afe81b40ca02dfa07103680b7e81c40da04dfa06d03580b7e81b40d604de206d0358137e81c40da06bf206902480a7c81c40d2029f20710348127c81a40ca049f20690338127881a40ce029e20690338127c81c40d2067b0853ec214db08506c2137b0847ec211db08466c2111b0038010006102f01700b0050b003800c205e02e01600a0020b0038010006102f01700b0020b0038010006102f01700a0020b0038010006102f01600a0020fe05f027807ff817c0ae01fbe057027807ff817c0b601fbe05b027807ff81840be01ffe06102f813eb80dc03e01740b40540260073e817409a01d,0xd0c0cf60c920c2e0bca0b660b020ad40aa60a780a4a0a1c0a0609f009da09c409ae0998093408d0086c083e081007e207b407860758072a06fc06ce06a006720644061605e805ba058c055e0530050204d404a604780462044c04360420040a03f403de03c803640300029c023801d401a60178014a011c00ee00c00092002e0000)))) else (if page < 7 then (if page < 6 then (0x19a09d04882367412208d042e6827411a08bad04e8234117b20c904c8227201500900448218108008c9054826411392099048822664122089042e48264112087a904c822410f8c0a604b02381100870034081f40f20418103f81840830207f0388106040fe071030c081fc0f20418103f81e40c30207f03c81c6040fe07d020c081fc0fa0618103f81f40e30207f03e81e6fe17dbf85e6fe171bf8586fe14fbf8536fe141bf84eefe137bf84befe12dbf84a6fe11fbf8476fe119bf8446fc0fe04001fc0f407603700fafc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fbf81ec0ee05ffe07b03b81befa179be85c6fa161be8506fa11fbe8466f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc03e81e80e806c02e00f3f81ec0b603bfe07b03580eff81f40f603bfe07d03d816ff81f40f606bbc85c6f2161bc8506f212d,0xb250af60ac70a980a690a3a09e409b509860957092808f908a308740845081607e707b80789075a072b06fc06cd069e06880672065c06460630061a060405ee05d805c205ac05960580056a0554053e04da0476041203ae03800352033c0326031002fa02e402ce026a020601a2013e011000e200b4008600580042002c00160000) else (0x1620af0548247041620af054f882c415e0adb105782b4123820b105782b7b817c0b005782a814c02eee05f02c015e0aa04700bbbc17e0af055f782bc1560a7b105782ac14f780b005682a814808c0167602f01600ad0550290059d80bc05802b415408c0167602f01600ad0520230059da0ad0528236b41560a5046f682c415a0abbb05782ac117760ad055822ebc15a0ab045dd82bc15a0abb805802a414c0a404400a3a01700b00548298148028e805c02c01520a604400a3a01700b00548290110028e905882a414f520a70528226dc1520a7043d782a414e087b705782a414fc80ac05402941440840124041c20c1050f08304142099e10508264123c20c105082778414209d048f0828413a099c105082741334209d04c8246f014009d04d025011801cdc05e028013a09a04a0073701780a004e826811801cdc05e02741340940460073701780a004e825011801cdd04e825411bba0a104e826eec13a09b045f08364142099d805c028013209604a00636017009904b0250110018d805c0280132094044006364132095044ec8284132097d904c825c12bac09e04c025c12408600b5b826412e087f106882c4123600a0048823811808800868028012208e0460220021a00b0050024411c08c0086802c014009104702200215e091047821f7419a09d046e682b413a08d,0xf690f3a0f0b0edc0ead0e7e0e280dd20da30d740d450cef0c990c430bed0bbe0b8f0b600b310b020ad30aa40a4e09f809a2094c091d08ee08bf08900861080b07db07ac077d074e071f06f006c10692063c05e60590053a04e404b504860457042803d2037c032602f702c802990243021401e5018f013900e3008d005e002f0000)) else (if page < 8 then (0x1f20d90648267e41c20d904cf08364192099f90708364193e20e10688247841a20c9048f883841a20c9e10688334123e20e10688337c41a20cd064f0834419a0c9fd076837419bd80d0066832818808c0267603701a00cd0650230099ba0cd0628237b41ba0cd062e8833418a08ddd068833418bda0cd0658317641920c5044f483641920c5d10648314113b20d106483173418a085022e4831410a045cd064831410b0006082f81780b805802830417c0bc05c02c014004080030417c0bc05c02c00810006082f81780b80500102020c10588106020c10588286020c105c8107041720a1020e082e416204180830417a041c105e82840830106082fc083820bf05081070417e0b1020e082fc172041c105f82f40837e0bb05b82bf0417e0b7057e082fc1760afc105f82ec16ff40be05e02ec1640aa04d7d02f81780bb0590268075f40bc05d82c815409a01d5f82ec13603bbf05d82ac0777e0bd05d80efd817c0b805b82c814c096f605f02e016e0b205300dbd817c0b805b82c812c036bf05b825c06f7e0b905b80de020f106082c7c41820b1054f882c415a091f106082c415b820b105682a7c41620af048f883041620af,0xd9d0d6e0d3f0d100ce10cb20c830c540c250bf60bc70b980b690b130abd0a8e0a5f0a300a0109d209a309740945091608e708b80889083207dc0785072e06fe06ce069e066f0640061005e105b105820553052404f504c604970468043903e3038d0337030802d902aa025401fe01a80179014a011a00eb00bc008d005e002f0000) else (if page < 9 then (0x5880c6b405b5602ba9014d3809e9404b420219d00ecd806e640332e0179500ac7803e3401b1600b89004c3801e020fe07e03e01e00e00404041fc0fc07803801800808083f81f00f007003001010107883841830107c83841830107c83c41830107c83c41c30107e83841830107e83c41830107e83c41c30107e83e41830107e83e41c30107e83e41e30007e83e81e80dc05e01f2020fd0768376000f907b03d01d00b803c4001f20f607a0360170078f907b03d01d00d805c01e3c41dc0ec07403401600708003c41dc0ec06802c00e10007883b81d00d005801c2000f107603a01a00b00384041e20ed058f883b41d20b1f107683a41a3f80f007683a81c80cc0367e83b419a0adf1076833415bfa0f107682b7f41e20ed066c041f20f1074fc83a41920a9f10748324153f20f107482a7e41e20e9064f083781b80d806802800c10007083781b80d80500182000e106f03701a00a00304001c20de06c03401400608083f41c20ddfd06e833413bfa0e106e8277841ba0cd04efe83841ba0cd8083e41c20d9f807003641ac0d404c0163e01b20d606a0320130058,0xcdf0cca0cb50ca00c8b0c760c610c4c0c370c220c0d0bf80be30bce0bb90ba40b8f0b7a0b230acc0a750a450a1509e509b509850955092508f508c50895083e080e07b70760070a06b4065d060605af057f0550052104cb049c046d043e040f03df03b003810352032302cd0276021f01c801980169013a010b00dc00ac00560000) else (0xf307802600e0018f307002600c0018f3067026009c018f30660260098018f30600260080018f305b026006c018f3057026005c018f30560260058018f30540260050018f304c008c031e609e04c0078031e609c04c0070031fc0f303f004ff01e607c009fc03cc0f0013f307801c0027e60e0030004fcc19c04e009f98330098013f30600100027e60ae017004fcc15802c009f982a0050013f304f0078027e609800c004ff81e609003f0043f01e609003e0043e01e609003c0043cc1e00900380043cc1c00900300043cc19c0900270043cc1980900260043cc1800900200043cc17409001d0043cc16c09001b0043cc15c0900170043cc1580900160043cc1500900140043cc12002300879827812001e00879827012001c008798260120018008798240026010c505d82dc08a03b01bf14189c5022404103fa07df903cf981cfc40e3de06fed036f481a7840c3ba05dd902ce881473409b9604bc7023df80fef407b72039,0xb340af80abc0a800a440a0809cc09900954091808e908ad08710842081307e407b507860757072806f906ca069b066c063d060e05d20596055a051e04e204a6046a042e03f203b6037a033e030202d30297025b021f01f001a70191017b01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x3cc1740ae01d00bbf81e60ac03f00b3f01e60ac03e00b3e01e60ac03c00b3cc1e00ac03800b3cc1c00ac03000b3cc19c0ac02700b3cc1980ac02600b3cc1800ac02000b3cc1740ac01d00b3cc16c0ac01b00b3cc15c0ac01700b3f81e60a803f00a3f01e60a803e00a3e01e60a803c00a3cc1e00a803800a3cc1c00a803000a3cc19c0a802700a3cc1980a802600a3cc1800a802000a3cc16c0a801b00a3cc15c0a801700a3cc1580a801600a3f81e607e011fe03cc0f8023f807981e0047e60f0038008fcc1c0060011f9833809c023f30660130047e60c0020008fcc17403a011f982d806c023f305700b8047e60ac016008fcc150028011ff03cc13c07e00f7e03cc13c07c00f7c03cc13c07800f7983c013c07000f79838013c06000f79833813c04e00f79833013c04c00f79830013c04000f7982e813c03a00f7982d813c03600f7982b813c02e00f7982b013c02c00f7982a013c02800f79827804601efc07982700f801cf807982700f001cf307802700e001cf307002700c001cf3067027009c01cf3066027009801cf3060027008001cf3057027005c01cf3056027005801cf3054027005001cf304f027003c01cfe07982600fc018fc07982600f8018f807982600f0018,0xe4a0e0e0dd20d960d5a0d1e0ce20ca60c6a0c2e0bf20bb60b7a0b3e0b020ac60a8a0a4e0a1209d6099a095e092208e608b708880859082a07fb07cc079d076e073f071006e106b206830647060b05cf05930557051b04df04a30467042b03ef03b303770348030c02d002940258021c01e001a40168012c00f000b40078003c0000) else (0xb804e5806c0172c01a00bf006802e3805c00f3803c00f7007801e3802400f7004801e5006801740120058c0271802e600b8c00f6007ed4757e2c703d30685fe07e03cc0fc07cfe07c03cc0fc078fc07c03cc0f8078fe07983c00fc070fc07983c00f8070f807983c00f0070fe07983800fc060fc07983800f8060f807983800f0060f307803800e0060fe07983380fc04efc07983380f804ef807983380f004ef307803380e004ef307003380c004efe07983300fc04cfc07983300f804cf807983300f004cf307803300e004cf307003300c004cf3067033009c04cfc07983000f8040f807983000f0040f307803000e0040f307003000c0040f3067030009c040f30660300098040fe07982e80fc03af307802e80e003af307002e80c003af306702e809c03af306602e809803afe07982d80fc036f807982d80f0036f307802d80e0036f306702d809c036f306602d8098036f305d02d8074036fc07982b80f802ef807982b80f002ef307802b80e002ef307002b80c002ef306702b809c02ef306602b809802ef306002b808002e,0xc800c6e0c4d0c2c0c0e0bed0bcd0bae0b8d0b6e0b4e0b300b1d0b0a0af80ae50ad40abc0aa40a8c0a500a1409d8099c0960092408e808ac0870083407f807bc07800744070806cc06900654061805dc05a00564052804ec04b00474043803fc03c003840348030c02d002940258021c01e001a40168012c00f000b40078003c0000)) else (if page < 13 then (0xda06b015ed035812fd81b40d7bc0da06bee067023f7037819f4819c08fdc0d2067da065012ed03481975808f3808ed812c037740b601bba05b025f702b805eb811c02fdc0ae047b205700bd902b811ee815402b640aa015ea05902ad902a8116e81640ab6c0275c0276c0af4a06501a80b404c025802a8c0c603301580900470037d02080f6080f403bf407a03bf407601d8203d01df902080e6080e403304072029f203901bf203700cf2037014c101c80dfa8057a8096500af501efa015ea039e402bd406798057d019f6037019e50128017280b404b94052025b4052025ac0472808ea807402bd00a8016a806402bd00c80576013,0x7b0078f076e074d072c070b06ea06c906a8068706660652063e061d05fc05db05ba0599057805570536051504f404d304b20491047d0469045503fe03a70386036503440324030302e202c102a0027f025f023f021e020a01f601e301cf01bc01a801950181016e015b013b011a00f900d800b800a5009200710052003100120000) else (if page < 14 then (0x1c20c105f02f01700b00207083781b80d80680306fc0fe04001fc0f406903380fbf81c008003f81f40dc06102f01700a003b01b8082e20fe05b827810007f03d017807c037010007c01df00e004001e40e806803081780b005001c0082fc0fe04001fc0ec071030813c07dcc0d6067031c10dc50268127cc167f60f3f7079fa83cfcc147e60ebf3073f98397cc127e60dbf306bf98357901a80cc0640314109c80d40640314108044fd06082f70417a09dc105e82b7f417a0bbbd05d8276f41760adc105e82efe41820b9c105c8267041720a9f905c82dee416e099b905b82a7041720b7f405e02e01640a404a528256f412b72095b9052de82e6b414a085a90528216b41520a59d04a82166412a0859d04c8256ac11a08b8f046822e9c11e08797044821f1414a085a50468216941120858b043c58217a81940abf40ea055fa075032f903a8157c81d40cbf40f2075,0xa790a2309da097608d2082d0796072506e906c606b1069c06870672065d06480633061e060905f405df05ca05810538051604f404d204b0048e046c044a0428040603e403c203a0037e035c031302fe02e902d402bf02aa0288026602440222020001de01bc019a017801560134011200f000db00c600a500840063004200210000) else (0x7883841820be05e02c0133d80cc05e02c015a0a404e024010802cd8060827413208800c4e80f403e01e00ec05401a8802400a002000e804401c00b0045f81fc08003f81f40f207203701980c805e02a00f80440128c00e006e02000c8050022007b0038010006102f013c09202000cfc02000f207603a01840bc05802800e0041dc0be05802bc14c08e8003c81d80c205e02c014006e01f00cc001820be05e02dc140040c105f02f0170081018e802c0140091046022300150068024810407c03c01c00c005202600f8066400c205e02e0160092030014808002200cfe07803bc1d40e606747809e03e010007c034016be02000fa07402d80f007601d9e04e017007c03c01b808003e01d00d006401d1804c016004001900b0023841820be05b82c006ff80e004001f40f407403081700b005001e00830416e04101bff038010007f03d01d80e206102f017009e0208f01780b603e01d808003e016b002000c205c027813404001fa301980ac048023801a020ec06e03041760ad04e823007602c00e7603701780bb05802b413a08c01d80b0039d80c105682a411802ce283341935e0a2049024411e084f406082ec16e0a404a5f81fc07f03e81d80bc04101f00ee000f907b03d01920b803c4001f40c205e02800f004001d00a0032f00f807602000f807402c0140064780bc03e010007c034016b802000e206e03401400616004001840bc05c0280083601820b804e82641100188003841820be05d82e013a040e106082f81760b805782a4081e20c905c02b41520880147082e013a09904b022003100070830417c0bb05c02640811c01e008003a01a00a00330417009d04c82581100188003f41f40f407602ec0f90007e83e81e80dc05d81f2dc14009d04c82581100189600f006002d01500900190007f03d01d80c205e02c014007c020bc01e40ec07403881600717e03f81e80ec06e02f00fac007903881840bc0580280082c008003081780b00500105c010007103701b009e04d0185d02000f404101f00f0076030010006802b1d05d02000f404101f00f0076030010006bf810007f03d01b80bc04101f00f00700300105102481140860424bc1f80ac04001f40f406c01e00c005a02a,0x194718f11874182b17d4176316a4164015cf154514fc147f142813df139612f21268121f11c8116410cd1076102d0f960f670ed00e6c0e080dbe0d330ca90c600c3d0bf40bab0b3a0ae30a6609f709a0094908f2089c083807d5077f072906c5066e061805c1056a051404bd044003e90392032e02d7027301e9015e00c7008b0000)))) else (if page < 18 then (if page < 16 then (0x5ce2d3da82c0da62bfda42bed7c2aad54043021000c004fc04001f40f407403881b80a003c0168046fc08003f81f40dc05e01d80defc08003f81e80ec04f01f47013805c01e00ec04001f00e8053e01e60b602080e63c09e02f00f806e02000f8068033f00f304c01840b20498c0260092038010006402c014f305f02e016e0a004e826410fe60c80245b027813005e02c00f806e026010007c03200ef307683301820b1055822ad815009803c813c07c03801b80c005202000f80680320088f02780fe04f01f008003e01a008fe03cc1c00bc0500274134099f304f027013608afe04f02000fe076038813c07c02000f8068023c20cd058028013a091046021c0216004001fc0fa061027808003a011f305f02f017609e04e00eb8010007f03b01c40c205802780f8041c20cd05e028013a09a04880728207f03e81e80f206101f00f00700378003841bc0cd05002741230007c83cc1e00e10640266c00e004001fc0e206102c013c0410107c83cc1e20d805bfc83cc1d00d805bfe02000fe07d03a01c40d804f01e00ec03fe60e106403141780ba050027813a09400e5f010007f03e81e40e204d01e00eff41e60ec06e02f2f00f804001e40ec07103280e2e016e0af0548290122088bf02000fe07d037017807c03bbf02000fe07d038813c07c03b00ff202d015804401d00a8048014006bc04701f00dc04001f00f207603901800b405601e00e004001d00d00500254004001c408203e01e00e00400118003e41e60d8060df00fe07d03d01e40b803c8003841820be05e02c013340038818408203e01e00a4041e60b805b82bc12c036f305e02ec15e09a01d7e83cc1e20dc05d81f3b81760b0057829811df00f307003641911804c016008203800e8064011fc0fc07803841bc0dc06803001411802a812407001900b00225006502480e00520260044b80dc03e017808c01d700b005482981480888003f01c20de06d03601a80d00665d01e809e03e01d80dc03e01d00cf703041760af05682a811d0006102f01600a003e010007c03400e,0x1773175b1743172b171316fb16bc163215ce1577150614ca1459141013ac134913271290123a117c110b10a8106c0fd50f650ef40e9e0e210dbe0d400ce90c920c210bd70b9b0b110a870a1609da0976092008bc084b07dc06e90678063b05e4058d052904e00497044e040503c9036502f5029e024701fd01b4014300d3007d0000) else (if page < 17 then (0x6362fc82d806d8d0bee0b601b6362fc82b805d8d0bee0ae0175fa2e882b00597e0b9e0ac0165f82e782a0051978c6a0c002065c3198300081978c6a0ba01d65c31982e8075748b4e0a204f008803d748b520a20115d02d38288045738b4a0a201170237683800c1bb0d820da06b01680adb70d620d606a01580a9b68d5e0d606a01580a9b60d860d602b6b0343833809dab8d320ce0275a82bf82700396a0afe09800c5a62be8260031cb8e060e607201980c9cb0e2e0e603371637683900c9c10db60da02d70236c83680b5b68d620d402a6c234c83500a9ab8d0a0cc0265802aa824812001200857e2aa8248025cb41e00ea03801abab1cb41d406ae5e0ea0355540450210014004aa808a043002800ddac1f0078e28338081c50670303880bae200eb880b6e200dbb583f80fddac1f807ce086ddd60689d5c687d1065fd0c65dd0865bcbc637cb8635cb4633c6c5fbc685f9c645f7bf45d3bf05d1bec5cf,0xafb0ac90a970a650a330a0109cf099d096b0939090708d508890857082507f307c10775072906dd06ab06790647061505e305b105650533050104cf049d046b0439040703bb0389034a031802f302b402750250022d020a01f401de01c801b2018d0168015001380120010800f000d800c000a80090007800600048003000180000) else (0xe805c02dc1600a905002641100378f02780fe04f01f00bc04001f00d7f027810007f03b013c07c02f010007c035a00cd05c02dc1600a90510280132092048e682b4144092046821ae016e0b00548290132087ee05f02bc15a0a9051024811c084f106682c015a0a904ed54042013c03e00f0024a015006801800a404c008b805802a414808f043f982941320910450226ec14009d04a024411601cfd07c83cc1c00cd06082ec0f97e08f03f816e08003f81c409e03e01b808003e01af305f02f01700b70548264115e60c504e026012bb80cd05e0274134085f305402400e2041018c001fa0f307002ec13807cf306282b01500a5f305e02e0152099042d001800bb04001040760208f013c082037010007c034019f304e026012a084f305f02e016e09e04c00dbcc18a0be05c027811404c02280d803dfc0f305f02e013c09803f00dbcc1b00c105c02d813c09d04cde01f008003f81f40f204901c00dfcc1d20d805e02e01520a004e8266f00f804001e40ec07402480e2500a802480e00600290130092820b704001fc0f404f01f00dc04001f00d7982b813c07f02080fe800c004001fc08203c01b8083cc1e00be05c02bc15207001b7982f81700af05602a406c02cb0038010007f030816009e0490107c83cc1e20d805c75036819c0cb04573035819c0c8063f203501980c805a02b0150044012e406a033019004401200500180094b03901a80cc06401151c0e406a0330190045c80b405602a008802400a00300129607202d01580a8012a381c80b405602a004aba07202d01580a8012e403a01b00d006502200f00700320120052f20e403a01b00d006502200925a0e403a01b00d00650220092920da03d01780b805b025006afa0da03d01780b805b025006ac20da03d01780b805b025006afe0da03d01780b805b025006a3e0da03d01780b805b025006a320da03d01780b805b025006a920d603b01780b0057023005afe0d603b01780b0057023005a320d403a01700b00550220052fa07401e00e006402400a5040e803c01c00c8048014,0x178c171c16ab16211597154e14f81488143f13f3139c1353130a12b4125111ac1149110d10c4107b10240fe80f9f0f480ee40ea80e520dd50d720d0f0c9e0c2e0bca0b660adb0a920a2e09cb096808f708bb087f084307d40765071b06d10662061805ce058404fa0496043203ce036a030602a2023e01da0176011200ae00570000))) else (if page < 19 then (0x17004001c40dc06b02680c00232c03600f006002d01500323809c02680f004001d00d0053601920c105c02a413a09988030417009d04d026412c09001800800300110075c010007103701a009a030be02000fa07403601700797e04001fc0f407103380f806f7808e03e013808003c81d80e405a02b00f0070022010007403401200500180092c038819407803001680aa3803c016808003a01a002f1023c05e020807c034019e405a02b0088032015009002800dc406682e014409d04c8250122084bc04e82681320910466e02f013a0990488233901800ba05a02b015009801c0097602f015a0a904882300592e03700f806002f011d7e0490240024010bf02000fe07d037017807601ff307003341820bb03e01e00c12808c02a013003801800a404c02000c80580237e08f02ec13c08003f81b80bc03e01d807c02c00ef305f02f01760aa01d71025c0ae04001fc0f406e01800bc04001f00771010007f03e81c407c03001780b65c0ae03700dc06002f014807c01d920a90510248114089c104e826813208cae04801b80a003e01b80c005e029010006402200e8c03e41ec0e805c02600f007501c0080032016f804001e40ec071037012407803801800b40540110066ec357d54042013c05e00f00270033417c0b80570278138060020007fc41820be05e02e01400409e04c01780b003e010007c0320160070022bf0440124090042013c092030016808002400e0027803901a80d20660320120050022be04b017c0bc05d82c810007d03a01b007803a01800b4019fc0f207203881b80d006402f01500a003e01d80c0044012bf83e015008003c81d80e203801800a404d580a804001fc0fa07203880ec06e03001700b4052022010807c03a012007802af808003e81d00e206b01e00eeb815006801f00ec07003001780b40520260077883341780ad0550244059a00cd0580288140099049024411c0109b047813c07f03d80f8070037019009803e01a00b003a200900278124060029010004401d4e06701b80da06602d01580a004f0260120044012007002800c004ae03d00f807803b01800bc05402600d003ab813c07f02780f806002f015008003e01a8003f41f40f906682ec0f97e05b82000fe07a01f00dc03e017007cf01fc0f4076038817807c02000f806801d0007f03d01d80bc03e010007c034016bf02dc0fe07a03700f806e01f00d805e580ac03901c40d406601e00c005a02a01100480140060024b015803c01800b4054011002f903901a80d2049011004801400600256024009203c01800b4054024010004401c00c880240092030010004401c00cf305e02e0148094,0x1e151db11d5a1cf61ca01bfb1ba41b4d1ae919e91992193b18e41875180417bb1772170316ad1663162415c0155d14c5142013d7133f12ce125d121411d81134109c0feb0fd30f870f0a0eb40e2a0d830d140c550b980b0d0a0e09aa091308bd0840078e071d064405ba053004d9045b03d1035402d6021701b3013700a0003c0000) else (if page < 20 then (0x3c41d80e807083401820b0f3076037018209e03e007bcc1e20ec074034019c0c105802bbf41e60ec06e03040f9e60cc06403141820b803e0132e803cc13c01ee283cc1820b805b829812d0007c83cc1920c103c58419c08003f81b80ce05e028013c07c00eaa814e08f033811408403701780a004f01f008003e004f307803b41980acfd07983701980bc05d82b00f90007f03e81e80f206102f017007802000cf030bf03cc10007f03e81900bc04f01d807f5783f81e607f03e81b80c806102a012408a03e01b808804001f0095f81fc08003f81f40e406e03201780a803e01b8088025cb8db46af0e283cc0fe077024f983301900c506082e014804c01d7141820bb01dc001fa0f307003041390007c83cc1c00c104c01e2e014009904a022010006102f014007c02000f806a000f9079838017009803c5d02be83cc13801cf804c02000f207603a016007002000c8058029c0c1fc0f304f02000fe0790388178076037019008003e01a00b4001fc0f405701f00dc04001f00d005b8283cf8183f01e609e04001fc0fa07102f0170076037010007c034019e0611d07e03cc10007f03e81c40b803c01d80df8185f01f80f304001fc0fa071033017007803b8083cc1c00c103e01e00c17f04c02000f207603080dc04001f00cc041e60c104f01f00f001efe05b827810007f03e8184076037010007c03bfc08003f81f40f206101d80dc04001f00ecb815c04f01f00c005e02a0134001f20f307803041512805400dc06002f01680a40110007c83cc1e00b80545ce07f03cc0fddac2020c103e01e2e704041e60c103e01e2e703f01e607ce046af079dc0100071037013c09a030016f983801ba0cc04e6700f405bc10d5e11e07981780a803e01b807c03a01b00747013805c01e007c03a0140064001fa0f307602f38a0c105b80df880c105ffc03681ac0d405701e005dc4019d7c0095f010007f03e81c40ca03ba0030010004101f00ec070030ae03701b007c03c01b80c005e02d01500a6000fe07d03b01c40dc05002680f8076030e406a03301900b405401b808803e0179402a00e206501c00c0052026f307001a80cc0640306ec34c83681ac0d4,0x18c2186c181617a6175d16fa16c816711627159c14e814ac144913bf1332125711a5113f10cf109f10550ffe0f5a0f030ec40e2d0d5f0ce20cca0bfc0b620ac80a7109f3099c0905087b081707cd0769071f06ed06ae06620630060b05a7056b054904af044b040e03de03bb0365034f033702e0027c01f2016800ec0088003f0000) else (0x4041fc0f3070830417c09e04c02400fc04f024810406002000f806402200efe079831418209e03f013c09a04502080c005a01ae283f81e60e1060827813809803f013c083fc0f306082500fc041018f141fc0f306f030413c09903f018009e041e283cc1820be05d82781390007983841bc0c505e02e014009d04c8182000e106f033418a0bc0500274128060e203f81e60ce04f01fb8810107983841700a004e826412801ce203cc1b80b8050027413209400e75638183cff81e60ce04f01f80c3d58d320f306281840b405902481178a160079833817806102f014009a01f00eff03cc17809a03f010407e01ffe079830417207e00f805e3c0fe079830413c07e02f010404001a0077f03cc1980c5060827410807e02d011403e017aa811004802100a0049018008003a0110070012fc03f81e60cd04e81f8082031008c7813c05e02080dc04001f00c803bf01e60e006e8333cc19c0ae048007c01fe60c1048c001e60e006082600f0060f3076836018a0bc05c02b414009c04682200bc03e01d808003e01df907983a01b00c1e060f307801c00c9e609e04e0184082021c640ae0176c006a0153f01e609c02080f78a0f306082f816e0ae0545e01d80dc03e01d00c8033f81e60df067027bf01f00f306602700f005dbc05802b41540a40467e03cc1ba0cc04e47013805c01e007c03a0190067983b418a0a80528237e01e60e906402a3e41e60e10608267f81e60ce05702780be02e8f02780bc03e01d808003e01d0077c83cc1c20d8060c001f20f30788304152078fd079838419a0c1ae05401a007c03b01c00dc06002f01680a401dfc0f3077833815dfc0fc079826010204100c46013005801b808003e01900450415009803401600700300148080032008d5e0f303f817c0a804f,0x1463137012cc124111eb11601109107e10000fb60f380ec70ea20e590de60d5b0cf80ca20c170b800ae60a730a0209c6097d095b0904082c07f007b107680743071e06e2068b063605fa05a4055b051f04bb0472043603fa03a4033302f702a0026401cd0191013b00d7004c0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1334 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<6450 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank) i else 0x24008000200000002400000004101000040000000000082020001000182024000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6451 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6451 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6451 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6451 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6451 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6451 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6451 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6451 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6451 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6451 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6451 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6451 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6451 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6451 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6451 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6451 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6451 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6451 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<6451 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<6451 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 54, refAt (1280+i.val)<6451 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1334) : refAt i<6451 ∧ rawSeed i=rootMask (refAt i) := by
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
    · by_cases he15_18 : i<1152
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
      · by_cases he18_19 : i<1216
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<6451, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1334) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6451, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1334
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3cb8458820ba064f04ef0193c147c064f04930193c084c064f021f0193c088c064f00590193c2904064f046b0193c1e740aad02f9836780be60db602f9836c80be60dba02f9836b80be60dca02f9820e80be6069e02f981ec80be6128e02f9845880be605f2032783a180c9e06d60327821280c9e06b6032781ac80c9e09e6032782c180c9e0b1a032782bf80c9e132a032780fc80c9e051a09e68081c1b7c020706d70081c129c020706a30081c1b54020706af0081c1acc0207082b0081c1b3c0207082d0081c036c020700e70081c03b4020700f30081c11fc020706dd0081c1b94020701030193c171c064f055f0193c15d4064f05870193c1074064f034f0193c251c064f03590193c0be414410103836f8040e0dae010382538040e0d460103836a8040e08d2010383578040e0d66010384158040e0d9e010384168040e01ce010380768040e01e60103823f8040e144a0103819d8040e02060327840480c9e101e0327840a80c9e1032032784d380c9e0a0a0327822b80c9e07e6032781e580c9e08260327820880c9e064e053781eb814de07b20537821a814de069e05378504814de06e2053785108154a0a0b04a70282c12940a0b05b50282c056414650103836f8040e0dae010382538040e0daa010384168040e01b6010380738040e01da010380798040e1056010380948040e025e0103823f8040e094a0103808c8040e144a010383718040e0dba010383708040e0dca010384018040e13ea010381088040e0056010382668040e09ce0103808181416076a0505822b814160ebe05058270814160a96050582c48141609fe050582da8141611e60505843281416116e050580ad8141611d6050583fd8141614820505841d8141600fe050583b981fd20207047f0081c040c079504e783728139e10ea04e7829d8139e09aa04e784318139e0ff209908266c1b94099b05390266c134c099b08730266c2644099b086303fc4040e01b6010380768040e01e6010380908040e0252010380978040e08fe010381068040e0b120103827f8040e0752010381d38040e0b2a010382d08040e008e010385208040e0c2e0103803f8040e020e0103802d8040e020604cd82308133608ee07888106c0fcc041b07270106c0f64082101198512804660dae0119836f804660b8a01198410804660bbe01198529804660b9a0119852a80466134e0119840c80466102a011984078046610120119852d80466094e011984168046610560119851d80466099a011985318046614ce0119819d804660232020d80798083601da020d8073808361486020d8532808360ba6020d82b3808360afa020d8357808360d46020d822b808360daa020d81f9808360e4e020d81ec8104202330537008cc2084023305df008cc2954023309af008cc200402330807008cc203402330813008cc176c023306d7008cc0b9c02330841008cc0824023305cd008cc298c02330a67008cc141402330a3b008cc133402330091008cc00ac023304a7008cc1294023304e7008cc1b74023306e5008cc1544023309a7008cc206402330815008cc203c02330809008cc200c02330865008cc1fec0233083b008cc0464041b06a30106c08340b330a4902ccc01f40b33000102ccc16ec0b33074102ccc1f840b33000702ccc07240075000180e18000602b60001801d80006007a00018000816660026059983fa816660d1e08328106c299c041b06a30106c14dc041b08210106c177c041b0a550106c26bc041b08010106c201c041b080d0106c204c041b05db0106c1b5c041b02e70106c2104041b02090106c1b3c041b033b0106c1414041b0a3b0106c1334041b00910106c00ac041b04a70106c1294041b04e70106c1b74041b06e50106c1544041b09a70106c2064041b08150106c203c041b08090106c200c041b08650106c1fec041b083b0106c11bc041b020d02ccc01f40b33059902d1c16ec0b4701c302d1c056c0b47003b02d1c00f40b47000102d1c004c0b4707f502d1c1a3c106505998238816660e8205998204816660fc2059981968166608ca09028173c129c05cf04a50173c053c05cf01570173c1f8405cf074102dd408360a6e020d83678083608de020d8526808360d46020d8357808360a0a020d851d80836099a020d804880836094e020d8252808361042020d82ef8083614aa020d84d7808361002020d840380836101a020d8409808360bb6020d836d808360db2020d836b808361482020d803c808360b32020d8464808360092020d81d2808360b46020d803380836108a020d85238083610b2020d83a0808361082020d80a781f82023305cd008cc298c02330a67008cc1b3c0233033b008cc11c402330505008cc18dc02330537008cc28ec023304cd008cc02440233002b008cc129c023304a5008cc2084023305df008cc2954023309af008cc200402330807008cc203402330813008cc176c023306e9008cc1b9c023306d7008cc2974023305bb008cc1bbc023301c3008cc055c023307e1008cc210402330209008cc0464041b046f0106c2934041b03310106c0cbc041b04650106c102c041b003d0106c1764041b013b0106c01f4041b06430106c04e4041b00790106c128c041b02e70106c292c041b073902eb404660a6e01198410804660bbe0119852a80466135e0119840080466100e01198406804661026011982ed804660dae011980ab80466108201198104804661476011982668046603860119828280466012201198015804660232020d8534808361492020d8480808360afa020d803e808360d4a020d801d80836000a05668104c1b6c041306d90104c0824041b020d03edc211410b101198282804660c6e0119851d80466099a01198048804660d6e0119835f804660d86011982cc804660ace011982eb80466023207db800281f6a14bb05cd052ec298c14bb0a67052ec1b3c14bb033b052ec141414bb0537052ec28ec14bb04cd052ec024414bb002b052ec129c14bb0741052ec297414d707e10535c0ed414d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x99101e5c269c079707f901e5c20640797086301e5c20540797080101e5c203c079703cb029bc123c0a6f01e7029bc173c0a6f041f051a40f2e092603cb810980f2e043e03cb811180f2e00b203cb852080f2e08d603cb83ce821f2064f02050193c036c064f00e70193c03b4064f01250193c0484064f01310193c04a4064f012f0193c11fc064f032701e5c10740797034f01e5c0d4c079702f901e5c0f640797047701e5c14840797056901e5c13c4079708b101e5c00ac0797034501e5c15e40797056b01e5c079c0fbd032780e680c9e0a3e032782aa80c9e09de0327826680c9e00560327840480c9e101e0327840a80c9e1032032784d380c9e14aa032782ef80c9e064e03cb824780f2e03ce) (ReplayFast.packedGroup 2 0x207082d0081c036c020700ed0081c03cc0207082b0081c04c4020701290081c04bc020704a70081c0464020706d70081c1b7c020706e50081c1acc020706af0081c11a4020706a30081c1b54020701030193c0814064f01cd0193c0c9c0797053101e5c13840797054b01e5c1624079704ff01e5c15840797050501e5c00ac0797))))
def a0 : List (Nat × Nat) := [(0,0x5540880314120084027813408a030010006402200e), (129,0xe283f81e60ce066027813a09804a813c062011), (140,0xfe079833813c07e), (260,0xe046c3079817c09e01f), (262,0x8003c41c20de06483141700ad05482800c0028), (371,0x1c507f03cc0fc055), (380,0x1e60f1066032418a0c105c02c015a0a9052027413008003f81840bc03c01700b0050020), (614,0x2fc03cc150028), (627,0x2fc03cc15802c), (642,0xe061c507983c0198070)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x115825c804560752011581a280e5201b30a3b006cc12ec01b306c1006cc11fc01b3057d006cc0364022b04b5008ac0bcc022b041d008ac1c9c022b0351008ac12dc022b0345008ac0354097100d9851d80366097600d9837280366096600d9836e80366095600d984ac803660ff600d9843280366100600d9840480366101e00d9840a80366103200d984d3803660ace00d9825880366042200d9836080366024200d9809880366025e00d9823f80366093a00d980708036601b20115825b80456097201158366804560aa2011581d4804560f3a011583bf8045608d60115818880456098a0115838180456037e0115823180456022a026d8155809b6055a026d8135809b604da031d814780c76052208aa808ac0ae4022b02cb008ac01e4022b074d008ac1c34022b0031008ac076c11450101837280406147601018259804060dba010182558040612b2010183fd8040610ca010184018040610120101840780406102a0101840c804060dde010183f080406094e010182528040602ae0101836080406024a01018090804060262010180948040608fe010184e4804060db60101836c804060dae010184cc8040607aa01018263804060afa0101813780406055601018160804060586010181678040601fa0101825a8040601c20101806c80406096e0101825c804060aa2010184ed804060c2e010182b680406009e0101842d80406108e010180338040605220114807ec127c01fb046d007ec11e401fb02f3007ec107401fb034f007ec0d4401fb06b3007ec11dc01fb0101007ec03f4063b061d018ec11ac063b027b018ec123c063903d5836080f56024a03d5809080f56026203d5809780f5608fe03d5851d80f560dda03d5837380f5601de03d5846d80f5601ba03d5807480f5605e603d5825c80f56096e03d5836680f560d4a03d582a880f560d6a03d581a780f5608d203d5834f80f56083e03d5825780f56099203d5803080f5604de03d584bd80f56056e02aa8081c20ac0207082d0081c0484020701310081c04a40207012f0081c11fc02070a3b0081c129c020704a50081c0464020706e90081c1b9c020706e30081c1b740207049d0081c1b84020706e50081c040c07ab04b301eac12ac07ab04b101eac256407ab04c101eac12b407ab021101eac1fec07ab06ef01eac056407ab015701eac219407ab07e101eac200c07ab03cf01eac202407ab080f01eac205407ab081901eac269c07ab056701eac166407ab06bf01eac0f540ad7099902b5c011c0ad705a102b5c1d7c0ad704c702b5c07040ad700dd02b5c03a40ad7056b02cac12e40b2b04b702cac119c0b2b055102cac23cc0b2b059502d1c0ed40b4707390264416860d7e05a1823c81686147605a18256816860afa05a1820e8168604de05a18155816860ada05a1815a81686058205a1830d8168600b605a1807e8168608c205a1823b80d4207ab082b01eac1afc07ab047901eac11fc07ab0a3b01eac20b407ab04a701eac12ec07ab03ad01eac233407ab0a0901eac12e407ab03b501eac035407ab00dd01eac12dc07ab04c701eac1c9c07ab041d01eac0f5408690599851d81666095a05998258816660242059980988166602520599825a8166611b6059980708166601b20599826381666096e0599825c816660aa2059982be816660b2a0599825d816660d6e03ac82cac26640b2b004702cac185c0b2b026f02b6415f61476057d8264815f608a609f082b6c0aac0adb02c1007f415460d9a0551851d81546097a055181d38154606ae094e8277c180c09df08d10277c020412f503ad851d80eb6097603ad81d4823320207082b0081c20b4020701210081c04c40207012f0081c129c020704a50081c04640207049d0081c03cc020700ed0081c039c020700db0081c15f40207010301d6c237c075b057f01d6c2024075b080f01d6c2054075b081901d6c269c075b050501d6c0eb409df051f0277c14e409df04d30277c155409df055b0277c13bc0aa3002b02a8c070c0aa3015902a8c055c0aa3056702a8c15ac0aa3055702a8c0ea4119903ad807680eb601ce03ad846f80eb60afe03ad840480eb6101e03ad840a80eb6103203ad84d380eb614aa03ad82ef80eb601b603ad809080eb60dda03ad837380eb60aa203ad835a80eb60da203ad836280eb60d9a03ad81d6815b6103e056d82b6816560a42059582b48165609e20595828581656116a0595814681e120aff04cd02bfc139c0aff06cd02bfc1a941201057d8416815f601da057d8415815f60242057d8098815f6025e057d8253815f6094a057d808c815f6093a057d835b815f60d7e057d82ab815f60a3e057d829c815f609a6057d82ad815f609de057d8266815f60056057d80e1815f602b2057d80ab815f61012057d82b5815f6101e057d82b3815f6102a057d84d3820620207082b0081c20b4020700f30081c03b4020700e70081c1b3c0207010302bec0c9c0afb00db02bec04840afb013102bec04bc0afb04a702bec12940afb011902bec12740afb090102bec15440afb051f02bec14e40afb04d302bec15540afb055b02bec13bc0afb04cd02bec00ac0afb01c302bec05640afb015702bec20240afb080f02bec20540afb081902bec269c0afb056702bec15ac0afb055702bec0ea41199056b8108815ae1482056b80da815ae0572056b80d7815ae035a056b8155815ae0306056b80c0815ae0cee056b8139822aa0acf06e302b3c1b840acf06df02b3c09540acf025302b3c20d410990551836f815460dae0551834a815460daa0551806d8154601ce0551809081546026205518097815460dc605518370815460d4a05518290815460ae2055182b48154609e205518273815460422055180158154602b20551840481546101e0551840a815461032055184d38154607960551829b81546148205518137815460572055181558154604aa0551812981546106a084c829bc22d40a6f03a902b540f2e0af203cb8229827c2064f05610193c15dc064f06bf0193c1a941201) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6ef0080c269c020306cd0080c1a94020307f90080c1f84020308190080c2354020303270080c218c020302f30080c20540203069f0080c20040203034f0080c1e240203077d0080c145c020308070080c0f5c020303470080c1c0c020303590080c28840203069b0080c23cc020307830080c0ecc02030a370435403660d8200d9851d80366094e00d98252803660dda00d98374803660dba00d9837280366096600d9825580366096200d984ac80366098200d98108803660ff600d983778036602b200d980ab8036602b600d98432803660fc200d9840180366079e00d9840480366101e00d9840a80366103200d984d3803660ace00d9808080366097600d9806c80456098e0115846d8045601ba) (ReplayFast.packedGroup 2 0x203082d0080c04640203082b0080c040c020300d90080c036c020300e70080c03b4020300f30080c1b04020301210080c04bc0203047f0080c28ec020304a70080c1b8c020306dd0080c1b84020306e50080c14c40203075f0080c13840203054b0080c16d4020305050080c1624020305610080c15dc020302110080c26440203))))
def a1 : List (Nat × Nat) := [(108,0xe283f81e60cc060827813207f0278104062010), (126,0x5e026c0f106482e016c0b0054826410007903b00f8070037), (128,0x1c507f03cc1e00ce066027809e031), (129,0x1c507f03cc19c0cc04f026009e031), (470,0x7983041700af04f026006c010), (485,0x3cc1e20c906082b00f002c), (631,0x27009e04d02080f006e02000f8074034019), (667,0x7983041700af05602a406c02c), (680,0x1e60c105782b4074010), (691,0xe060f303f81bc0c804f), (694,0x7f02d810007f03b01b80bc03e01c00dc064016), (702,0x1e60f106483040f0010), (703,0x17e01e60c105c0250058028)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7fc8080c27240203081d0080c1b6c020306d90080c1b5c0203085d0080c210c02030649042340326023a00c9836180326075e00c9835f803260d6e00c98240803260d5600c9851d803260dda00c983758032601920101825d804060aae010182cb804060386010180028040605be0101801d8040602760101803e804060272010183ec804060c7601018237804060742058e8064c0844019306c30064c1afc01930a3b0064c29040193007d0064c0324020302df0080c1324020305630080c070c02030005001d40326148200c9803f80326028200c9802380326023a00c98361803260d8200c9835f80326090200c9851d80326024200c9809c80326099200c982b1803260c4600c980028016a00a300d90028c20ac00a30a3b0028c20b400a301190028c1b9400a305450028c136c00a3052b0028c130400a309910028c084400a3002b0028c024400a307f90028c218c00a308010028c201c00a3080d0028c204c00a3083f0028c269c00a30a550028c177c00a301010028c13e400a300510064c1adc019306c30064c16440193082f0064c0b7c02410051827c801460c6e0051829580146147600518260801460122005180158014604220051808e80146094e0051808180146019200518520801460242005180a08014600a2010d809c804360c8609f68064c13e4019306370064c14ac01930a3b0064c1304019300910064c00ac019302110064c0474019305910064c0454019303a90064c0e94019305830064c166c019302570064c18ec019307050064c04e4019301410064c051c019307d90064c043401910121831b80486023a012184cc80486008e012185208048604de012180a080486020e0121807f804860c320138808ac23340b210051831b801460a8a005183728014609b6005184c8801460ff2005184318014610020051840380146101a0051840980146107e005184d38014614aa005182ef801460a560051851d801460982005180488014600560051810880146023a005182db8014613e20051822a8014608a6005184d6801460b66005182da801460c86005180e68014602720051809d801460282005181138014600760051803c8014600a207c08081c1ba4020706e70081c128c020702d90081c0b7c020709f70081c1ce40b6d0101841580406105a0101825380406094a01018374804060dce01018360804060202010380818045609460115816f804560e7205b68081c20ac0207082d0081c14ac0207011d0081c28ec020704c10081c024402070103008ac0484022b04a5008ac129c022b0101008ac0454031703cf00c5c1b040317046d00c5c0844031706dd00c5c1b940317013900c5c19040317063b00c5c26840317051100c5c166c0317057100c5c1a7c0317033500c5c24040317012900c5c11bc0317032300c5c1f640317070300c5c088c031702ed00c5c0c6c0317048f00c5c0fec031705b300c5c07340e1901298376804a60dd601298198804a606c2039e8090c1b040243046d0090c28ec024304c10090c14ac0243002b0090c0844024306ed0090c1bac0243013b0090c0504024301470090c1f64024300790090c11bc0243046b0090c25dc024305110090c284c0243059b0090c1e6c0243039f0090c160c0243047b0090c095c01910115831a804560c72011582ad804560b6e011581ff80456083e0a348081c1514020706e50081c136c020709910081c1fe4020708630081c2004020708070081c2034020708130081c20fc020709a70081c2954020705df0081c28ec020704c10081c02440207011d0081c120c020706d10081c1b14020706cd0081c1b3c0207081f0081c166c020705710081c1444020702d90081c0a34020700170081c0184020707070081c1c240e4101018360804060a8a010183728040609b6010184c8804060ff2010184318040610020101840380406101a0101840980406107e010184d3804060a560101851d804060982010180488040600560101810880406023a01018376804060dce0101836b804060dbe010183f0804060daa010184fb8040602a201018350804060d2a0101816c804060ace0101835a8040613ba010184ab804060d9e0101815c8040614260510806cc20ac01b3082d006cc129c01b30119006cc1bb401b306e7006cc1b5c01b306df006cc040c01b306c1006cc0364020300e70080c0404022b07e1008ac1b54022b06ef008ac1a84022b0695008ac15c4022b06cd035a40406020201158416804560232011584158045602060115806c8045601b6011580738045601da0115836080456024201158098804560252011580978045608fe0115818e80456022a018b81088062e0a3e018b82908062e05e60726808ac129c022b04a5008ac0564022b082b008ac0464022b011500c5c147c0317018b02aa404560d820115817980456022a03518393815a2063b055b018ec15c4063b02f303934062e0056018b84158062e0d82018b82368062e094e018b82528062e0232018b824e8062e0386018b80ac8062e02ae018b808a8062e0a72018b82698062e099a018b82a98062e1012018b83668062e101e018b840a8062e1032018b84d38062e0ace018b80c580c761332031d818e80d46064e0351803c80d4604da0351823580d460e3e05088193c06d4064f02b90193c06bc064f01ad0193c0aac064f01830193c0604064f06770193c19741155031d826680c761012031d840780c76102a031d840c80c760386031d801580c760d82031d851d80c7608c2031d81ec80c76118e031d828480c760032031d813680c7600fa003e80c5c20ac031706c100c5c12940317055700c5c0ea40317079d00c5c1dfc0317046b00c5c157c0317007900c5c06d40317022300c5c06bc0317018b0397409b60056026d84e4809b6133e07d8808ac1b04022b041d008ac0bcc022b0351008ac1c9c022b0345008ac139c022b03cb008ac14dc022b0809008ac09bc022b080f008ac2054022b0819008ac269c022b0567008ac0aac022b02c1008ac0b3c01f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x10782768041e095a0107827a8041e0a02010784c88041e0206010780e18041e05be010781378041e109e010784328041e1006010784048041e101e0107840a8041e1032010784d38041e10b6010782b38041e108e010781558041e030201078164806ba01ff0211007fc047401ff06c3007fc1b0401ff06b7007fc120401ff04a7007fc129401ff0157007fc040401ff081b007fc205c01ff0811007fc202c01ff0805007fc1bbc01ff07e1007fc0f3c01ff015b007fc28ec01ff064b007fc040c01ff00c9007fc13d401ff0501007fc013c01ff0273007fc0b7c01ff0079007fc050401ff0107007fc04e401ff0619007f4040e0dba010383728040e0056010384778040e09660103841e8040e10ce) (ReplayFast.packedGroup 2 0x10781088041e105a0107808e8041e1056010783618041e0d820107835b8041e094e010782528041e02ae010780808041e10360107840b8041e1022010784058041e100a010783778041e0fc2010781e78041e02b6010780ac8041e1476010784e48041e0db60107836c8041e0dae010783728041e099e))))
def a2 : List (Nat × Nat) := [(40,0xe283f81e60ce066027809e04c), (100,0x38a0f306082e413c07f0278134082030010007c03200e), (108,0xe283f81e60ce066027809e031), (127,0x1c5079830417209e03f815c09e04d02080c004001f), (128,0x1ac41e6054), (129,0x5d2079824010804f00f804801e004), (131,0x7141fc0f306702e40fe056027813403e018), (144,0x38a0c104f02000fe07902f010406e030010007c03200e), (148,0x3cc1780bb056829414009d04d025007401c), (310,0xd5e11e07982780fe05e02a013c07c037010007c03a011), (403,0x11f07f033810007f03901b80c805e02a014009e04d01f008802400e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1630086c051c021b07030086c117c021b01230086c06bc021b018500864048e090e012383fb8048e02b20123836e8048e093a0123812a8048e04a6012380918062e0ff6018b841d8062e0bd2018b83258062e114a06448091c0564024705670091c094c024702550091c095c0247024f0091c1264024704870091c070c024700910091c28ec0247015b0091c1f84024703cf0091c055c024701010091c206c024708170091c20440247080b0091c2014024701030091c08440247011d0091c1b6c024706d90091c1b5c024706e50091c1ffc024708650091c2004024705e70091c152c0247053d0091c201c0247012300c5c0e040317080d00c5c01f40317022300c5c204c0317003d00c5c176c0317001900c5c065c0317098100c5c27440317018b00c6c0b940e5d018b84308062e08ae018b81f98062e0676018b82088062e07ae043480b1c129c02c704a500b1c056402c7015700b1c084402c7082b00b1c28ec02c7015b00b1c1bbc02c707e100b1c0f3c02c7010100b1c206c02c7081700b1c204402c7080b00b1c201402c7010300b1c070c02c7011500b1c206402c7081500b1c203c02c7080900b1c200c02c7049d00b1c20b402c7011d00b1c024402c7006500b1c1b6c02c706d900b1c1b7402c706d700b1c1b9402c701ad00b1c06c402c7025700b1c159c02c7018100b1c063402c7084500b1c00f402c7007d00b1c1f6402c7007900b1c180402c7046b00b1c20ec02c707fb00b1c1ffc02c7086500b1c200402c7053d00b1c201c02c7080d00b1c204c02c705db00b1c210402c7085900b1c013c02c7079d029f4051e0dc20147836c8051e0d1e014783788051e08c6014782538051e094a014780ac8051e02ae014781088051e10560147851d8051e02b6014783778051e0fc2014781e78051e02020147840d8051e102e014784088051e1016014784028051e0206014780e18051e022a0147840c8051e102a014784078051e1012014784018051e093a014784168051e023a014780488051e00ca014783fb8051e021a014780d78051e049e0147812b8051e04aa014781298051e0246014780a08051e00fa0147801e8051e0076014782328051e00320147800d8051e0be2014784e88051e0d9e014780a38058e114a016384548058e0c96074880a3c139c028f054b00a3c14f4028f038100a3c0d64028f036b00a3c0d9c028f06b300a3c1094028f057f00a3c153c028f063500a3c190c028f02d9009c4048e04220123824e8048e0fb20123803c8048e08de012383008048e0bee0123832f8048e1152012383228048e0a7a0123844f8048e00ce012382a08048e0d8a079a8086c070c021b02110086c0604021b018d0086c00f4021b007d0086c1f64021b00790086c1804021b05f70086c197c021b08a30086c227c021b066903a44019603860065810880196021a006580918019600fa006583ec8019600f2006580328051e035a014784f68051e0bee0147834781fd200cb06010032c084400cb02550032c094c00cb006500a3c20cc028f068f00a3c1fd4028f05e300a3c17dc028f004d00a3c06c4028f01810455401960c02006582f38019600ca014780c28051e11560147832f806c2024701c30091c00f40247003b0091c0634024700130091c06c4024708330091c17c40247068f03fa40456134e011582b3800a2021b01b50086c06cc021b00790086c00f4021b003b0086c17bc021b00130086c1fd4021b068f04194041e0192010782538041e094a010780ab8041e02020107840d8041e102e010784088041e1016010784028041e0dde010783f08041e079e010780ad8041e02b2010784158041e1476010784168041e0232010785128041e0dba0107824e8041e0dca010782588041e0a3a010782688041e13ea010780e18041e10d2010784018041e0ff6010784048041e1076010784078041e102a0107840c8041e134e010785008041e14aa010782b38041e0bbe010780128041e0052010781648041e0366010781158041e01fe010782398041e0246010780528041e02660107804c8041e013e010782978041e0556010782838041e09d60107850b8041e0d9e0107852f8041e0a66010782278041e04d6010783ba8207a01ff015b007fc0f3c01ff0a3b007fc12c401ff04d1007fc1b7401ff0157007fc040401ff081b007fc205c01ff0811007fc202c01ff0805007fc1b9401ff051d007fc21a401ff07fb007fc20ec01ff0025007fc070c01ff0001007fc00f401ff003b007fc13ac01ff0019007fc065c01ff0461007fc141c01ff072d007fc123c01ff03fb007fc08640a5d002984d3800a6139200298371800a60db60029836c800a60dc20029836b800a60dbe002980d6800a6035e002980c1800a603020029841a800a6108e00298426800a602c6085a8012c009400530029007fc20cc01ff068f03fa40326094e00c982528032602ae00c9808080326103600c9840b80326102200c9840580326100a00c98377803260fc200c981e78032602b600c980ac80326105600c9851d80326105a00c9808c803260dba00c98372803260d5600c9835680326090200c9835b803260d7e00c9836080326077600c9836180326019200ff8258803fe0a3a00ff8268803fe13ea00ff8275803fe0a3e00ff8292803fe0a6600ff80e1803fe10d200ff8401803fe013e00ff8002803fe023600ff816f803fe04de00ff83fd803fe101200ff841d803fe101e00ff840a803fe103200ff84d3803fe140200ff82b3803fe055600ff8162803fe056600ff809c803fe000200ff801c803fe0c7600ff84d0803fe127600ff8232803fe0a4e00ff843b803fe10f600ff81ab828820193082b0064c1b0401930a3b0064c20b4019300c9007fc024401ff008d025640326105600c9851d80326094a00c982538032602b600c98377803260fc200c981e78032602ae00c9808080326103600c9840b80326102200c9840580326100a00c9808180326105a00c9808c8032601fe00c980648041a0207002b0081c12ac0205) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x8110009c202c002708050009c041c002701030009c0464002702110009c20b40027011d0009c0324002701590009c1b740027049d0009c1b94002700910009c070c002700650009c1fdc0027010d0009c06d4002701b30009c06dc002707d90009c01e40027003d0009c00ec0027046f0009c18040027046b0009c1194002700190009c004c024705ef0091c20ec024707fb0091c0124024708030091c2744024708650091c048c02c7094500b1c095c02c704ed00b1c14f402c70a4100b1c1e740a7d004983008012608de004980808012610360049840b8012610220049840580126100a0049824e801260dca0049840480126101e0049840a801261032004984d380126028e004984338012610a6004984a28012610a2004985208012600920163843f8058e1146016384668058e00ce016381d2821b2028f06e300a3c1b84028f06df00a3c19a4028f066b00a3c20d410990123803c8048e08d6012383728048e13a2012384328048e128a012384ad8048e0a7a012382768048e1482012383ce814fa021b049d0086c0464021b04a50086c20ac021b0a3b0086c129c021b01590086c055c021b015b0086c1bbc021b07e10086c0f3c021b01070086c20b4021b011d0086c0404021b081b0086c205c021b08110086c202c021b08050086c040c021b00910086c0194021b01c30086c0844021b00c90086c2894021b06dd0086c1b94021b01150086c2064021b08150086c203c021b08090086c200c021b) (ReplayFast.packedGroup 1 0x27082b0009c28ec002704a50009c129c0027015b0009c1bbc002707e10009c0f3c002701570009c04040027081b0009c205c0027))))
def a3 : List (Nat × Nat) := [(9,0x1c507f03cc19c09e0278134060011), (18,0xaa8084027804401e004), (20,0x35785381e60ce03701900bc054028013c09a00e), (36,0x5f92bf84781e60c105c027811806402f015008202000f8070036017007002800c004), (100,0x1c507f03cc19c0b904f013c09a030), (127,0x5802200f306483141820b804f017809e04d02280c004001e), (129,0x2e903cc120084027807c01e004), (131,0x1c507f03cc19c09e027813406001e), (138,0x35785381e60ce03f81900bc054028013c09a00e), (163,0x38183cc0c8023)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69f02bf401a608f2006982a3801a60dca0069826e801a61322006983fc801a610c600698400801a6100e00698406801a61026006982ed801a610aa006984d3801a60b6200698377801a60fc200698415801a6147600698261801a6105a0069809c801a60f4e00698073801a60a0a00698393815ca00bf082b002fc004c00bf04fb002fc1b0400bf082d002fc046400bf06e9002fc1b9c00bf005f0034c128c00d302df0034c10f40b81005f80098017e0b62005f83778017e0fc2005f827d8017e01b2005f84158017e0d82005f82a38017e0dca005f826e8017e1322005f83fc8017e10c6005f84008017e100e005f84068017e1026005f82ed8017e10aa005f84d38017e14aa005f82ef8017e0232005f84168017e0a5a005f808e8017e1476005f82618017e0122005f82538017e144a005f80838017e0b7a005f850b8017e105e005f831c8017e00be0069809c801a60f4e00698076801a601ce00698282801a60aba006982b9801a608ae020c802fc16c400bf06ef002fc1f8400bf04fb002fc036400bf082b002fc1b0400bf04dd002fc1b7400bf06e5002fc151c00bf04a7002fc129400bf0157002fc040400bf0857002fc205400bf080f002fc202400bf0803002fc219400bf07fb002fc20ec00bf03cf002fc056c00bf082d002fc14b400bf0a3b002fc130c00bf0091002fc1bb400bf06eb002fc04fc00bf0121002fc0bcc00bf0979002fc0c6c00bf0513002fc1ac400bf0469002fc006400bf0721002fc01a400bf046f002fc018400bf005f00b1c124402c7020100b1c167402c7083300b1c170c02c709e900b1c0d6c073d012180a180486105a012182a3804860dca0121826e804861322012183fc8048610c60121840080486100e01218406804861026012182ed8048610aa012184d38048614aa012182ef8048610560121827d804860b7a0121850b80486105e0121831c804860b6201218377804860fc20121806c804860d820121836e80486094e012182528048602ae012180808048610ae0121840a80486101e0121840480486100601218432804860ff60121841d80486079e012180ad804860a5a0121851d80486098601218048804860aba01218076804860242016380b18062e0da2018b81dc8062e143e041480b1c16c402c704c300b1c144c02c7001900b1c157402c7013f00b1c13ec02c706ed00b1c1bac02c7016300c5c11a40317072100c5c01a40317046f00c5c01840317005f00c5c12440317020100c5c16740317083300c5c170c031709e900c5c0d6c073d016380a18058e0276016384808058e06360163823a8058e08c2016381768058e015e016380208058e0bea07f48090c1b04024304a70090c1bb4024306e90090c1b3c0243069f0090c231c0243072d0090c297c024309010090c2664024304610090c0ed4024304750090c02bc0243047701ca4041e1056010783608041e0b62010783778041e0fc2010784168041e023a0107851d8041e0986010780488041e094e010781038041e03a2010780648041e044e010783978041e0922010780fd8041e03f2010782898041e0b86010783678041e0d3e010784bc8041e0652010784fc8041e143609008064c20ac019306c10064c151c019306e50064c1374019309910064c1fe4019308630064c2004019308070064c2034019308130064c176c019308550064c269c01930a550064c177c019305b10064c1bbc019307e10064c28ec019304c30064c20b4019300c90083c1414020f08b10083c20bc020f06390083c04e4020f00ed0083c039c020f055d0083c15cc020f02f3039340366105600d9836080366105a00d98241803660c8200d9831d80366134200d98289803660b3a00d982b980366118e00d984bc80366074a00d985148036606ae094e8064c20b40193082b0064c28ec019304c30064c03cc019301390064c1e7c019306390064c1574019305c10064c107c1469006581138019604ca0065839780196032a02588028c1b8c00a306e10028c1b7c00a3024d0028c092c00a3083504264004e10560013851d8004e105a001382538004e0232001385128004e0dba001383728004e01b2001380288004e0dde001383f08004e0192001380838004e002600658259801960956006584ac801960ff6006584328019610060065840480196101e0065840a801961032006584d38019614aa006582ef8019600ca0121823980486012a0121809380486011a0121809980486010e0121826280486095a0121825780486142e012181fd804860d9e0121834f80486118e012184bc80486105e0121852f804861202012181da8048608ae012182278048611ae0121851480486098e01218265804860aa201218122804860d0207ba8032c046400cb04a70032c129400cb01590032c1b9400cb082b0032c28ec00cb00130032c12cc00cb06dd0032c12ac00cb09590032c1fec00cb08650032c200c00cb08090032c203c00cb08150032c206400cb09a70032c159c00cb01570032c040400cb081b0032c205c00cb08110032c202c00cb08050032c219c00cb015b0032c1bbc00cb07e10032c0f3c00cb01070032c040c00cb02110032c20b400cb011d0032c032400cb0a250032c0194024301150090c1234024301c10090c06fc024304c70090c13140243057d0090c115c024302df0090c048c024308510090c048402c704bb00b1c0eb402c708cd00b1c282402c703b100b1c0ecc02c7043500b1c0f5c0821012381fd8048e067e04108032c1b9400cb0a3b0032c12cc00cb06dd0032c12ac00cb09590032c1fec00cb08650032c200c00cb08090032c203c00cb08150032c206400cb04a70032c272400cb01b50032c01e400cb007b0032c11ac00cb00650091c12b40247010d0091c12bc02470a130091c267c024704bd0091c12ec024703a50530404360e3e010d834f80436066a010d81ec80c7a00cb01b50032c01e400cb046b0032c06dc00cb0a3b0032c11b400cb0a410032c12ec00cb03ad0032c27cc00cb04b90032c11dc018d) (ReplayFast.packedGroup 3 0x10784068041e1026010782ed8041e10aa010784d38041e14aa010782ef8041e0b62010783778041e0fc2010784168041e023a010784158041e1476010782618041e0122010782538041e091e010781fd8041e05ee010781e98041e07fe010781eb8041e0b7a010784178041e05ca010781038041e03a2010783868041e0c72010781138041e020e012182ae8048601da0121809c804860c4a012183218048613420121837a804860b86012182b98048604720121828280486084a0121822680486070e04328083c20ac020f06c10083c129c020f04a50083c16c4020f01570083c0404020f08570083c2054020f080f0083c2024020f082d0083c11e4020f00690083c1904020f09a10083c144c020f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6ef002fc1f8400bf0119002fc20b400bf052d002fc047400bf082b002fc28ec00bf04c3002fc024400bf04fb002fc041c00bf00d9002fc017c019303b70064c0cd40193033f0064c144c019305bd0064c0b94019302070064c074401930a4f0064c089c0191010782a38041e0dca0107826e8041e1322010783fc8041e10c6010784008041e100e) (ReplayFast.packedGroup 0 0xbf0013002fc16c400bf))))
def a4 : List (Nat × Nat) := [(9,0x7141fc0f3067033013c04f), (40,0xe060f303f81c40de064), (47,0x7141fc0f3067033013c018), (50,0xa083c010007103701840bc0500268114060020), (52,0x38a14007983381980b8054822010004e01f00f0070020), (134,0x6483141820b804e826412c018), (145,0x8003841bc0d00648304132060)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4dd0057c2644015f07f90057c218c015f08010057c201c015f080d0057c204c015f05db0057c2154015f09a70057c2954015f05df0057c20b4015f011d0057c20ac015f0a3b0057c130c015f00910057c1294015f04a70057c1d04015f07e10057c0544015f02e30057c0144015f01d70057c017c015f05bd0057c0484015f0a0d0057c207c015f00690057c0994015f01390057c18dc015f06390057c13ec015f0a1702e0401a6093600698371801a60dc20069836f801a604b200698398801a6047a00698117801a6106a084c802fc014400bf049b002fc1b8c00bf06e1002fc1b7c00bf0207002fc1c3400bf02cb002fc09a400bf02ab002fc0ab400bf0259002fc1cc400bf0671002fc19ec00bf083504264004e10560013851d8004e105a001382538004e094a0013808c8004e144a001383728004e0026005f82618017e09ba005f82a38017e0b62005f82968017e0122005f84c88017e0dde005f80ac8017e023a005f83fc8017e0fc2005f84318017e1002005f84038017e101a005f84098017e0bb6005f842a8017e134e005f852a8017e0bbe005f802f801a60c6e00698064801a6020e00698034802be0b8200af80ad802be07f200af8229802be135a00af82de802be0b7e00af8321802be040e00af80e8802be01e600af8028802be00ca07a68034c16c400d306ef0034c1f8400d301070034c129c00d303d90034c0f5c00d303d30034c123c00d3082d0034c18dc00d3046d0034c151c00d306e50034c137400d309910034c1fe400d308630034c200400d308070034c203400d308130034c176c00d308550034c269c00d3011d0034c129400d301590034c20ac00d30a3b0034c130c00d300910034c1b8c00d306d90034c1b8400d306d70034c1b7c00d3049f0034c100c00d301210034c01a4015f013d0057c050c015f01450057c0994015f00af005ec16fc017b00f3005ec074c017b0051005ec1cc4017b097f005ec08b4017b08350426402be024200af8416802be0c6e00af8236802be094e00af8252802be02ae00af8080802be10ae00af840a802be101e00af8404802be0dde00af83f0802be105600af851d802be098600af8048802be02c600af805e802be0aba00af8002802be140a00af83ab802be00a600af82c9802be08d600af8313802be0d6e00af84f9802be08ee00ae805ec11e4017b06bf005ec0e2c017b0727005ec0d3c017b09ff005ec139c017b0475005ec125c017b001b005e4058e10560163851d8058e0986016384168058e01da016380738058e0aba016382b98058e0d7e07268034c20ac00d30a3b0034c130c00d3082d0034c04e400d300ed0034c157400d306bf00344056e13e205c08083c20ac020f082d0083c128c020f02df0083c27c40b8100c9841580326105a00c980648041e09460107816f8041e0f4a05c08064c20b4019306370064c11b4019305470064c1b94019304dd0064c2644019307f90064c218c019308010064c201c0193080d0064c204c019305db0064c2154019309a70064c0474019304a70064c1294019305b10064c055c019301590064c20ac01930a3b0064c130c019300910064c1b8c019306e10064c1b7c019301070064c056c019305bd0064c081c019301d10064c032402c702cb00b1c09a402c7016300c5c16fc031700f300c5c0144031702ab00c5c1cc40317097f00c5c19c40317083504264058e1056016384168058e0dd6016383738058e02c6018b831d8062e0c86018b84d08062e0b3a018b82e18062e0ae6018b82128062e089a071c80b1c129c02c704a500b1c16c402c7015700b1c040402c7085700b1c205402c7080f00b1c202402c706ef00b1c1f8402c7082b00b1c28ec02c704c300b1c20b402c7013900b1c11fc02c700ed00b1c039c02c700db00b1c157402c7057300b1c1afc02c706a500b1c15fc02c702f9046f4056e0a8e015b83728056e09ba015b84c88056e0ff2015b84318056e1002015b84038056e101a015b84098056e0bb6015b842a8056e134e015b82d88056e0dde015b83f08056e1056015b851d8056e0986015b84168056e0db6015b836b8056e0242015b809c8056e0f4e015b823f8056e01da015b80738056e0a0a015b82ae8056e0ae6015b822b8056e07e6015b820e8056e13fe015b821281e1a0243082b0090c20b4024306eb0090c1b9c024304830090c1904024306430090c144c024305c30090c113c0243040b02214041e0a8e010783728041e09ba010784c88041e0ff2010784318041e1002010784038041e101a010784098041e0bb60107842a8041e134e010783778041e0fc2010782538041e094a010780ab8041e02b2010784168041e10560107851d8041e0986010780488041e027e010781138041e04ca0107814f8041e0192010782de8041e020e0121824880486032a0121837e8048607e6012182df8048601e60121802880486032602588083c20ac020f0a3b0083c130c020f082d0083c041c024305130090c190402430019050e4041e0b7a010782a38041e0dca0107826e8041e1322010783fc8041e10c6010784008041e100e010784068041e1026010782ed8041e10aa010784d38041e14aa010782ef8041e1056010785088041e105e01078083804860dde012183f080486105a0121819d80362020f05470083c1b94020f04dd0083c2644020f07f90083c218c020f08010083c201c020f080d0083c204c020f05db0083c2154020f09a70083c2954020f05df0083c20ac020f082d0083c115c020f044f0083c16fc020f081f0083c0914020f06430083c1a0412e500d982de803660a8e00d983728036609ba00d984c8803660ff200d9843180366100200d9840380366101a00d98409803660bb600d9842a80366134e00d9852a803660bbe00d9820880366082a00d981f980366081600d982df80366103e00d98122803660c8600d98340825ca019309c90064c1b6c019306d90064c1b5c019304930064c081c019301d10064c1cbc019302130064c07ac019301dd0064c211c10b5) (ReplayFast.packedGroup 3 0x48f00abc1f8402af06d900abc127402af06d700abc20bc02af040100abc1e5402af049300abc283402af03ef00abc115c02af032100abc207c02af041300abc1a0402af049100abc09d402af08c100abc1e8c02af023300abc0aa402af02a703ba4048602860121809d80486147601218261804860dd20121837380486093e012183618048608a60121805e80486087e012182ae80486092a012180048048611da0121801c804860076012182fa804860bf2012183fa804860d1e08328083c1d04020f082b0083c20b4020f063b0083c190c020f01210083c1674020f05c30083c23940f2900c9841580326105a00c9831a803260c7200c982ae803260b8200bd82298283a015f05470057c1b94015f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf84d38003e14aa000f82ef8003e0dba000f80808003e10ae000f840a8003e101e000f84048003e1006000f84328003e0ff6000f841d8003e1476000f82618003e0fc2000f809c8003e0506000f814f8003e058a000f80ab8003e093e000f80908003e017a000f80078056603aa015980b9805660aba015982de80566142e015985018213a02af) (ReplayFast.packedGroup 1 0x3e091e000f82a38003e0dca000f826e8003e1322000f83fc8003e10c6000f84008003e100e000f84068003e1026000f82ed8003e10aa))))
def a5 : List (Nat × Nat) := [(7,0x3f81e60f106f036419c0cd064030410808003f81900a804e022810407c03c01c00c0040004), (9,0x38a0fe079833819809e), (47,0xe060fe07982000fe07103201840b005001f00c004001f), (52,0x1c0c2e00f304001f40e206e0320140092030), (87,0x7141fc0f306703340fe07102c013806001f), (94,0x1f20f30788304152078), (100,0x38a0f3078833809c039), (108,0xbe04001e60de06c03381920a004e82000f206002e013809a041), (131,0x7141e60d9067033409c03d), (144,0xaa814107c83cc1e20ce06082100a004e02480c0040004), (173,0x4001e60ce06483040f004e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2380128008e102a0023840c8008e1402002380228008e0076002380d98008e004600af80b3806b2008b016b0022c05e4004d001180e48004602020011840d80046102e00118408800461016001184028004614760011836e800460dca00118108800460206001180088011600460045848e801160076004580038011602d6004580bc80116004e00458519801160a9600458270801160ac20045827f80116134e004584c8801160d7e0045840c80116102a00458407801161012004584018011610ca004583fd8011610760045849980116148a004582bf801160d3e09d08013c093c004f01ad0013c099c0e610023809d8008e03660023810e8008e04be002383868008e0046002781278009e035a002780b481cc2004705c70011c2834004705d10011c190c004701390011c18dc004706390011c13fc00470a1702e7400460422001180e480046093a001180bb8004602ce0011801d8004600fa001180d9800460fb20011803c80046035a001180d8800460c020011832d80046049e0011812a8004604a600118333800460a9608aa8007c129c001f04a50007c004c001f07410007c1f84001f014f0007c0404001f01510007c054c001f03d10007c20ac001f0a3b0007c20b4001f01190007c2894001f06dd0007c1b94001f04c30007c1374001f05470007c14b4001f08570007c0244001f09910007c0474001f08150007c1fe4001f080f0007c218c001f08090007c2004001f08030007c201c001f08650007c2034001f07fb0007c204c001f083b0007c176c001f08550007c269c001f01570007c003c002301070008c0044004705bf0011c0144004701d70011c02bc004701770011c05d4004707310011c097c0047003b0011c008c004f00270022c20cc008b068f03fa40046094e0011841680046105600118252800460e82001183f08004602a2001180a78004602020011842b80046102a00118407800461012001180838004609ba0011836e800460dca001182a380046100600118432800460ff60011841d8004613220011829680046147600118261800460122001180a98004607a2001180648004600220045842780116000e004580b1801160a26004580b98011602720045809e801160242004580b880116140a004583ab801160d7e004582c98011608d6004580228062e13e6018b81a481fd202e7063b00b9c190c02e7059d00b9c170c02e7040d03cc405c60aba0171851d805c6098601718003805c6027a01718090805c6140601718502805c6092a0171811d805c60b26017183de81702024301e90090c05c40243012102e04058e1476016382618058e000e016383208058e02720163809e8058e0f26016380f48058e02e20163809081702002300c90008c129c0023082d0008c20ac002304a50008c1d04002307e10008c05440023014f0008c0404002308570008c20540023080f0008c2024002301070008c151c002306e50008c1374002309910008c1fe4002308630008c2004002308070008c2034002308130008c176c002308550008c269c00230a550008c177c0023052d0008c28ec002304c30008c0244002303d10008c1b04002308b10008c20bc0023001100b1c157402c70a1900b1c002402c7023b00b1c056402c7051300b1c190402c7013900b1c050c02c7028300b1c02ac02c7062900b1c183c02c7027500b1c15cc02c701e500b1c109c02c7038700b1c16f402c703ef04ff405660d8201598236805660d3e0159819a805660ef60159818f805660d2e02f48008c20ac002306c10008c11b4002300c90008c126c002304a70008c20b4002304a50008c1d04002307e10008c05440023014f0008c0404002308570008c20540023080f0008c2024002301070008c1374002306dd0008c1b94002305470008c200c002308650008c1fec0023083b0008c14b400230a3b0008c130c002300910008c054c002303d10008c1bb4002306e90008c0e2c0023001100acc1c0c02b307f500acc009c02b3015900b1c144c02c706cf00b1c1a7c02c7033500b1c1dec02c708c300b1c231c02c702fb00b1c240402c7032900b1c0d2c02c7099900b1c0f7402c703e100b1c0e5402c703b5021940566147601598261805660c820159809c805660276015984818056608ca0159800b805660ae60159821381d0a002306c10008c11b400230a3b0008c130c002300910008c1a3c002302eb0008c20cc0023072d0008c008c002305130008c19040023001100acc04e402b3013b04814041e0a8e010783728041e09ba010784c88041e0ff2010784318041e1002010784038041e101a010784098041e0bb60107842a8041e134e0107851d8041e09860107836e8041e08fe010780798041e01da010780738041e01b6010785198041e0aba010782b98041e0b0a0107835f8041e084e010783528041e0e86010784788041e0afe0107847b8041e11be010781a38041e05d603548007c151c001f06e50007c1374001f09910007c1fe4001f08630007c2004001f08070007c2034001f08130007c176c001f08550007c269c001f04a70007c1294001f07410007c1f84001f014f0007c0404001f08570007c2054001f080f0007c2024001f082b0007c28ec001f04c30007c0544001f06e10007c1b64001f08ad0007c20b4001f06dd0007c003c020f047f0083c03cc020f00ed0083c039c020f00db0083c28cc020f055d0083c15cc020f05850083c1afc020f04270083c1a94020f07430083c23c4020f057f0083c23dc020f08df0083c0c54020f03190083c117c020f03470083c23ac05d1000f80838003e091e000f84168003e1056000f80ab8003e0a8e000f83728003e09ba000f84c88003e0ff2000f84318003e1002000f84038003e101a000f84098003e0bb6000f842a8003e134e000f808e8003e1476000f82618003e0122000f82538003e094a000f83a08003e0fc2000f80a78003e02a2000f80a98003e07a2000f80578003e1466000f80648003a02af02e500abc0b6402af05bd00abc28340b85) (ReplayFast.packedGroup 4 0x4f01270013c11cc004f07e10013c28ec004f06ed0013c1274004f04b30013c12ac004f04b10013c0254004f008d0013c021c004f04c50013c12b4004f04af0013c2834004f06c10013c285c004f06cf0013c1a7c004f04090013c132c004f04c90013c297c004f07b90013c0ca4004f02370013c1a04004f092d0013c0ed4004f04650013c0c04004f07310013c12dc004f02630013c0a8c004f0247049740046001e0011825380046094a00118009800460e82001183f080046029e001180808004610360011840b8004610220011840580046100a001180a88004602a6001181e88004610560011851d80046105a0011808c800460dd200118373800460dba00118372800460022002782598009e0956002782588009e12b2002782638009e10ce002781088009e0206002783fd8009e049e002780e38009e0ffa002784328009e107a002784018009e1012002784078009e102a0027840c8009e134e002780118009e004e0045824a8011602ea0045811b8011600be0045826480116098a0045836180116142200458202810fa004701c70011c05a4004701610011c1cc4004707f50011c0984004702670011c1a3c13d9001180808004610360011840b8004610220011840580046100a0011851d800460dba00118372800460392001180088008e0a3a002382688008e13ea002382988008e10d2002384018008e049e002383fd8008e10120023841d8008e101e))
def a6 : List (Nat × Nat) := [(7,0x38a0fe079833813c04e), (8,0x38a0fe07983c019c09e04000f8060020), (17,0x2aa033810808003881b80bc04f024811c08a03e018008003e004), (19,0x79837819a0c8062830413c08003f81c40dc06402f01500a004101f00c0042010), (172,0xd8064030415009d04c8240108008)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11b82bf8046e06ca011b81b48046e08d2011b846f8046e08ca011b81ef8046e11ee011b839b8046e086e011b81758046e0a1a011b81b780d52016303d10058c054c0163014f0058c04040163081b0058c205c016308110058c202c016308050058c02ac0163048b0058c032401630a3b0058c132c016305350058c26a4016304e50058c207c016302110058c040c016300910058c2004016309910058c177c016308070058c29540163080d0058c269c016308130058c2064016305db0058c20540163080f0058c2024016308030058c02c40237011b0090c04740243047f0090c0494024300ed0090c039c024300db0090c15940243057b0090c1634024306bf0090c1b34024304270090c1a94024308f10090c02bc0243057f0090c0d94024309d10090c11a4024304650090c284c024300610090c020400e1011d8372804760a9e011d840f804760bbe011d852a80476134e011d840c80476102a011d8407804761012011d84018047610ca011d83fd8047609ca011d851d804760996011d836e80476123a011d8481804761266011d82b28047608ca011d82bd80476084e0742808dc2954023706d7008dc1b6c023706d9008dc260402370861008dc08440237007d008dc0874023707d9008dc22cc0237072f008dc199414a1010780038041e0ee20107810e800ea01630a3b0058c132c016301070058c1afc016305650058c03b40161010781f78041e103e010782ef8041e14aa010784d38041e10320107840a8041e101e010784048041e1476010782658041e0936010780838046e08fe011b80768046e01ce011b806d8046e0aca011b82bd8046e0afe011b82c68046e0d9a011b82138046e0d4a011b84788046e06d2011b821b8046e11be011b81b881e82020f04e50083c1b74020f06e50083c153c020f081f0083c177c020f0a550083c269c020f08190083c2054020f080f0083c2024020f08030083c2194020f07fb0083c20ec020f09910083c28ec020f04cb0083c14d4020f00910083c0844020f00b10083c1594020f038b0083c041c02370117008dc04e402370639008dc02f40ba90117809d8045e02820117801d8045e148a0117803c8045e08c2011780038045e13a2011782358045e0e4a084e8083c2684020f0a2b0083c23c40af500b1851d802c6099600b1829a802c6012200b1831a802c6123a00b1809d802c600fa00b1809c802c60fb200b18241802c60c8200b184d0802c6145600b18237802c60af600b1819d802c6081200b1818080cb201570a3b0055c1ba4015706e70055c128c015701330055c0b94015702d90055c04b4015701310055c0b7c015700f30055c132c015705350055c172c015705d50055c040c015706c30055c28440157043f0055c02f401570a170055c123c015704950055c1594015705030055c00240157091d0055c0174015700b10055c014c015706270055403ce084600f383688266a002301190008c1294002304a70008c20b40023082b0008c004c0023048b0008c03240023000f0008c1d04002307e10008c28ec002300270008c004401e702e50079c0b8c01e702d90079c171c01e70a0d02e840326090a00c9808e80326117600c9808b80326023600c98293803260a4a00c98362803260f3600c983e6803260d6e00c981918232a004f01c90013c071c098d0011841580046105a001180088009e025e0027823f8009e001e002782538009e094a002780098009e0e82002783f08009e029e002780808009e10360027840b8009e1022002784058009e100a002780a88009e02a6002781e88009e14760027808c8009e0dc60027836d8009e0db20027824e8009e0dc20027836b8009e0dbe002783728009e004e00c9826380326146600c98298803260a9600c982708032601da00c980738032601b600c984d380326020600c984c8803260ac200c982bb803260b1200c9840c803260ff200c9835280326102a00c9843180326100200c9840380326101a00c98409803260bb600c984c080326109200c9802480326015e00c9802f8032604aa00c98129803261072084a8057c1b34015f086b0057c0e9c015f035704a74017e0422005f83d78017e0572005f81648017e0fb2005f80d68017e00c6005f80338017e02c2005f80ae8228a009305770024c1b34009305d10024c10a4009309f90024c0f8c06c9002784158009e105a002780978009e001e002782538009e094a002780098009e0e82002783f08009e029e002780a88009e02a6002781e88009e14760027808c8009e1392002783718009e0db60027836e8009e0dca002780798009e049e0027846d8009e01ba002780748009e0966002782558009e0962002784ac8009e0d7e0027825c8009e096e002781088009e0ff6002782a88009e10ca002784018009e1012002784078009e102a0027840c8009e004e0049815580126055a004981478012605220049841a80126108e09de8013c1b94004f0a3b0013c12cc004f06dd0013c12ac004f09590013c1fec004f08650013c200c004f01010013c206c004f08170013c2044004f080b0013c2014004f08670013c1ff4004f083d0013c12c4004f01030013c0ae4004f02c90013c01ec004f00790013c284c004f01ad0013c27b4004f00630013c12bc004f01610013c0bec009100118007800460026001183a0800460fc2001184158004614760011841680046023200118512800460022002780228009e038e00268022c131c008b009102984009e094e002782528009e0e82002783f08009e029e002780a88009e1476002781278009e008a002782588009e042200268022c04ac008b01270022c11cc008b07410022c1f84008b048b0022c129c008b04a50022c0244008b00a50022c0264008b009f0022c14bc008b05070022c13ac008b06cf0022c1a7c008b04090022c1b04008b0a170022c297c008b07b90022c0cbc008b03290022c14cc008b03b50022c276c008b03230022c1194008b03010022c253c008b08cb0022c1484008b047b0022c09bc127d) (ReplayFast.packedGroup 3 0x55f0093c02f40b91012584d38049610c20125840c8049604260125840a80496044e0125840780496027201258404804960c720125826680496017a082e8090c0544024306df0090c212402430a3b0090c053c024301010090c206c024308170090c20440243080b0090c2014024301530090c0f44024301030090c0844024306e30090c1b8402430a550090c269c024308610090c2064024308150090c203c024308090090c046c0243003b0090c05dc0243016b0090c084c0243022b0090c06b4024302550090c094c0243083704254046e0c86011b824d8046e0dba011b83728046e08fe011b80768046e01ce011b806d8046e099a011b82738046e0d7e011b83668046e084e011b83528046e11e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x12782cf8049e074e07cc8092c28ec024b091d0092c00ec024b01770092c05ac024b01250093c159c024f01ad0093c06e4024f022b0093c04e4024f08b30093c18e4024f) (ReplayFast.packedGroup 0 0x127824e8049e09be012782af8049e0aea012782c38049e00be012783668049e11e2))))
def a7 : List (Nat × Nat) := [(8,0x38a0fe07983c019c09e), (19,0x1e60f0048014409e049), (34,0x3cc1e009e04801c0082021), (36,0x1e60f006683141820b005201f00e002c), (47,0x67027810007f03e81c80dc054028013c09203e01d808804001f009004401c004), (85,0x5d207983c419a0c104f021010207f0278124082004), (87,0x1970c660f306082bc15a03a), (88,0x8003f01e60f1067033418a0c104f01fc0f8050027812408a041), (100,0xf3062830413c07f026011408203f), (121,0x2000fd07983c419a0c1), (131,0xe004802000c205e028013c092030010006402200e), (139,0x5d02d315f4aa8141079838417009e04802100bc05002480f806002000f804401c004), (141,0x2fc04001e60f1066831418208003e81840bc05002080c4040011), (142,0x2200fc07983c419a0c104201f009e049018008001c004), (144,0xeac6ed08804001e60f1070033819a0c506082000fe07d028013c092045020808003e011), (146,0x1dacdda11007983c41c00ce06082000fe06402f014009e049022810407c03c018008002200e), (147,0x3cc1e20e006703341820b004f02000fe07d03701800a8050027812407c02e01600a004402000f804401c004)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8130093c2034100d000980908002610560009851d80026094e00098252800260026000983a0800260fc2000980a78002602020009840d80026102e00098408800261016000984028002602a6000981e880026001e000980818002602320009810880026105a0009800880026015600098245800260192000980a8800260dc60009824e800260dc20009836f8002614aa000982b380026028e000982ef80026024a0009815580026055a0009808d8002605120009840c80026106a0009840a80026109a000984078002602be00098135800260ce20009840480026035a000984178002603760009850880026017a0009824780026099a00098004805f2024b02110092c0ae4024b02c90092c1f64024b01ad0092c06bc024b06010092c0584024b015d0092c199c024b05fd04514048610560121851d80486094e01218252804860026012183a0804860fc2012180a78048602020121840d80486102e01218408804861016012184028048602a6012181e880486001e012180818048602320121810880486105a0121800880486015601218245804860192012180a8804860dba0121824e804860dca01218259804860956012184ac8048610ce012183fd804860ffa0121843280486107a012184018048610120121840780486102a0121840c80486134e012182b38048602360121815c8048605920121803d8048613da012180d680486035e012182318048602c2012180ae804860cce08a2808dc2724023706e3008dc1b6c023702ab008dc0ab40237028b008dc0a2402370847008dc20d413bd00cd82b3803360dc600cd8370803360dbe00cd81658033613de00cd815680336109a00cd8144820d200bf082b002fc28ec00bf04a7002fc129400bf0013002fc1d0400bf07e1002fc053c00bf0101002fc206c00bf0817002fc204400bf080b002fc201400bf0153002fc0f4400bf000f002fc040c00bf0119002fc084400bf082d002fc004400bf00ab002fc122c00bf00c9002fc054400bf06e3002fc1b7400bf06e1002fc1b7c00bf06e5002fc017c019b04b30066c12ac019b09590066c1314019b07fb0066c2194019b08030066c2024019b080f0066c2054019b08190066c269c019b0a550066c159c019b05df0066c278c019b04bb0066c1adc019b00c70066c22cc019b02cb0066c27bc019b02ad0066c2134019b0289041a4031e091e00c780f28031e1162082e802fc003c00bf0119002fc084400bf082d002fc20ac00bf0013002fc129400bf04a7002fc0f4400bf0741002fc1f8400bf0153002fc053c00bf0101002fc206c00bf0817002fc204400bf080b002fc201400bf0011002fc02ac00bf048b002fc032400bf0151002fc1bb400bf06eb002fc127400bf0121002fc01f400bf02b3002fc1f6400bf046f002fc180400bf005f0063c2024018f080f0063c2054018f08190063c269c018f05670063c051c018f09e50063c2784018f086d0063c21fc018f06c50063c0e940741005f808c8017e094a005f82538017e105a005f84158017e0026005f82458017e0192005f80078017e0422005f851d8017e0e82005f83f08017e029e005f80808017e1036005f840b8017e1022005f84058017e100a005f80a98017e07a2005f80818017e0242005f803e8017e00f2005f82358017e019a005f809d8017e0c86005f80088017e0156005f802f8031e027200c780638046e0c6a04cc802fc003c00bf0119002fc084400bf082d002fc20ac00bf0013002fc129400bf04a7002fc0f4400bf0741002fc1f8400bf0153002fc053c00bf0101002fc206c00bf0817002fc204400bf080b002fc201400bf0011002fc02ac00bf005f008dc046c024b086100924031e0d7e00c7836d8031e0db200c7836b8031e027200c783168031e0c7200c7805e8031e0fd600c783ce8031e13e600c784ca8031e08ee00c7812b8031a0243082b0090c28ec024304a70090c1294024300130090c1d04024307e10090c053c024301010090c206c024308170090c20440243080b0090c2014024301530090c0f440243000f0090c040c024301190090c08440243082d0090c0044024300ab0090c122c024300c90090c1b6c024306d90090c1b74024306d70090c0484024f093d0093c2604024f08190093c176c024f08150093c204c024f080f0093c2034024f08090093c201c024f08010093c1ffc024f07fb0093c0494024f091d0093c00ec024f09030093c1334024f01770093c1194024f01270096c24cc025b06010096c1e0409bd012782738049e084e07428092c24f4024b08190092c2054024b080f0092c2024024b06d70092c1b6c024b06d90092c2604024b05db0092c204c024b080d0092c11fc024b00ed0092c039c024b00db0092c1334024b04e70092c04ac145d012184158048614760121825380486094a01218009804860e82012183f080486029e012180808048610360121840b8048610220121840580486100a012180a98048607a2012180078048602060121808c80486042201218416804860c860121800880486015601218245804860192012180a8804860242012582ef80496024a0127802f8049e134e012784308049e10320127808d8049e102a012784078202200bf082d002fc036c00bf00e7002fc03b400bf047f002fc20ac00bf0a3b002fc129c00bf04a5002fc004c00bf0741002fc1f8400bf014f002fc040400bf081b002fc205c00bf0811002fc202c00bf0805002fc054c00bf03d1002fc003c00bf0103002fc046400bf0211002fc004400bf00ab002fc122c00bf00c9002fc054400bf049d002fc159c00bf0147002fc049c00bf011b002fc202400bf087b002fc203c00bf0815002fc206400bf012d002fc134c00bf0553002fc017c025f06cd0097c21b4025f03a70097c0d5c129d012d80a7804b602a2012d835f804b60256012d826a804b613c605368095c1afc025706dd0095c1b94025706cd0095c109c025706a50095c23c4025703650095c2404025708f70095c237c025702eb0095c0d1c06a9) (ReplayFast.packedGroup 3 0x3f8081800fe0232003f8108800fe105a003f8008800fe0156003f8245800fe0192003f80a8800fe0db6003f824e800fe0f5e003f8155800fe055a003f8145800fe0512003f8422800fe007e012d82f3804b60bd2012d82a0804b60d8a012d8093804b6036a012d80db804b60fb2012d83c5804b608de012d83cd814f2024f01ad0093c06bc024f015d0093c1224024f08a10323400fe0422003f824e800fe024e003f803e800fe036a003f80d6800fe035e003f80b5800fe02be003f8244800fe007e012d8453804b60bf606468093c0844024f06d90093c1b5c024f06e50093c1f64024f00790093c1804024f06610093c2644024f08590093c1fe4024f08410093c218c024f05db0093c2004024f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x82d001fc122c007f00c9001fc1274007f003f0093c0ae4024f02c90093c0494024f07d90093c06bc024f05e70093c17a4024f066b0093c199c024d003f8090800fe1056003f851d800fe094e003f8252800fe0026003f83a0800fe0fc2003f80a7800fe0202003f840d800fe102e003f8408800fe1016003f8402800fe02a6003f81e8800fe001e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x13001fc1d04007f07e1001fc053c007f0101001fc206c007f0817001fc2044007f080b001fc2014007f0153001fc0f44007f000f001fc040c007f0119001fc0844007f) (ReplayFast.packedGroup 0 0x1fc0484007f082b001fc28ec007f04a7001fc1294007f))))))
def a8 : List (Nat × Nat) := [(4,0x1c0c38a0fe079838419c09e03e814004001f), (31,0x1c0838a0fe079833813c07d037014004001f), (47,0x7142000fe079838019c09e03e814004001f), (99,0x1dac1e60f105c01840b2049), (102,0xe0616107f03cc19c08003f81f40c805e028013c07c00e), (141,0x35787142fc0fe07982000fe07d037017809203e), (144,0x38a0fe079833813c07d028008003e010), (146,0x17f06702780fe07203701500a004f02480f804402000f804401c004), (149,0x3cc1e20cd06283041600af05682a4058028)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6db0026c1b64009b06d70026c01e4009b007b0026c17f4009b06670026c20cc009b08470026c1a3c009b085b0026c01340fe9003f8211800fe0da2003f82268266a001301190004c20b40013082b0004c004c001304a50004c129c001303d10004c1d04001307e10004c054c0013014f0004c04040013081b0004c205c001308110004c202c001308050004c003c001300110004c02ac00130a3b0004c0024007f03c3001fc114c007f0457001fc017c007f0103001fc00fc016304cb0058c1754016305cb0058c0244016301e50058c22cc0163021d0058c0474016300ed0058c039c016300db0058c15940163057b0058c04ac0b19003f802f800fe1056003f8008800fe0012003f822b800fe1476003f8416800fe007e00b18090802c6012a04c4801fc20ac007f0a3b001fc129c007f04a5001fc004c007f0741001fc1f84007f014f001fc0404007f081b001fc205c007f0811001fc202c007f0805001fc054c007f03d1001fc003c007f005f001fc040c007f0119001fc0844007f0011001fc0024007f0457001fc114c007f082d001fc0efc007f03b5001fc02ac007f048b001fc0324007f0151001fc1bb4007f06e9001fc0244007f00cd001fc02c4007f0147001fc1524007f054d001fc00fc022f0639008bc1a04022f01e5008bc095c022f076f008bc1bd4022f053d008bc09bc022f023b008bc14fc022f0539008bc0d14072900cd83008033609be00cd82718033603ca07808058c017c016300b10066c2064019b08150066c203c019b082d0066c0244019b082b0066c28ec019b04a70066c1294019b00130066c1d04019b07e10066c053c019b01010066c206c019b08170066c2044019b080b0066c2014019b01530066c0f44019b000f0066c040c019b01190066c0844019b00110066c0024019b04570066c114c019b03bf0066c0ed4019b00ab0066c122c019b00c90066c0544019b06ed0066c1ba4019b06e30066c1b6c019b06d90066c1b84019b06d70066c1b7c019b06e50066c2644019b07f90066c218c019b08010066c201c019b080d0066c204c019b05db0066c2604019b08490066c0334022f0861008bc00fc022f0255008bc094c022f084b008bc20dc022f05df008bc20bc022f00c7008bc18e4022f0681008bc22cc022f076f008bc088c022f026f008bc01e4022f087d008bc11ac072500cd84168033600be00cd804880336105600cd851d80336094e00cd825280336002600cd83a0803360fc200cd80a780336020200cd840d80336102e00cd840880336101600cd84028033602a600cd81e880336001e00cd808180336023200cd810880336002200cd80048033608a600cd805580336091600cd80648033602a200cd824e8033614aa00cd82b3803360bbe00cd809280336105e00cd81558033604d607748058c20b4016300910058c20ac01630a3b0058c129c016304a50058c004c016307410058c1f840163014f0058c04040163081b0058c205c016308110058c202c016308050058c054c016303d10058c003c016301030058c0464016302110058c0044016300ab0058c122c016300c90058c05440163049d0058c269c016305670058c04940235005f84158017e0022005f80048017e08ae005f82298017e0232005f84168017e0026005f82528017e094e005f81e88017e0e82005f83f08017e02a6005f80a78017e0202005f840d8017e102e005f84088017e1016005f84028017e001e005f80558017e0916005f80648017e02a2005f851d8017e0dba005f83728017e0962005f828e8017e09a2005f84fa8017e0a6a005f82998017e0a5e005f84348017e1006005f80f28017e014a005f81028017e0ff6005f84048017e1166005f841d8017e101e005f80128017e102a005f80668017e134e08188004c04640013082d0004c20ac001300130004c1294001304a70004c0f44001307410004c1f84001301530004c053c001301010004c206c001308170004c20440013080b0004c20140013000f0004c0044001300ab0004c122c001300c90004c054400130a3b0004c1b8c001306dd0004c1b84001306df0004c1b94001300b10004c002400bf04b1002fc147400bf04d1002fc27d400bf0869002fc200c00bf07fb002fc202400bf083b002fc203c00bf0025002fc205400bf0819002fc269c00bf0a01002fc159c00bf011b002fc0b2400bf01ad002fc06bc00bf0161002fc057c00bf07f5002fc213400bf068f002fc20d400bf01890419400260022000980098002610560009851d80026105a00098512800260012005f82398017e0122005f804a8017e010e005f82628017e095e005f81f78017e081204128004c20ac00130a3b0004c129c001304a50004c004c001307410004c1f840013014f0004c04040013081b0004c205c001308110004c202c001308050004c054c001303d10004c003c001301030004c0464001302110004c20b4001306430004c0044001300ab0004c126c0013048b0004c0324001301510004c28940013049d0004c017c001303ef0004c048400130009008bc269c022f0819008bc2054022f080f008bc2024022f0803008bc00fc022f0499008bc095c022f0255008bc094c022f0127008bc229c022f01170096c17fc025b05e50096c1804025b064d0096c135c025b075d0096c0e04025b007d0096c06d4025b04370096c109c025b03db0096c1354025b06470096c039c025b01b10096c05ac0075011783728045e1012011784018045e024e011784328045e0ff6011781f78045e09260117824d8045e14760117836e8045e13220117841d8045e0ff2011784318045e10020117843c8045e07020117821b8045e084e011781f08045e09ce011782098045e0dfa011780738045e077a011781908045e022e012d8427804b60c6e01388093c0fbc024f04930093c126c024f0a3b0093c182c024f05e90093c1834024f053d0093c2644024f03810093c10dc024f04270093c0f84024f053b0093c104c024f00e70093c2414024f033b0093c005c13a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x98512800260dba0009837280026094a0009825380026105a0009841580026147600098009800260916000983a08002607a2000983f08002602a6000980a880026029e000980808002610360009840b8002610220009840580026100a00098007800260192000980088002601560009801f800260012004d8246801360392004d80e28013602ca004d8259801360956004d82588013612b2004d826580136098a004d8433801360422004d8081801360ff6004d822b801360ffa004d843280136107a004d8401801361012004d840780136102a004d840c80136134e004d82b3801360236004d815c801360592004d80d580136009a005f82398017e010e005f82098017e081204ae8026c2724009b) (ReplayFast.packedGroup 2 0x2704a30009c2954002705df0009c28ec002700270009c0964002707310009c19b4002702370009c01a41359001181278004609460011810880046023e001183d680046055600118137826b2001f08290007c209c001f08250007c208c001f06d70007c1b7c001f04a90369400260232))))
def a9 : List (Nat × Nat) := [(4,0x1c507f03cc19c09e), (7,0x1c4079832018a084), (8,0x1dac2fc10107f03040fe07102780ec06e01f), (9,0x1c0c2e010107983c0182071037013c092030), (31,0xfd07983c419a0c1)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd80278272a00df04710037c18fc00df02d50037c128400df09c5003740326023200c9800480326104600c9824580326002200c980268032608aa00c982e08032604de00c98340803260c6600c981a08032600be00c9816a80326104a00c9835b80326144a00c9828980326081200c980558032609f600c9802380326019200cd823480336139e00cd82478033603d200cd837e8033607d607e08064c0024019308230064c122c019300110064c0134019308250064c1adc019303410064c144c019300ab0064c13ec019300470064c1024019301190064c1154019305c10064c09bc019309970064c1d540193047f0064c017c019308270064c0a34019302d50064c20a4019306c50064c1d440193011f0064c1bb4019306e70064c1b7c019306e50064c1ad4019303290064c0cbc019304750064c1a4c019303010064c11bc019303430064c15cc0193090f0064c1ca40193094b050a402ae0d3e0a58802fc20a400bf06c5002fc209400bf06b7002fc208c00bf0751002fc265c00bf0473002fc024c00bf008b002fc021400bf03c5002fc16f400bf04fb002fc144c00bf069f052c401360232004d816a801360936004d8004801361052004d836280136104a004d835b801361046004d83a880136132e004d841380136023e004d8371801360dc2004d836f801360422004d801580136049e004d80e7801360f5a004d815f801360592004d81668013605a2004d80d680136131e004d80268017e08e6005f80498017e0792005f81e28017e08fe005f812c8017e0e62005f81238017e047a005f83398017e106a005f84c18017e109a005f822a8017e134e005f840c8017e102a005f84078017e1012005f82738017e070a005f81bb8017e099a005f84a48017e0472058a8026c0464009b024f0026c073c009b02110026c00ac009b00090026c209c009b08230026c047c009b02d50026c1eb4009b02c90026c06bc009b01ad0026c0b34009b02cb0026c0afc009b02b30026c0ae4009b028d0026c126c009b08290026c1b14009b08250026c1adc009b07510026c265c009b0a3b0026c1bb4009b06eb0026c1ba4009b07d90026c284c009b00790026c11bc009b06010026c17f4009b06670026c11ac009b00470026c013c009b004b0026c0e8c009b03970026c013400bf047f002fc0db400bf003b002fc00f400bf094d002fc096400bf0731002fc05bc00bf05eb002fc14f400bf0673048d4013605aa004d8250801360936004d81e480136078e004d837f8013608ba004d80268017e0a2a005f819a813f2009b049f0026c1224009b024f0026c0b54009b049b0026c1ba4009b06e70026c1274009b07c10026c1cbc009b048f0026c193c009b043b0026c2284009b04950026c191c009b023d012e40046001200118414800460d8a00118412800460d6e00118411800460ea2001184cb80046147600118413800460232001184e4800460db60011836c800460dba0011836b800460dca00118259800460956001182618004612b200118108800460ff6001184328004610060011840480046101e0011840a800461032001184d38004614aa001182ef80046009a0011802f8004608fe001183b3800460792001181e3800460dfe001182628004601560011826380046002200c980e580326059600c983e0803260e5e00c9832780326016200c984d680326137600c980f680326095e00c9842380326066a00c9842d8032603ba04ac8058c193c016306e50058c28ec016304b30058c1b74016304ab0058c2564016307fb0058c2194016308030058c20240163080f0058c2054016308190058c2724016306db0058c1b64016306d70058c079c016301db0058c12b40163085b0058c0cd4016308470058c07bc095d00ab851d802ae007e00ab80558132a00bf0119002fc002400bf0823002fc209c00bf0997002fc209400bf0751002fc1adc00bf0829002fc1b1400bf004d002fc28ec00bf04c3002fc084400bf011f002fc017c016304c70058c00fc016304cb0058c18fc0163028d0058c02ac0163038b0058c0e1c016303810058c12d4016304b70058c28f4016304b90058c095c016309490058c029c016300b50058c033c016302bf0058c24640163090d003c402ae051a00ab835b802ae0ea200ab849b802ae147600ab808f802ae078e00ab837f802ae094600ab8229802ae098a00ab8264802ae137600ab8137802ae095e00ab8157802ae066a00ab84df812b200bf0119002fc002400bf0823002fc209c00bf0997002fc209400bf0751002fc1adc00bf0829002fc1b1400bf004d002fc28ec00bf04c3002fc084400bf011f002fc126c00bf024f002fc02c400bf02d5002fc1eb400bf063f002fc0afc00bf02cd002fc02ac00bf04b7002fc017c019303c70064c1bfc019304c50064c072c019309bb0064c1be4019302590064c12bc019304910064c125c0193030103a3402c6049e00b1824d802c60d8a00b1851d802c6099600b18506802c611ca00b18262802c6099200b180e5802c605c200b18137802c60de600b18165802c6059a00b18397802c604b200b18248802c6092e07b48055c093c0157049b0055c28ec015704a10055c0b54015707ad0055c091c015707bb0055c0b34015702590055c1a04015701c70055c072c015704c90055c1f84015704c50055c0fe41421004d8372801361476004d8259801360dba004d82558013612b2004d83fd8013610ca004d8401801361012004d840780136102a004d840c80136134e004d852a801360bbe004d82618013608e6004d849b801360792004d81e280136098e004d823f801360946004d8127801360022004d815f80136059a004d802f80136096e004d84d080136009a00ab812c802ae039600ab8262802ae141a00ab822a802ae099600ab8264802ae0d0207ba8026c125c009b024700264017e08fe005f851d8017e070a005f81bb8017e096a005f851e8017e129204b88026c28ec009b04cb0026c2834009b09f90026c1314009b040d0026c0224095d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8290064c2724019306db0064c1b64019306d70064c032401cf07230073c1cac01cf04fb0073c144c01cf00470073c180c01cf00610073c272c01cf006f0073c07cc01cf01ff0073c211c10b500c9800480326002200c9824580326009a00c9802f803260a8e00c983728032609ba00c984c8803260ff200c9843180326100200c9840380326101a00c98409803260bb600c9842a80326134e00c9808c80326104e00c981468032605aa00c9841180326023e00c984e4803260db600c9836c803260dae00c9822a803260b8200c983408032604de00c980648039e00c200e780668039e01b600e784238039e10b600e783048039e03fe006e806dc0a3401b7063f006dc082c01b7075b006dc0b44055d) (ReplayFast.packedGroup 2 0x19300090064c00440193048b0064c01340193005f0064c151c019306e50064c1374019309910064c1fe4019308630064c2004019308070064c2034019308130064c176c019308550064c269c019301190064c209c0193028d0064c0b54019308250064c1adc019308230064c1d44019309970064c047c0193))))
def a10 : List (Nat × Nat) := [(8,0x7f03cc19c0cd060827803e010), (38,0x3f81e60ce06082780fa071027813003e011), (47,0xe203cc19c0c1027008403e011), (55,0x38183cc0fe07d03881700760370100074034014), (85,0x1c408083cc1c20b8050027413201c), (88,0x79830414207903081740b2010), (100,0x1fc0f3070833819a0c104f01f40e201f), (102,0x8003f81e80ae03e01b808003e01a), (109,0x3f810007f03e81d80e805b01f00ec03e01d)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13982df804e6007e013981c5804e6070e013981c0804e60b86013982ae804e60ae60139851e804e60b0a01398169804e60c5e01398505804e60b820139824a810fa026708250099c208c026707510099c265c026708290099c1b14026706b70099c128c026703c50099c11cc026703c70099c1d9c026708270099c047c026702110099c00ac026700f10099c0b5c026702d30099c04cc027305c7009cc28e402730381009cc0cd4127101338015804ce104a01338411804ce0ea2013384cb804ce105201338362804ce0d6e01338251804ce078a01338239804ce078e013383b3804ce104e01338374804ce0dce01338391804ce0e5601338099804e614220139821f804e60e7201398247804e6092a013983f0804e60272013b828b804ee09fe013b8509804ee008e013b8318804ee0c06013b803f801620273002b009cc28ec0273038b009cc0e1c02730381009cc04e4027704e9009dc143402770509009dc142c02770631009dc029c124901398015804e614260139803e804e6123a01398481804e6002e05528099c209c026708230099c173c026705010099c1464026703870099c289c0267001702bc404c60dd201318373804c60b8e013182e4804c6085e043e8078c1b1401e306eb0078c1b9c01e300cf0078c1c7401e303e902214033e042200cf808f8033e0ba200cf81c58033e070e00cf81c08033e0aca00cf82bd8033e0b1a00cf812b8033e129200cf805a8033e019e00f1815f803c6122e00f1803c803c60226090c8064c0044019300090064c20a4019306c50064c2094019306b70064c208c019307510064c265c019301190064c209c0193011f0064c032401e300f10098c128c026302e10098c0b6c026303c50098c2554026304730098c0cec0263033f0098c28340263051b0098c140c026305c30098c1754026300610098c011c026306310098c180c02630a110098c1f640263048f0098c01fc00b100f18064803c6093600f18008803c6001200f184cb803c6023200f18413803c6104600f1808f803c6105200f18412803c60db600f1836c803c60dae00f18078804c6141a013183aa804c60b860131840f804c613520131823f804c6042201318015804c6049e013180e7804c60bbe01318400804c6100e01318406804c61026013182ed804c6130201318093804c604b201318130804c6059a013184a8804c601f602aa8093c0464024f024f0093c0844024f00090093c208c024f08250093c209c024f08290093c04bc024f01af0093c1b8c024f06df0093c19f4024f08370093c04c4024f02cd0093c1cc4024f01270099c19b410910131808f804c60dc20131836f804c6055601318138804c601f601318425804c612a201318424804c604c20131833681cc2025f011f0097c06d4025f02c90097c0aac025f00fb04a84049e0dc6012783708049e035a012780d78049e0ce60127833e8049e106e084a8078c032401e3049b0078c004401e300090078c20a401e306c50078c046401e308270078c208c01e3011f0078c049c01e302110078c00ac01e3024f0078c073c01e3012f0078c172c01e309550078c239401e306330078c09bc01e302ab0078c0b2401e302cd0078c0b3c01e301ad0078c06bc01e307b30078c03c4026302590098c1cc40263067d0098c19cc130500f1823f803c601e20131806f804c601d6013182af804c60b0e013182ba804c6085201318352804c606ae03688097c0044025f01270097c00ac025f01190097c0844025f00090097c209c025f08230097c047c025f08250097c024c025f012f0098c1f04026307cb0098c088c026300fb003c404be0022012f8049804be024e012f80e7804be0232012f8127804be0056012f8108804be0192012f851d804be0916012f8004804be104e012f8411804be023e012f8414804be104a012f824e804be025a012f8137804be04e6012f8138804be01f6012f803c804be00fa012f80da804be0446012f815c804be035a012f80d7804be0e5e012f8156804be051e012f8097804c609ca013184728138a025f064f0097c198c025f04910097c1224025f04870097c2274025f089f0097c2284025f02030097c191c025f05e10097c1ddc025f016d0322404b60126012d8015804b60422012d808f804b60fa6012d8379804b60c02012d8030804b600ce012d8089804b60572012d83a7804b600f2012d8248804b60c9e012d8101804b6009e089c8093c0324024f00110093c0024024f08250093c1adc024f09970093c28ec024f01190093c209c024f08230093c047c024f09930093c20a4024f09c90093c1bb4024f06e90093c1b6c024f06d90093c1b5c024f06e50093c1374024f05470093c017c024f05c30093c16f4024f09910093c2394024f02070093c0764024f07f90093c1704024f08630093c18cc024f026f0093c2004024f08070093c2034024f08130093c176c024f08550093c269c024f01250093c077c024f01db0093c216c024f08470093c0a44024f00670093c0abc024f09cd0093c2444024f046b0093c03dc024f0a3d0093c0e5c024f03450093c1574024f00f10495404960426012583b7804960596012583418049600a202aa8090c079c0ed500c9800880326001200c984cb80326091600c9808c80326104e00c9841180326023e00c9841480326104a00c984e4803260db600c9837280326094200c9816a803260c7e00c9814680326009a00c9826e803260a8e00c984c8803260ff200c9843180326100200c9840380326101a00c98409803260bb600c9842a80326134e00c9802f803260192012182de80486040e012180ec8048613760121828980486022e0121827d8048601da012184238048603da012180338271a022f06c5008bc1adc022f06ed008bc1b9c022f06dd008bc1b94022f0335008bc1a7c022f07d7008bc1f8c022f06b5008bc11bc022f0323008bc2754022f06910381403b60db200ed836b803b601ce00ed842d803b603ba00ed813981c5201cf04a10073c078401cf06890073c07dc0ea5) (ReplayFast.packedGroup 3 0xd3812480a6201a304730068c284c01a300790068c143401a300470068c0cd409e500cb84138032e051a00cb81088032e104600cb808f8032e04ae00cb83d78032e057e094c8053c047c014f049d0053c1374014f05470053c170c014f055d0053c15cc014f05850053c18fc014f028d0053c18bc014f00a70065c02d401970a0b0065c2464019700cb0068c018c01a302bf0068c034401a700d3009cc1c04027306fb009cc26cc02730909009cc092402730243009cc000c115101338064804ce002201338004804ce105201338362804ce104a0133835b804ce1046013383a8804ce132e0133851d804ce023201338413804ce023e01338374804ce0dce01338251804ce0ece013381e3804ce0266))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa783728029e126e00a7801f8029e071600a781c38029e070200a781c68029e08e600a7851e8029e014e00d381088034e01e200d3831f8034e051a00d380658034e09ae00d3829e8034e132200d383fc8034e10c600d384008034e10f200d384078034e102a00d3840c8034e134e00d380688034e053a00d3815c8034e13ca00d383438034e0ad2) (ReplayFast.packedGroup 1 0xa7823f8029e026600a780648029e002200a780048029e105200a783628029e104a00a7835b8029e104600a783a88029e132e00a7851d8029e023200a784138029e023e))))
def a11 : List (Nat × Nat) := [(83,0xfe07983c419c0cd06082c413c01f), (100,0x7f03cc19c0cd06082780e201f), (101,0x71015c08003f81f409e030017808003e00e), (103,0xfc07983041760b705882780fe07c038013c076037018008003e00e), (104,0x11e079830415c0a104f017807c03b01b80b803e00e), (115,0x1c008003e81e80c205502800f0040019), (118,0x36d1abc1e60e004001fc0fa07a03081780a003e01e00dc040019), (120,0x2000f306683041760b705882780fe07c038013c076037018008003e00e), (139,0x7e03cc1c00c105f02ec16e09d04c82000c205e02800f804001f), (144,0x8003c81d80c205e02800dc03e019), (146,0x70307f03e01e60e004001fc0f207603881840bc05802800f8070020), (147,0xeac6ed07f03cc19c09e04001c40da05002780c003e00e), (150,0x1fc0e005d827810007f03e01d80e4071030816409e04c01d80dc03e011), (151,0x14f07f02ec16e09e04001fc0dc05e01d80dc03e00e), (152,0x10007983b41c00b805881e00e0060), (153,0x7f03cc19c0cd060827810201f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5330064c03140193063f0064c0a34019302af0064c0b2c0193072f0064c1f3c019301ed0064c141c019308470064c0cd4019300ed02754031611ca05348038c28ec00e304b10038c14bc00e301cd0038c27d400e308030038c202400e3080f0038c205400e308190038c272400e306db0038c1b6400e306d70038c01c4018b028d0062c0a44018b05350062c211c018b003f0062c14c4018b07cb0062c077c018b01db042d401c613ea00718401801c6101200718407801c6102a0071840c801c613920071836d801c60db20071836b801c6055e0071838a801c60596007180f3801c603be007180ed801c60e5e00718275801c610b60071819a801c6108e007180f78141a002300090008c20a4002306c50008c2094002306b70008c208c002307510008c265c002301190008c209c0023011f0008c004400e300c90038c04cc00e300710062c0f24018b03c70062c1bfc018b04730062c029c018b003f0062c114c018b00c5009cc170c027305bd009cc17040273028d009cc26ec02730207009cc09bc02730513009cc0abc02730335009cc26fc09f500c5800480316104a00c58411803160ea200c5835b80316105200c5836280316132e00c5803880316078e00c5800880316019200c5809980316079200c5837f80316014e00c5822980316007e00c5823980316023200c5841380316023e00c5810880316018a0139819a804e601e201398111804e605720139809c804ee0fde013b8137804ee0b92013b82ea804ee13760518809cc1b6c027306d9009cc1b5c0273028d009cc0a44027309a9009cc172c027305d5009cc207c02730801009cc07340273070d009cc177c02730807009cc077c027301db009cc29540273080d009cc211402730813009cc21640273084102ed403c6005600f18108803c6023e00f184e4803c60db600f1836c803c60dae00f1803d803c6142600f1803c803c60c0200f18033803c6022600f1828a803c60a3200f1807d803c6009e00f184c8803c6108e00f180e6803c60e2a00f184e8803c603be00f18401803c610b600f18404803c6103200f1840a8203a018b01190062c0024018b08230062c209c018b00110062c04cc018b08290062c1b14018b09970062c2094018b06b70062c1d44018b00710062c1bfc018b03c90062c11cc018b00c90062c0f1c018b00a70062c00fc018b04530062c02dc018b002b0062c0844018b011f0062c1bb4018b06eb0062c1ba4018b05030062c1404018b04fd0062c18fc018b028d0062c18cc018b06810062c09bc018b01cd0062c1dbc018b02af0062c1f9c018b02b90062c0b3c018b02d10062c1f84018b007b0062c01e4018b027d0062c0a64018b03ed0062c11bc018b046b0062c1254018b04970062c0e8c018b03970062c27ec018b036f021c402de005600b78108802de023e00b78023802de00f200b78111802de057200b7805b80316055e00c58146803160b9600c582ea80316039a0120805bc1b6c016f06d9005bc1b5c016f06e5005bc09bc016f0273005bc1724016f05d5005bc20bc016f054d005bc138c016f01cd005bc1cbc016f063f005bc0a34016f05df005bc2644016f00e7005bc07b4016f0a55005bc1fe4016f0845005bc218c016f0859005bc2004016f0841005bc201c016f05db005bc204c101900a782398029e023200a780048029e104e00a784118029e023e00a784128029e0dc600a7836d8029e0db200a783708029e0dae00a783728029e0b7e00a782a58029e09c200a782e38029e042200a780158029e132200a780e68029e0ff200a784318029e100200a784038029e101a00a784098029e0bb600a78053802de0b9e00b78224802de0ba200b7831f802de051a00b784dd802de0a2e00b7819a802de09fe00b78023802de01ce00b7803c802de108200b78111802de057200b78386802de0e5e00b783f7802de055a00b780ee802de03da00b78138802de04a600b7842c802de107200b78422802de109605dc8053c152c014f06e50053c1384014f09910053c1fe4014f08630053c2004014f08070053c2034014f08130053c176c014f02110053c11cc014f011f0053c1b8c014f06db0053c1b64014f06e10053c1b5c014f026f0053c0484014f04ff0053c0cd4014f05170053c0184014f0a130053c1e04014f02230053c0ae4014f01df0053c076c014f072f0053c1fbc014f02ab0053c2104014f01ef0053c0a3c014f02550053c2164014f08390053c2114014f084b02ee401c6026600718064801c6002200718004801c6104a0071835b801c614760071808c801c6104e00718411801c6023e00718414801c608fe00718053801c60b7e00718108801c6005600718069801c6000600718067801c601e200718506801c611ca007181e0801c60b8e007182e7801c6039a00718137801c602420071827f801c600820071828b801c600c200718509801c611f60071803e801c60b120071801e801c606ee0071800b815da008304710020c10340083069f052b4000e01a6000380158000e04220003823f8000e1476000384138000e10460003808f8000e104a000382508000e051a0003809c8000e06ee000381be8000e0aee000382b08000e029e0003800180106066a013a8001c183c0007028d0001c18fc000704e10001c152c0007011f0001c1274000705170001c018400070a130001c005c000700cd0001c02040007007d0001c0314000700710001c01b4000707170001c25ac000700410001c1824000701f30001c02dc0007000304514053e0ac2014f83178053e0056014f81088053e09fe014f80238053e00f2014f803f8053e0166014f815c8053e12a6014f807c81fba02770471009dc209402770823009dc1d4402770997009dc20a4027706c5009dc1adc027703c5009dc034c027700ab009dc171c027701cd008b404e6019605888069c20a401a706c50069c209401a706b70069c208c01a707510069c265c01a704730069c024c01a7008b0069c021401a703c50069c171c01a704ff0069c02ac0a2d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3b824a800ee0192003b80e4800ee000e003b802e800ee02fe003b815a800ee0076013380be804ce035207f08038c047c00e300710099c28340267033b0099c0cfc026703410099c14d4026705070099c13ac0267063f0099c0a34026706310099c180c026702af0099c0ad4026702cf0099c0b44026700c90099c127c026706810099c2314026707a30099c09ec026707e10099c12440267048f0099c0fac0df900c9827580326147600c98258803260dd200c98373803260a6600c98508803260e7200c98247803260fc200c980038014a00e309f50038c200c00e308090038c203c00e308150038c206400e30a3b0038c12c400e3011f0038c272400e306db0038c14bc00e301cd0038c01c40193) (ReplayFast.packedGroup 2 0x99c093c026702570099c14c4026705230099c114c0267038101e3400ee0a66003b851d800ee0962003b835b800ee0dd2003b8373800ee141a003b83aa800ee0676003b819f800ee0682003b8508800ee0a6a003b823f800ee0a0e003b8275800ee0e72003b821f800ee091e003b8301800ee0fc2))))
def a12 : List (Nat × Nat) := [(1,0x1c407983c01820b104f02000fe07d038013c03e011), (8,0x3f81e60ce066830413c01f), (29,0x1e60e1066830417c0b7050827810007f03c017809e03b01c00dc04001e), (32,0xe203f41e60cd05c028013a099), (56,0x1fc0f306f03341820bb05c028413c08003f81d80bc04f01d80dc04001e), (83,0x10107f03cc1e00e0067030414209e04001c003e011), (91,0x3f81f80f8079838013c08003f813c076037010007c032011), (98,0xf9079838019a0c105d82780f801e), (100,0x11808003cc1c20c105c027813007801c008003c014), (105,0xe203cc1e00c1038008403e011), (120,0x8f03e01e60e005d82dc13c09c04001fc09e03b01b808003e011), (153,0x7c83cc1820be05e02e013c07f037813c08001e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d8299802760d7a009d811380276013a009f804f802960fe200a58127802960a6200a5845880296091e00a581ff8029607fa00a583f0802961166052e804fc2094013f0533004fc1af4013f09f5004fc200c013f0809004fc203c013f0815004fc2064013f06e9004fc1b9c013f0205004fc2804013f052f004fc07fc013f03fd004fc141c013f00ab021e40276053e009d841380276051a009d825080276052e009d8248802760532009d841180276104a009d808f80276058a009d83f78027601f6009d809e8027613ea009d8401802761012009d840780276102a009d840c80276134e009d827580276013a009f82b38027e0f5e009f85008027e0c9e009f830280162013b0993004ec20a4013b066f004ec0924013b0881004ec1484013b0469004ec180c013b06c7004ec141c013b0301019440266134e0099824e802660d1200998343802661402009982b382782012f0119004bc0024012f0827004bc0a34012f0011004bc14a4012f02d9004bc18ec012f052d004bc208c012f011f004bc2094012f0473004bc0264012f06ab004bc1abc012f06bd004bc1aec012f0533004bc13ac012f009b004bc027c012f0097004ec1244013b04b1004ec141c013b02ff01944026608e60099808c8026600120099841380266051a00998008802660a520099816c802660c7600998411802660c5a0099829680266023e0099841480266104a00998376802660dce0099837280266005a00998258802660076009982978026601460099851880266013a009981028026609d6009983648026605fe0099834f8026612c20099835a8026611ce009984b2802660922009984748026611c2009983548026601360099818d802660a3e00998290802660a66009982478026607fe00998070802660fc2009984c680266038a009981138086a00770009001dc004400770529001dc00b4007704b1001dc11cc007704a1001dc14b40077048b001dc20a400770119001dc2894007706e3001dc1b6c007706dd001dc1b94007703f1001dc00ec013304eb004cc025c01330507004cc1b2401330409004cc1f14013302ff004cc1f2401330791004cc0ca401330323004cc1a8c013308af004cc1c0c013303e5004cc10c40fa1003b81f8800ee0926003b8413800ee051a003b8294800ee05b2003b8250800ee13ea003b8401800ee1012003b8407800ee102a003b840c800ee0c76003b8411800ee0c5a003b808f800ee104a003b84e4800ee0db6003b836c800ee0dae003b801d80266013200a5805280326092200c980ff8032603e600c983c880326082e00c984238032608a200c981fd8032610b600c98299803260fc200c9813980326118a00c9816781fba014b03f10052c0a34014b05290052c0b64014b04a10052c27d4014b08030052c2024014b080f0052c2054014b08190052c269c014b063b0052c18b4014b011f0052c026c014b05330052c1144014b05310052c02940193098d0064c0a7c019302c50064c25c4138500a5836e802960dca00a5823f8029601de00a5847c8147a0137026f004dc1e8c013702d103f740266092600998209802660822009982488026607f6009981fe802660fc20099829980266118a0099815281e8a00770507001dc02ac0f89002d8239800b6014a002d804c800b6013e002d8297800b60a0e002d8275800b60812002d834f8295a002301190008c0024002308270008c208c0023011f0008c20a4002308250008c289400230a3b0008c265c002307510008c1adc002306c50008c0044005b04b10016c14b4005b002d001dc00ec01370473004dc24dc013703c9004dc0f1401370531004dc11fc0137024f004dc073c0137009b0064c14d4019300a10064c1154019305330064c09bc019100a1829a80286147600a18258802860a6200a180e780286049e00a184fa80286100600a1840480286101e00a1840a80286103200a184d3802860dd200a18373802860a5e00a1822e80286040a00a18050804e6093e013983d7804e609d601398166804e60e6201398009804e6092a013983f0804e607fe043a804dc11cc01370a3b004dc12c401370825004dc1adc01370a0d004dc14bc013700a1004dc026c027304eb009cc01040a0d003b83a8800ee0d6e003b8016800ee1476003b8258800ee0d8a003b808f800ee00760139849b804e60792013981e2804e60a620139823f804e6049e013980e7804e600e201398137804e601920139829a804e6141a01398297804e6040a01398379804e6059601398166804e60e5e0139812c804e609220139824b827f20193047f0064c28ec019304b10064c12840193063f0064c0a34019306810064c0ac4019307f30064c0b34019305210064c1cc4019303850064c08e40a3d0071851d801c60962007180e7801c6049e00718299801c6137a0071822a801c60a5e00718102801c60f5e00718165801c6059a00718386801c60e6200718247801c6092a0a348016c28ec005b04b10016c1b14005b011f0016c1ba4005b06e70016c128c005b07670016c0f1c005b00710016c14cc005b043f0016c1254005b00c50016c0b54005b05310016c02f4005b03870016c0e04005b051f0016c1484005b05230016c18bc005b002d0505403160dd600c5848a814d200e302d30038c0b7400e305350038c28340a5d003b84fa800ee1006003b8404800ee101e003b840a800ee1032003b835b800ee023e003b801d801c6040a00718500801c60a5e00718506801c606760071819f801c606820071829a801c60a0e00718275801c60c7e00718146801c603fe00718344801c60c1200718318801c6052e0071814d801c605a200718064801c604de07ee801dc27d400770803001dc20240077080f001dc205400770819001dc28ec007704b1001dc1b14007706b7001dc1d44007709c9001dc1b6c007706d9001dc1b5c00770071001dc09bc007700f5001dc09cc00770533001dc00ec018b052f0062c0314027301cd009cc04cc027306f9009cc07dc027301ed009cc211c10b5) (ReplayFast.packedGroup 4 0x1dc14b400770119001dc002400770825001dc20a400770097001dc0eac00770523001dc095c00770823001dc0e3c00770827001dc0a3400770011001dc14a4007702d9001dc27d400770803001dc20240077080f001dc205400770819001dc18ec0077062d001dc047c0077013d001dc0b14007707ef001dc1ebc007700fb001dc081400770a01001dc14bc007701ff001dc193c00770657001dc00ec013b0507004ec0274013f0337004fc016409d50097808c8025e0012009784138025e051a009780088025e0a520097816c8025e0942009784fa8025e1006009784048025e101e0097840a8025e10320097831d8025e1046009783168025e0a5a009782688025e0a3a0097808f8025e1052009784128025e012e009f845c8027e027a009f814f8027e058a009f83f78027e01f6009f804c8027e052e009f814c8027e013a009f804f802960f5e00a5810280296140200a582978029603fe00a58327802960cae00a5828380296066e00a5802c813aa013f0497004fc27d4013f0803004fc2024013f080f004fc2054013f0819004fc269c013f06dd004fc1b94013f0499004fc093c013f0257004fc159c013f0531004fc148c013f0249004fc1484013f06c7004fc0dec013f0357004fc0d9c013f0373004fc0dd4013f0699047b40276053e009d841380276051a009d825080276052e009d8412802761046009d808f80276058a009d83f78027604de))
def a13 : List (Nat × Nat) := [(8,0x1fc0f3067033418209e), (22,0x1c4079833417009e020808403c011), (29,0x2820fe079833819a09e03e81d00ba01e), (56,0x2020f3060827810007f03c01c409e03e01d80c004001e), (75,0x7f03cc19c0cd05f02780fa01e), (76,0x6af0bf03f81e608003f81f40ea04f01f00dc044012), (77,0x10007f03e81e80f205c02780f8078037), (80,0x10107f03f01e60f0070030417009e04001fc09e03e01d80c004201e), (98,0x8003e41e60cd05d82780f801e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1190039c169c00e702110039c002400e708290039c1b2c00e708270039c208c00e7011f0039c264c00e708250039c289400e706e30039c1b8400e704970039c10a400e704410039c108c00e7056f0039c1d7c00e705ab0039c268400e7024f0039c028c00e704470039c16a400e701cb0039c029400e70073005cc088c017302cb005cc09a401730225005cc0ab4017302ab005cc096401730113005cc03d4017300fb005cc03e40173047f005cc035c017300e5005cc247c01730581005cc156401730467005cc0eac0173034503b6401ce0b52007380e5801ce04220073810d801ce0f8200738039802e6012600b98047802e60a1e00b9825f802e609ee00b9817f82582014b09a70052c047c014b09c90052c1b8c014b06db0052c1b64014b06e10052c1b5c014b06df0052c123c014b07bd0052c1254014b025d0052c0b34014b02ad0052c0aac014b028f0052c0a44014b00f50052c09cc014b02710052c20d4014b08470052c2134014b085b0052c184c014b06530052c1954014b0651044d4028e0b5600a381278028e0ade00a382a18028e0dca00a3826c8028e132200a383fc8028e10c600a384008028e100e00a384378028e102a00a3840c8028e134e00a381088028e023e00a383718028e0dc200a3836f8028e08b200a382d68028e092600a383198028e04de00a381558028e057a00a381618028e059a00a381678028e0f6600a3805180296091e00a58052802e604b600b9812c802e6045a00b98246802e6039e00b98426802e6082e00b9825f802e6106a00b9819c802e6051e00b9805c803160a1e00c5803081de2014b04930052c1bb4014b06e90052c1b64014b06dd0052c11fc014b00eb0052c035c014b00e50052c12fc014b05810052c1564014b03f10052c0eac014b03450052c1ae4014b04170052c0e5c014b07970052c0cf4014b046b0052c0c14062500a382d68028e0f6600a382b78028e0a8600a383728028e09b200a384c88028e0ff200a384318028e100200a384038028e10de00a3840a8028e103200a384d38028e0dc600a383708028e0dbe00a3813b8028e0e2600a381168028e0c5200a384268028e106a00a381478028e017200a383bc8028e018200a382378028e00c200a380758028e0a1e00a3825f8028e067207c8804fc1b2c013f06eb004fc1b9c013f0443004fc0fa40e39009d8008802760012009d8414802760dd6009d8373802760946009d804e8027e0b5e009f83658027e0886009f81f481c72013b04a3004ec00ec013b0011004ec0464013b0009004ec209c013b0823004ec047c013b0829004ec2094013b06eb004ec1ba4013b06e7004ec18b4013b063b004ec0b94013b02e3004ec0b7c013b0043004ec1af4013b0915004ec10fc013b043d004ec1ce4013b05d1004ec172c013b041b004ec123c013b03fd004ec1f84013b0565004ec281c013b000b004ec0234013b0047004ec0154013b013d004ec01fc013b0137004ec0384013b05c3004bc15ec012f0427004bc1b1c012f0211004bc24d4012f002b004bc00cc012f04cb004bc1634012f075d004bc0e0c012f0061004bc146c012f0357004bc0c0406cd004383758010e0dce004382e48010e0baa004382038010e0d960442801dc004400770009001dc20a400770827001dc208c00770119001dc14a40077052d001dc00ec00870043004bc128c012f02df004bc03140a650043829a8010e13ea004384018010e1012004384078010e102a0043840c8010e0a52004383168010e023e004384e48010e0db60043836c8010e0dae004380218025e044e009781328025e0506009781628025e012e009d829780276040a009d804e8027e0922009f82068027e11b2009f85188027e042e009f810a8027e0396009f82988027e088a009f82998027e04de009f80ed8027e03be009f83f78027e10b6009f81488211a013b0535004ec1b2c013b07b5004ec1e64013b0497004ec10a4013b0531004ec1484013b024f004ec072c013b00e9012c4025e0a6a009783658025e13ea009784018025e1012009784078025e102a0097840c8025e134e0097808f8025e0dd6009783738025e0dc6009783708025e0dbe009782038025e0886009783cc8025e088e009782988025e0a66009781278025e04de0097804e8025e012e009f813e8027e0f66009f81478027e045a009f841a82132008705350021c1b2c008705290021c18ec008708d30021c04d400870043004fc12c4013f009f0051c14bc014704070051c1ed4014707990051c10a4014705310051c03a40a41009f80518027e1462009f82758027e081a009f817f82582013b0535004ec1b2c013b009d004fc27d4013f0803004fc2024013f080f004fc2054013f0819004fc269c013f011f004fc2724013f06e3004fc1b6c013f06d9004fc1b84013f06d7004fc1b7c013f0097004fc0a3c013f0291004fc20d4013f0847004fc0aac013f0273004fc09c4013f085b004fc1a2c1099009d829a8027613ea009d8401802761012009d840780276102a009d840c802760dd6009d837380276040a009d8500802760a5e009d834280276080e009d829980276088e0442804bc14d4012f07ef004bc0ab4012f026f004bc0814012f0533004bc14bc012f04470062400ee13ea003b8401800ee1012003b8407800ee102a003b840c800ee0a5a003b8268800ee0a3a003b8008800ee0a52003b808c800ee0012003b8413800ee1046003b808f800ee1052003b8412800ee05b2003b804b800ee071e003b81cc800ee0756003b81cd800ee0a46003b804e800ee058a003b804c800ee0012003b808c800ee104e003b8411800ee023e003b8008800ee0a52003b816c800ee104a003b804b800ee071e003b8414800ee0732003b81cd800ee0756003b8291800ee013a003b814f800ee051a003b8250800ee0c76003b801d80a5a013b0827004ec14a4013b063b004ec208c013b062d004ec20a4013b08d3004ec04d4013b002d004ec0374013b00d5004ec12c4013b0531004ec248c0a41) (ReplayFast.packedGroup 3 0xa5824880296080e00a58206802960b5200a5828780296011200a5803080296014600a582d580296088a00a582d68029604de00a58052802e60e5e00b9810b802e603b600b980ef802e610b600b98423802e6052200b983f7802e6057200b98447802e603420a128052c09bc014b06330052c18f4014b00610052c0844014b011f0052c0884014b02230052c0b2c014b02850052c1fb4014b006d0052c284c014b07330052c1fbc014b06070052c17e4014b00310052c013c014b029104b74028e042200a380e58028e042a00a381118028e059608e28039c004400e705430039c1b9400e704d90039c264400e707f90039c218c00e708010039c201c00e7086f0039c205400e708190039c00ec00e7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x73801d801ce00220073808c801ce001200738413801ce10460073808f801ce105200738412801ce13920073836d801ce0db20073824e801ce0dae00738372801ce0b5e007382a1801ce09b2007382d3801ce0d96007384c8801ce0422007383fc801ce10c600738400801ce100e00738437801ce102a0073840c801ce013e00738039802960f6a) (ReplayFast.packedGroup 0 0x1ce013a))))
def a14 : List (Nat × Nat) := [(29,0x1fc0f3067033413c01e), (33,0x8003e01e60cd05d81f00f0060), (57,0x3f81e60ce06682780f8040), (75,0x8f03f01e60f106682ec13c09803f81f00b004f01f00ec05802000f806402c008), (78,0x3f81e60ce066827810207c), (79,0x2000fd079833417607c), (81,0x1fc0e005b82000fe071030817009e03e01b808003e01a)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9784588025e10960097821f8025e0e72009782478025e07fa009784248025e092a0097820d8025e0fc2009784278025e0aca009780058025e011a009783b18025e01c2009783c68025e016600968064c08440193063b0064c047c019306db0064c1b64019306d70064c124c019300950064c22e4019301410064c089c019302c50064c0314019307ef0064c0ab4019308bd0064c09cc019300fb0064c019c019300790064c2114019301a50064c2164019302150064c084c0193064f042040316092600c5810880316023e00c5836d803160db200c5836b80316052200c5808980316108a00c5839980316014a00c5802780316042a00c581098031610b200c5832782102018300090060c209c018300730060c18ec0183009d0060c00ec018300110060c0464018308230060c047c018308290060c2094018306e30060c1b6c018306d90060c1b84018306d70060c1b940183009f0060c0314018300c90060c124c018300950060c081c018304590060c22e4018306bd0060c0504018301430060c0514018302270060c0b14018300c1006bc16fc01af054b006bc138401af0991006bc1fe401af0863006bc200401af0807006bc203401af0813006bc176c01af00d7009bc0aac026f02af009bc0954026f0253009bc0a44026f0113009bc20e4026f0733009bc0294026f084b009bc013c026f0215009bc084c026f05dd009bc193c026f0845009bc2164108100d782708035e040e00d782498035e091600d7808f8035e093a00d781398035e01f600d783998035e0e9a00d7803c8035e00c200d780898035e0a2e00d781568035e081a00d780d28035e042a00d781098035e0c9e00d7844e8080a018302070060c0254018306cb0060c18ec0183011f0060c1bb4018306eb0060c1b740183049d0060c1b94018300d50060c09c4018300fb0060c1ccc0183046f0060c1804018300610060c018c0183010f0060c044c018302ad0060c093c018302510060c092c018305470060c144c018305850060c1034018308dd0060c0eac018307b50060c0e8c018304970060c10a40183035d0060c15cc018307030060c03a40183097d0060c117c018300c1006bc17b4121500d5810380356012a00d5831680356023e00d58376803560dd200d5837280356055600d58157803560de600d5812880356022600d5826e803560a8e00d582c2803560e6600d584c880356075600d582358035601ee00d583fc80356072e00d5843180356068a00d58400803560aba00d584038035601de00d584c280356101a00d5802880356102600d584d38035610aa05da8064c0314019300090064c20a40193009f0064c1b2c019308230064c01cc0193062d0064c02740193003b0064c0044019301190064c209c0193011f0064c1b8c019306e10064c1b7c019306e50064c0354019302650064c0a0c019302c50064c032401af04dd006bc151c01af05bf006bc16f401af0991006bc101c01af0447006bc1fe401af07b5006bc170401af0863006bc125c01af0429006bc09bc01af07b3006bc200401af0573006bc201c01af00e9006bc203401af0813006bc176c01af0855006bc269c01af0051006bc0ac401af025b006bc0a3c01af022d006bc20d4109900c9841380326104600c9808f8032601aa00c9816280326028200c9841480326013e00c9810880326019200d780898035e0fde00d781568035e04de00d781278035e0b9e00d782238171a01ab0827006ac18ec01ab0823006ac18b401ab0829006ac234c01ab0135006ac11cc01ab0091006ac023401ab0087006ac04dc01a900c9810880326105200c9804f803260d9600c98413803260c7600c98411803260c5a00c9808f80326093a00c984b480326019200d782398035e012200d780438035e01aa00d781278035e026e00d784c68035e028a00d781328035e058a00d781558035e055a00d781378035e04e200d781478035e022200d7809c8035e081a00d7806b804ee0f6a013b823e804ee12da013b824b804ee04b2013b8060804ee04b6013b80e3804ee0c16013b8307824c202730515009cc111c0a3101378412804de0dba01378372804de08fe01378077804de01d20137806b804de0a2a01378257804de09d201378284804de07e20137835d823e201af0829006bc1b2c01af0825006bc103401af07b5006bc10a401af04f1006bc1aec008100d584128035609fe00d5828b803560d7600408064c0844019309690064c20a40193009f0064c209c0193063b0064c208c0193062d0064c047c019308250064c1274019308b90064c1ccc0193007b0064c1f640193013f0064c0a0c019302c50064c22f4019305ff0064c03ec0193004f0064c012c0193002f0064c238c019302910064c152c019305c70064c13fc019304c70064c101c019304470064c0cf4019306bb0064c0104019305cf0064c145c019307ab03d440316001200c5841480316013e00c584138031600e600c5831d80316104600c5831680316013a00c5801d80316002200c5808c80316023e00c5841280316093a00c583cc80316088a00c5822580316092200c5820680316018a00c982e4803260b7a00c982a48032609be00c9828a8032604de00c9810880326010e00c9803080326117200c9845e80326027e00c980a080326050600c98148803260fda00c9803680326142600c98399803260c0e00c982fc80326006200c98027825ba018b00090062c209c018b00730062c18ec018b08230062c18b4018b009d0062c00ec018b00110062c0464018b011f0062c20a4018b08250062c1274018b00950062c081c018b08b90062c04fc018b01410062c089c018b02830062c0b14018b072f0062c085c018b00b90062c1374018b05470062c1704018b05130062c09bc018b01db0062c0184018b07ed0062c284c018b006d0062c0abc018b07330062c181c018b05f30062c17e4018b029104b7402e6023e00b98052802e600c200b98089802e60a3200b9813781fba014b07330052c01ec014b00fb0052c06940555) (ReplayFast.packedGroup 3 0x9780648025e0b96009781088025e0c76009783168025e023e009781378025e04e20097807d8025e01f2009782ea8025e0d7a0097804b8035e016600d7845c8035e028200d781628035e0e6600d7808980ab2016704730059c02440167008d0059c021c016704cb0059c140c0167051b0059c02ac0f89009782ea8025e0dca009782a78025e103e009782ef8025e14aa009784d38025e10320097840a8025e101e009784048025e1006009784328025e0dae0097836d8025e0db2009784d48025e1002009784038025e101a009784098025e0bb6009784c08025e09ca009784c88025e0c76009783748025e0dce009783718025e0dc20097836f8025e049e009781298025e0ba20097841b8025e08a2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8b9006bc050401af02c5006bc0aac01af02af006bc093c01af0257006bc044c01af05d1006bc163401af0969006bc01ec01af07d9006bc0fbc01af0503006bc119c01af04cb006bc0cf401af038304904025e1046009784128025e104e009784148025e103e009782ef8025e14aa009784d48025e1002009784038025e101a009784098025e0bb6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x81f006bc177c01af0a55006bc26a401af0801006bc201c01af080d006bc204c01af05db006bc032401af05cb006bc084401af063b006bc047c01af06dd006bc1b9401af) (ReplayFast.packedGroup 0 0x1af0823006bc209401af0827006bc20a401af))))))
def a15 : List (Nat × Nat) := [(75,0x7101fc0fc079837819a0c004f02000fe07c03b813c08201f), (82,0x5f823c0fe05b827810007f02f014409e03e01b808003e01a), (89,0x7101f80f3070837819a0b803e010404201f), (92,0x2fc11e07f03e01e60bb05b827813808003f81780a204f01d80dc04001f), (96,0x3f81fa0f3067033413c07c), (98,0x1c08d3217e0b004781fc0f305d82dc13c08003f81ec0c204f01d80dc04001f), (100,0x3811a641fc0f306002ec16e09e04001fc0c204f02080ec06e01f), (106,0x2fc12808f03f81e60ce05d82e016e08003f81d80e206102080ec06e01f), (107,0x7101fc0fc079833418009e04001fc0f8076027810404001f)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8780438025e012e009d826e802760a8e009d84c8802760ff2009d8431802761002009d840380276101a009d8409802760bb6009d842a80276013a00b3839d802ce041600b38107802ce108e00b3842d802ce0d1200b3814b802ce03fe00b3832b802ce0a2600b38440802ce0d9200b3834f802ce08ea06b4804ec151c013b06e5004ec1374013b0991004ec1fe4013b0863004ec2004013b0807004ec2034013b0813004ec176c013b0855004ec269c013b06bb004ec18fc013b011f004ec2724013b06e9004ec1b9c013b06e3004ec1b6c013b06d9004ec1b84013b06d7004ec1b7c013b026f004ec09cc013b0271004ec1704013b03fd004ec10f4013b07bf004ec16fc013b098f004ec0144013b084d004ec1ebc013b0835004ec082c013b0927004ec211c013b0689042d4025e104a0097835d8025e058a009780a08025e104e009781468025e10460097808f8025e0dd2009783738025e04220097845e8025e0f5a009783f78025e00c2009781378025e01f60097803c8025e0056009780468025e067a0097804b8027607fa009d821e802760f7e009d80558145a011b04c90046c131c011b03fd04584021e0012008784128021e0d76008784138021e00e60087831f8021e00220087808c8021e10460087816c8021e008a0087845c8021e058a0087814f8021e0282008781468021e00760087808f8021e01220087804380236011a009d804a802760422009d83f7802760056009d807d801e2012b028d004ac18fc012b04a1004ac047c012b09c9004ac1b6c012b06d9004ac1b5c012b06e5004ac1374012b0547004ac16f4012b0991004ac081c012b07f9004ac0abc012b0863004ac09cc012b00fb004ac2004012b074d004ac201c012b0847004ac2034012b0813004ac176c012b0855004ac216c012b01f7004ac1a24052d0091800480246104e00918039802460c7e00918008802460232009184118024605b200918022802461172009181468024600760091808f80246104a009180308024613760091845e816f2010f00090043c2094010f06bb0043c209c010f00730043c18fc010f00110043c0464010f08230043c0b64010f00450043c22e4010f02c50043c089c010f01410043c18b4010f028d0043c00ec010f011f0043c20a4010f00870048c1454012305130048c081c012307c70048c1eb4012307ef0048c255c012305190048c145c012300fb0048c22c4012300790048c123c012301a50386402360012008d84138023600e6008d831f802360022008d808c802361046008d816c80236008a008d845c80236058a008d8113802360282008d831680236051a008d801d80236023e008d841280236098a008d826180236040e008d83e3802360f5a008d83f78023612ae008d826480236098e008d807d802361162008d803c80236091e008d80d281c32010f06bb0043c1b9c010f06ed0043c1b24010f069f0043c1ad4010f046d0043c0504010f02ff0043c0ccc010f08e70043c0cc4010f08e90043c11bc010f07190043c22f4010f046b0043c16f4010f02070399401160232004580398011605b2004580048011610460045831680116104e00458146801160c7e0045801d8011600220045808f80116105200458412801160dda00458373801160dca004582398011601220045804a80116011a0045804380116008a009d82de802760a2a009d82628027609fa009d8108802760d92009d834f8027605fe009d835d802760d6a009d84738027612ca009d81948027608ea009d8474802760d4e009d8354802760922009d818d802760abe009d82ba802760136009d8070802760b92009d84c68027607fe009d80a180276058a009d83f080276055e009d807c822fa008b003b0022c021c008b008d0022c0254008b00910022c11cc008b00730022c1284008b00110022c0024008b08290022c208c008b01190022c2894008b00b30022c0274008b026f0022c011401af04ad006bc13a401af0501006bc0fc401af0409006bc1f1401af045103c84011610460045804880116012a0045804680116010e0045804e8011604de004582398011605b20045831680116104e0045831f80116023e00458412801160dd200458373801160dba00458372801160d760045804b8011607fa0045821e801160f7e0045805580116008a00d782578035e0f5a00d781f88035e058a00d7809a8035e08fe00d780778035e11f205088059c144c016704c30059c13ec016706c90059c1024016702ff04b04027608e6009d816c802761046009d831680276104e009d8146802760c7e009d808f802761052009d836e802760dca009d83f780276058a009d809a8027608fe009d804e802ce095a00b38274802ce0d9200b38204802ce05fe00b38196802ce065200b383e8802ce064600b3835181c0a013b047f004ec11cc013b0829004ec2094013b06bb004ec0274016700450059c03bc016700dd0059c03a4016700c10059c02cc01af0509006bc12d401af00ab03e2403060d8e00c183648142a016708250059c1aec016706dd0059c1b94016708d50059c02cc018305690060c12dc0183073f0060c0fc4124100b38412802ce0d7600b3846a802ce105200b3836e802ce0dca00b38352802ce11ea00b38381802ce11ee00b381ad80daa008b08250022c1aec008b04730022c0114016705170059c02ac0f89009d8412802760d76009d81f780276013a00b381fe822c2013b02d9004ec209c013b028d004ec208c013b011f004ec1fbc013b02cf004ec18b4013b063f004ec025c013b0681004ec026c013b027b004ec1244013b048f020b4025e104a0097835d8025e0a32009782648025e015607c48039c00ec00e700110039c002400e708290039c209c00e708250039c208c00e701190039c289400e7009d0039c01cc012f00c1004bc207c012f05c3004bc26a4012f05df004bc2004012f0a55004bc201c012f080d004bc204c012f05db004bc0324012f05cb004bc025c016700d70059c0234016700b3009bc1aec0a05) (ReplayFast.packedGroup 3 0xd7836c8035e093a00d783708035e0dae00d7836f8035e145a00d784af8035e10be00d7814b8035e052a00d783158035e0d0e00d7833c8035e109200d784558035e109600d782a38035e0a9a00d782768035e0f5a00d7835e8035e128200d783f28035e107200d7820c81f820167020f0059c09cc055d009d810581d32012f04a1004bc1a24012f0605004bc0a5c012f064f002c4021e0012008784138021e00e60087831f8021e00220087808c8021e10460087816c8021e008a0087845c8021e058a0087814f8021e0c5a008781468021e09420087801d8021e023e008784c98021e1052008784128021e144a008784e48021e0dda008783738021e0db60087836c8021e0dae008783728021e0d76))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x29f006ec050401bb013d006ec18b401bb048b006ec20a401bb0825006ec255c01bb02af006ec19d401bb026f006ec03ec01bb009d006ec1ccc01bb0079006ec11bc01bb0601006ec018401bb00d7006ec025c01bb04fb006ec13a401bb002b006ec1b2401bb04ad006ec0ce40f9100d781468035e0c7e00d782508035e0dd200d783718035e0db6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x119006ec002401bb0823006ec209c01bb011f006ec00ec01bb0073006ec0a3401bb02d9006ec18fc01bb0011006ec011401bb08b9006ec0b1401bb00b3006ec021c01bb) (ReplayFast.packedGroup 0 0x6ec124c01bb))))))
def a16 : List (Nat × Nat) := [(34,0x3f81e60ce0668278082021), (57,0x1fc0f3067033413c07c), (67,0x3f81e60ce0668278132041), (70,0x79838417009904801e00e0010), (72,0x7f03cc1c00ce066827808201d), (74,0xbf05f023c0fe079838019c0b704001fc0fa04e01d80dc04001f), (75,0xbe046013008003e81e80aa03c01c0080032016), (78,0x8f01fc0b603e01d808003e016), (89,0x17e07f02000fe07a02b80f806e01f), (96,0xf305e82ec05801c), (107,0x2fc17c08c03cc19c0b704c02000fe07d03c01bc0cc06002d01580a804c01f00ec07002000f807002c012), (110,0x7f03cc1c20ce06682780bc041)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f90054c218c015308010054c201c0153086f0054c2054015308190054c08440153063f0054c1284015306d90054c018c0153046f0054c01840153050f0054c1b24015300910054c16a40153008f0054c0774015300790054c03b4015301a30443402460a1e00918048802a600f200a98015802a6097e00a9819c81f220123050f0048c11cc0123008b0048c1f24097d001f82a18007e0dca001f826c8007e1322001f83fc8007e10c6001f84008007e100e001f84378007e102a001f840c8007e134e001f81088007e104e001f81468007e0c7e001f82508007e1046001f808f8007e104a001f80338007e003e0091827b8024600c60091814e802460572009183d6802460fde009184ab802460132009184f2802460152009182d58024604de0091824c8024604ae0091814c8024603da009182d6802460b020091824b802460492009182d48024608a2009182b78024607de009181bd810da00c700470031c1fa400c700770031c11cc00c7008b0031c023c00c700830031c119c00c700330031c12fc00c705a90031c143c00c705810031c0fc400c702ff0031c102400c703090031c0e0c0f21001f84138007e00ce001f82a18007e0dca001f826c8007e1322001f83fc8007e10c6001f84008007e100e001f84378007e102a001f840c8007e134e001f81088007e051a001f831f8007e0942001f84118007e023e001f84128007e0dd2001f83738007e0dc6001f836d8007e0dc2001f836f8007e0d76001f80318007e0136001f82d68007e0152001f84478007e056e001f815d8007e0586001f81688007e0122001f80c38007e0ef2001f814b8007e052a001f82478007e106a001f83108007e0c56001f83148007e0d0e001f84588007e087a001f84268007e003e00ad822d802b60a1e00ad819b802aa015300670054c08440153028d0054c18fc015304a10054c047c015306db0054c1fbc015309570054c0264015300fb0054c0a5c0153029d0054c224c015301a7003b4024600c6009184138024600ce009182a1802460dca0091826c802461322009183fc8024610c60091840080246100e0091843780246102a0091840c80246134e0091810880246051a0091831f8024609420091841180246023e00918371802460db600918370802460dbe0091815b8024605720091815d802460586009181658024605a2009183bc80246052e0091814a80246111e00918310802460c520091834380246092e0091833f8024609120091841a80246109a00918048802a60c56001f82388007e092e001f823d8007e1052001f84138007e1046001f84ce8007e0fda001f82328007e003e00a9805d802a6097e00a982b7802a60d8e00a984ae802a606ce00a98491802a60ab200a9823f802a60b5600a98054802b6046200ac8048c2094012306bb0048c08440123048b0048c209c012308230048c047c012308290048c1b74012306e50048c143c012306c90048c1a7c012300870048c295c012304090048c0c0c012305a90048c1f5c0123021b0048c0e74012303230048c1234012301c50048c1f8c012303e70048c1f84012303cd03814021e08e6008781998021e0fb204be8031c209400c706bb0031c124400c701ed0031c07cc00c705a90031c143c00c7069f0031c0cdc14ad000d82d380036104e000d8146800360c7e000d825080036104a000d83448003600c6000d815a8003605a2000d814b800360532000d82488003603ee000d80ff800360c9e000d832b80036092e000d82d4800360a1e000d80068021e09ee0087835d8021e0d3e0087819b8295a001b08290006c143c001b06c90006c122c001b08230006c1b8c001b06db0006c11b4001b00470006c18c4001b00570006c0164001b000d0043c11cc010f04bf0043c0fc4010f02ff0043c1f24010f03e50043c0c8c115d006383448018e0a86006383728018e09b2006384c88018e0ff2006384318018e1002006384038018e10de0063840a8018e1032006384d38018e0422006384138018e051a0063831f8018e0942006384118018e023e006384148018e104a006383d68018e0fde006384ab8018e13ca006382d58018e04de0063807a8018e01f60063812b8018e0b5a006382c08018e0d7a006384588018e091e006380318021e09ee008783028021e010e0091814b802460532009182488024603fe0091824b80246049200918287802460ade009180608024606f60091818081d12010f04f70043c264c010f08250043c0a6c010f08830043c0164010f00570043c11d4010f06110043c022c010f04610043c1564010f07b1025f4018e091e006383448018e0942006381fe8018e07fe006382d48018e0fc2006380fb8018e038a0063814b8018e0542021a8022c0464008b00090022c209c008b00730022c0a34008b063f0022c1284008b003b0022c0044008b048b0022c208c008b011f0022c264c008b08250022c18b4008b02d90022c011400c708b90031c04f400c701410031c0a7c00c702c50031c021c00c700b30031c038400c709570031c0abc00c700dd0031c19d400c7026f0031c03ec00c700910031c025400c700790031c1eb400c702530031c00c400c701a50031c018c01af0689006bc025c01af0297006bc07dc09f9006380a08018e0e66006383008018e1322006380318035e139200d7836d8035e013a00d784238035e058a00d784ab8035e053e00d781138035e027a00d7831f8035e0db200d7824e8035e0dae00d783728035e10b600d7806b803e6103200f98109803e6102a00f98247803e6101e00f98404803e6100600f98077803e610ca00f980748213a01df06e90077c1b9c01df054d0077c152c01df06bd0077c1efc087900e98455803a6114600e984b3803a60d0e00e9830a8220201c309c90070c1b6c01c306d90070c1b5c01c306e50070c084401c3020b0070c137401c305470070c13ec01c309910070c011c01c300970070c1fe401c308630070c200401c308070070c203401c308470070c216c01c308130070c21540bb5) (ReplayFast.packedGroup 3 0x847001ac216c006b004f001ac02cc006b02b9001ac02a4006b04f7001ac02ec006b00cd001ac01dc006b0473001ac119c006b002f001ac00d401bb0031006ec00cc01bb04bf006ec160401bb03ab006ec035c01bb050f006ec022401bb05a9006ec0fc401bb0921006ec11fc01bb0383006ec0de401bb037f006ec16ac01bb056f006ec24a40ab100d784128035e0d7600d784148035e08e200d7834f8035e0fc600d78473820c20177046f005dc01840177050f005dc1b240177069f005dc02b4017704bf005dc00ac01770079005dc11cc017707d7005dc1024065d00ad817f8258a0153011f0054c0a34015300b30054c0ae4015302730054c013c015305430054c1b94015304d90054c26440153))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8190006c00ec001b01190006c169c001b02110006c0024001b08270006c01cc001b028d0006c1284001b08230006c047c001b08290006c2094001b0a250006c2724001b06db0006c1b64001b06dd0006c1274001b06d70006c0034003f0101000fc206c003f0817000fc21c4003f0809000fc200c003f0865000fc1fec003f083b000fc007c006b) (ReplayFast.packedGroup 1 0x1b00110006c0114001b05430006c1b94001b04d90006c2644001b07f90006c218c001b08010006c201c001b086f0006c2054001b))))
def a17 : List (Nat × Nat) := [(6,0x1fc0f3067033413c080), (34,0x1fc0f3067033413c041), (49,0x8f03f81f80f306f033418009e02f013c08003e01b807c034019), (67,0x11e079830014209e04e82640fe04f02000f803e01a), (72,0x8f03cc1c20cd06002f013c09a02f013c08003e00f8070032016), (86,0x19a0bc04e8268132091), (107,0xaa81c407982f814009d04c8244014006), (116,0xa081f40e406a03301680ac05401e00e006402200c8048014006), (119,0x1e60d805b81e00e0023)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7384e4801ce0db60073836c801ce0dae00738248801ce03f2007380f5801ce03ea0073852b801ce0b5e00738423801ce0666007383da801ce13d20073842d801ce097e007381b1801ce04e6007383e9801ce08de032a8033c16a400cf01bf0033c209400cf04f70033c1aec00cf06e70033c1bb400cf08290033c1b2400cf069f0033c1ad400cf04710033c208c00cf06dd0033c1b9400cf04730033c024c00cf0a570033c12fc00cf04910033c239c00cf08e90033c1c6400cf031b0033c0e4400cf03110033c123c00cf08e10033c1c0c00cf021b0033c156400cf06a90033c09a400cf056f0033c03941349006382d28018e0b52006380df8018e09ee0063835d8018e0dce006383768018e0d920063834f8018e0d6a006382388018e0a52006381088018e023e0063836e8018e0dca0063802b8018e008a006382398018e01260063825f8018e11ce006384748018e0e320063818d8018e08d6006381888018e091e006383818018e04360063817e8018e0446006381988018e08de0063803b8018e08ce006381858018e061e030c8022c1694008b01bf0022c1aec008b06e70022c1bb4008b06c90022c1a7c008b06b50022c11c4008b05290022c0844008b011f0022c1d2c008b00450031c088c00c702cb0031c03ec00c707ef0031c044c00c707d90031c021c00c704bf0031c275400c708e70474401160d9200458294801160422004582d280116023e004583a580116008a006381118018e02260732802bc124400af01f9002bc1e640b5d004582d280116037e004582a1801160dca0045826c801161322004583fc8011610c60045840080116100e0045843780116102a0045840c80116134e004582948011604220045808f8011613920045836d801160db20045836b801160e9600458111801160596004581148011600f2004583a6801160e660045805980116055a0045801580116108e00458237801160ace004580d380116097e0045842d8011612c6004580aa8011608ca019c800fc150c003f06e5000fc1364003f0991000fc1fe4003f0863000fc2004003f0807000fc21bc003f0815000fc2064003f09a7000fc2954003f05df000fc14a4003f0211000fc1694003f06e9000fc11b4003f0047000fc18c4003f001f0022c16a4008b01bf0022c023c008b003b0022c16b4008b06bd0022c274c008b04a30022c011400af05ab002bc22c400af0445002bc108400af048f002bc207c00af070d002bc18fc00af028d002bc07e400af021f002bc25040ea50045804780116008e0045810880116023e004584e4801160db60045836c801160dae0045812780116008a005781398015e00ae006381568018e0522006380898018e108e006380518018e03ea085a802bc023c00af0211002bc272400af06db002bc1b6400af06d7002bc0ae400af02cb002bc1d3400af07c1002bc211c00af01e1042d40116049e00458047801160422004584e4801160db60045836c801160dae00458155801160f960045815c8011603ba004580f0801160e9a004584238216a007702dd001dc09bc0241001f83188007e0a52001f80238007e0d92001f81088007e0b4a001f808f8007e0dd6001f83738007e003e003b82d7800ee0816003b8221800ee0f6a003b83cc800ee13d2003b8251800ee088e003b824b800ee0b56003b82d6800ee0382003b8127800ee04de003b8155800ee0582003b8166800ee020a003b812e800ee04b2003b823b800ee092a003b811c800ee08fe003b82ac800ee0d72003b835280d4a003f0529000fc047c003f06e9000fc1b9c003f063f000fc0a34003f002f000fc16b4003f06bd000fc00d4003f048f000fc1014003f03f9000fc007c0077043f001dc1f8400770559001dc1254007701bd001dc106c007705ab001dc0b540077024f001dc0914007707ad001dc0b3404b9003582d6800d60d7a00358374800d60dce00358458800d6087a003583de800d60b5600358251800d6092a003580e0800d60f5a00358127800d6048a0035816680972005f04a10017c0b4c005f026f0017c1a04005f009b0017c1fbc005f019f0017c0b440531001f81468007e0c62001f808f8007e003e002f82d6800be05a6002f8137800be0d02002f813d800be059e07ee800fc14a4003f011f000fc1ba4003f06e7000fc127c003f06bd000fc007c005f08b10017c10f4005f07bd0017c16ac005f04a30017c1254005f01c10017c1eb4005f024f0017c0914005f02cd012e4007e093e001f823c8007e051a001f831f8007e0942001f82498007e0c62001f82948007e008e001f82368007e0a86001f83728007e09b2001f84c88007e0ff2001f84318007e1002001f84038007e10de001f840a8007e1032001f81088007e023e001f84e48007e0dd2001f83738007e0db6001f836c8007e093a001f836b8007e080a001f81fc8007e1362001f821f8007e0fc2001f824a8007e037a001f80058007e0022001f825f8007e0672001f81fb8007e0826001f82488007e003e002f801a800be10b6002f8423800be0302002f8033800be111a002f844a800be1126002f8445800be00ee002f80bd800be02fa002f802b800be005e003b8018800ee029a003b80a5800ee02be003b8315800ee1152003b812080a4a006b0689001ac1814006b078f001ac05241109001f81398007e02ba001f8444805f20023046d0008c00ac0023008b049a400360232000d800480036104e000d841180036023e000d841280036144a000d8374800360dce000d8008800360076000d8039800360942000d8022800360b4e000d810880036001a001f82518007e05aa001f816b8007e05a6001f82d58007e0b52001f82d68007e07de001f835e8007e1162001f821f8007e0e72001f82478007e07fa001f820d8007e0fc2001f827b8007e0ab2001f80058007e008e001f800f800d60a1e00358204800d6082600358239800d606720035849a800d6005604be800fc13dc003f0631000fc011c003f0061000fc180c003f0063000fc01fc00ad) (ReplayFast.packedGroup 3 0x8630022c2004008b08070022c21bc008b08150022c2064008b09a70022c2954008b05df0022c14a4008b05a50022c209c008b08230022c047c008b00450031c0cdc00c70a570031c124400c7040b0031c207c00c7063f0031c0a3400c7009b0031c16b400c703fd001a4011609ee00458294801160422004582d28011610520045841380116104a00458411801160b5200458031801160b56004581278011600ce00458022801ce104a0073835d801ce0dce00738376801ce105200738364801ce0d3e0073835a801ce08e2007382a1801ce0dca0073826c801ce1322007383fc801ce10c600738400801ce100e00738437801ce102a0073840c801ce0a52007382d2801ce104e00738411801ce023e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6384c88018e0ff2006384318018e1002006384038018e10de0063840a8018e1032006384d38018e14aa006382ef8018e104e006384118018e023e0063819b8018e14ae006382058018e103e006381698018e0b5a006381fe800d2008b04f70022c1a7c008b08250022c1aec008b04710022c150c008b06e50022c1364008b09910022c1fe4008b) (ReplayFast.packedGroup 0 0x18e0d3e006384128018e0d76006382388018e0a86006383728018e09b2))))
def a18 : List (Nat × Nat) := [(6,0xfe079833819a09e), (8,0x13c05e02c013c07c01f00c8058022008), (15,0x7f03cc1bc0cc06002ec16e09e04e81fc09e04001d80dc064019), (23,0x7f03e81e80f204f02680f8078037), (26,0xf306c030016e07f03e81e009e04d02000f807601f), (29,0x3f81e40c205e02800dc03e019), (34,0xe203f81e60cc060027813a08003f813c080018), (43,0x7983c41800bb030817409a040), (49,0xe203cc1c20c004e826410207f027813408001f), (51,0x7101e60e00600274100071037017809e04d020008403e018)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ad0040c09bc010300630040c08dc010302ab0040c16bc010302cd0040c1c7401030497012e401ce0926007381fd801ce07ea0410800fc1aec003f0211000fc047c003f0035000fc09bc003f0063000fc16bc003f06cb000fc112c003f040f000fc16ac003f07b5000fc0704003f024f000fc125c003f02ab000fc0b34003f025d000fc0964003f0495000fc08dc003f0239000fc11fc003f07e1000fc1564003f02f1047f4002e0232000b80048002e1046000b84138002e1052000b80068002e0b4e000b82948002e144a000b800d8002e002a000b82878002e0c7a000b80308002e0b4a000b84128002e003e000b8005801ce0102007383f6801ce00da00738301801ce00e6008782328021e00320087800e8021e09ee008782468021e0382008780de8021e097e008782b78021e0b56008783f08021e067a008781c48021e05e207648040c14a4010300610040c150c010306e50040c1364010309910040c1fe4010308630040c2004010308070040c21bc010308150040c2064010309a70040c2954010305df0040c08440103011f0040c0204010f02b70043c0154010f07330043c284c010f05ab0043c244c010f044b0043c0a34103d0073808c801ce001200738411801ce104a00738413801ce105200738006801ce0b4a007382d3801ce144a0073800d801ce0a520073800a801ce003e00738005801ce0a1e0073831e801ce0a8600738372801ce09b2007384c8801ce0ff200738431801ce100200738403801ce10de0073840a801ce103200738108801ce023e0073836e801ce0c3e00738234801ce0c0600738303801ce0c120073827b801ce02020073835d801ce10360073840b801ce10e200738404801ce100600738432801ce0ff60073841d801ce006a0073824f801ce04de00738031801ce0b5e00738365801ce089600738207801ce1202007382d5801ce13d200738354801ce049e00738477801ce025e00738014801ce05560073816781eca00c7011f0031c0a340135003582a1800d60dca0035826c800d61322003583fc800d610c600358400800d6100e00358437800d6102a0035840c800d6134e0035852a800d60bbe003582d6800d6088e003581fe800d6006a081e8005c143c0017063d0005c14a4001700610005c08440017011f0005c002c00c705ab0031c093c00c700550031c1fb400c7006d0031c187c00c7062b0031c11a400c706030031c007400c704f70031c15bc00c706c70031c015c00c706bb0031c156400c709b10031c16b400c7026f0031c08e400c702ab0031c0b3c04f9005783768015e0dce0057835c8015e0d4a06b4802ac020400ab02b704714002e0a1e000b831e8002e0a52000b80308002e0422000b808f8002e0dda000b83758002e0dd2000b83738002e0016005582ac801560d72005580228015604de0055847d801560b02005581d580156068a005581cb8015608d60055839980156121e0055804080156051a00558036801560b5e0055800e801560e3a00558212815ba008b06e90022c1b9c008b05ad0022c106c087d000b82878002e0c7a000b82948002e00c2000b82a18002e0dca000b826c8002e1322000b83fc8002e10c6000b84008002e100e000b84378002e102a000b840c8002e134e000b852a8002e0bbe000b81088002e023e000b83748002e0dce000b83178002e008a000b840f8002e051a000b804d8002e0b5a000b801a8002e07fa000b835e8002e0e72000b82478002e09ee000b83f08002e0c06000b83f48002e00160055803f8014a008b050f0022c18f4008b05290022c0184008b011f0022c1bac008b06e70022c1284008b071d0022c125c008b04250022c15bc008b060f0022c0074008b006d0022c0204008b00c30022c0adc008b07330022c284c008b00bf0022c04441225001f82498007e0a52001f82878007e00c2001f81088007e023e001f83768007e0dd6001f83748007e0dce001f836f8007e0dca001f82518007e003e004582d7801160d960045838e80116008a00558040801560fd200558399801561426005583ec8015611fa0055827b8015608d60055823380156097e005582c0801560d760055819e801560756005581cb80156068a005582ac801560096005582128015607ee005581c1801560ade0055820880156060e005583078015605de0055818c80156068606b48025c128c009705ab0025c26c4009702db02d640116094600458287801160c7a00458030801160dda00458373801160fda004580368011608d20045830180116003a0045827b801160ade0045835d80116084a0045835a801160b56004583528011605b6004584d8816b2003f04a3000fc14a4003f0211000fc047c003f06e9000fc1b9c003f02d5000fc0b4c003f05ab000fc16b4003f0035000fc1af4003f043f000fc1ce4003f048f000fc0ff4003f041b000fc1f84003f04f7000fc1564003f000b000fc011c003f0631000fc1fa4003f007f002a400560a1e001581088005609b2001582a1800560b4a00158375800560dce001582d4800561346001580df800560112001580fd80056002a001f810a8007e0946001f816b8007e0e3605ae800ac07ec002b0089000ac18f4002b0061000ac0844002b011f000ac1b6c002b049d000ac0884002b0223000ac1fb4002b006d000ac1ccc002b0015000fc013c003f004b000fc1eac003f0181000fc0a441121001b82948006e0422001b82d28006e1326001b84148006e104e001b84128006e1046001b83768006e0dd6001b83748006e0dce001b836f8006e0dca001b83648006e003e001b827b8006e0d76001b834f8006e0d6a001b823a8006e008a001b82518006e00c6001b82d48006e05ae001b81708006e05ba001b82d78006e0b56001b82d68006e0e3a001b802b8006e1162001b821f8006e0e72001b82128006e091e001b82168006e0836001b82178006e0fc2001b82b78006e0ab2001b81a18006e0d22001b83498006e00360073819981d92003704bf000dc024c0037001b0039c038c0ec1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x15000fc124c003f050f000fc18f4003f0061000fc150c003f06e5000fc1364003f0991000fc1fe4003f0863000fc2004003f0807000fc21bc003f0815000fc2064003f09a7000fc0844003f05a5000fc047c003f06eb000fc1b9c003f06df000fc007c010300730040c1f84010300810043c0fdc010f04110043c104c010f03fd0043c287c010f05ad0043c1284010f071d0043c18cc010f026f0043c125c010f04250043c15bc010f001d0043c021c015302ab0054c1fbc015305670054c0444015306130054c1a0c015302350054c052c01530897005f4021e056e008781678021e00d60087831582302010307e10040c047c010306eb0040c1b9c010305ab0040c07040103024f0040c1f0c0103) (ReplayFast.packedGroup 2 0x43c0074010f049f0043c18f4010f06e30043c1b84010f06df0043c0204010f05670043c1c44010f028f0043c0444010f08350043c2134010f02330043c09e4010f027f0043c0a04010f006b0043c189c017d0081824f802060c260081811a8020602960081844c809e2003f))))
def a19 : List (Nat × Nat) := [(5,0x7f03cc19c0c004f0170080020), (10,0x7983801980c005d82700fe04f02000ec06e01f), (13,0x7101fc0f306f033018009e04e81fc09e040), (15,0x3f81e60de06603001760b7050027013209104001fc0b804f02000ec06e01f), (26,0x2020f3070830016e09903f81e009e04d02000f807601f), (34,0x8003cc1e20c005c02a40f0040), (37,0x7983c01800b805402040fe040), (42,0x8e83f816e08003f81c409e03e01b808003e01a), (43,0x1e60bc05b82b4152094), (49,0x8003f81f40f205c02780f0076037), (57,0x4001c20de0648280132091), (64,0x3900f207603a01b00ca058026812407002d), (67,0x1c0c2fc0f305d82b013807f03c81d80e806c02f01700b004f026812407c03b01c00b403a01a)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6330018c127c006306c50018c1adc00630a3b0018c1b8c006306db0018c1b64006306e10018c1b5c006306df0018c132c0063081f0018c26a4006301c30018c00ac00630031003bc177c00ef0801003bc126c00ef024f003bc1ecc00ef0807003bc06bc00ef080d003bc060c00ef018f003bc204c00ef0837003bc097400ef05db003bc08b400ef0981003bc212c1091004f801a8013e059a004f815c8013e0232004f80048013e1046004f84128013e104e004f84148013e0016004f84cb8013e0066004f81088013e04de004f83628013e0d6e004f851d8013e001a004f82508013e0f6a004f84f48013e003e004f824b8013e009e007780e0801de00360077823f801de07920077819a801de00d600778262801de024204ac8035c11cc00d702110035c1b1400d7011f0035c1bb400d706eb0035c00ac00d707d30035c037c00d700d10035c11bc00d7035701d14013e0012004f84148013e0016004f800f8013e0942004f83cc8013e0dce004f83758013e0e36004f801a8013e0566004f815c8013e0232004f84118013e104a004f84138013e132e004f80198013e0422004f81378013e0d8a004f835b8013e1476004f808f8013e0042004f80698013e014e004f82e38013e0386004f80158013e00f2004f83ec8013e0792004f80908013e08d6004f82378013e08fe004f84bb813fa006b0119001ac0024006b0823001ac2094006b0827001ac20a4006b000b001ac265c006b0033001ac0844006b026f001ac127c006b06c5001ac1adc006b0a3b001ac0034006b011f001ac1bac006b06e7001ac0aac006b07ef001ac093c006b0257001ac0a34006b0021001ac00c4006b071b001ac1e64006b09e9001ac007c006b0589001ac029c006b037701e4400c60ba20031849b800c608e60031819a800c606760031805b8140a003b0119000ec0024003b0823000ec2094003b0827000ec20a4003b000b000ec265c003b0491000ec00cc003b0211000ec09bc003b06b7000ec047c003b001d0018400ce0d8a0033835b800ce147600338375800ce0dce00338251800ce0ece00338169800ce05b60033838d800ce0ed2003381e3800ce004200338239800ce005600ce8018c1b14006302ab0018c1fbc0063024f0018c095c0063028d0018c00c40067051b0019c17440067058d0019c07ec006709370019c0e04006705cb0019c0d04078d00318248800c60f320031800f800c60a2e003180fd8171a004304c70010c1e640995001d824880076093e001d8004800760016001d84cb800761476001d808c80076104e001d841180076023e001d841480076104a001d815c800760042001d800e800c6021200318030800c6022600318257800c6005e00318018800ce003e051a8010c0844004306c50010c28ec004306eb0010c1b9c004304a30010c0b4c0043071b0010c1da40043051b0010c132c004304730010c00ac1425001d815c80076093e001d8005800761476001d8004800761052001d841380076104a001d8411800760232001d800e80086004200318078800c601260031804281452004304c50010c07ec095d001d8166800760572001d808c800760422001d8248800760012001d84118007604de001d8414800760016001d836280076104a001d835b80076132e001d851d80076104e001d808f800760eaa001d800f80076003a0021849b8008607020021823980086147a007a800fc1bac003f06e7000fc1284003f044f038d4007608fe001d800e8007e0382001f81278007e12ea001f84d28007e1312001f811c8007e0af6001f81c281592003b05d1000ec08040a2d001b812781c2a002b06e3000ac1b7c002b049702154002e001a000b808c8002e0012000b84138002e1046000b808f8002e1326000b84148002e104a000b85128002e1392000b83758002e0dce000b83718002e0db6000b836c8002e0dc2000b836b8002e0dca000b82d28002e0a86000b826c8002e0b4e000b82948002e1322000b81088002e0ff2000b84318002e1002000b84038002e10de000b840a8002e1032000b800d8002e0a1e000b80308002e002a000b8005800760922001d80fe800760402001d80108007603e2001d82d780076144e001d8423800760d96001d838d800760f32001d83da8007609ee001d842d800760946001d801a800760ebe001d82d580076092e001d80278007604e6001d8319800760382001d8127800760556001d815c800760582001d81668007600ee001d80828007604b2001d8233800760066001d823b8007608fe001d83cb81602001701190005c0024001708230005c209c001708290005c0034001705a70005c14a400170a250005c006c001700150005c124c0017050f0005c18f4001700610005c150c001706e50005c1364001709910005c1fe4001708630005c2004001708070005c21bc001708150005c2064001702110005c1694001708250005c1bac001706e70005c12740017000b000ec11cc003b0083000ec0214003b04f7000ec12fc003b06bb000ec007c003b04a3000ec01cc003b07e1000ec06f4003b00a9000ec127c003b02d3000ec18cc003b026f000ec0b6c003b0087000ec16bc003b05ab000ec0adc003b02c7000ec0b24003b02cf000ec1c74003b03f7000ec125c003b0425000ec1044003b056f000ec123c003b001d0018c01ac006301990018c066c0063062b0018c181c006306090018c052c006301830018c0614006302790018c0454006300310483402a60dd200a98373802a60b5a00a981fe810f2010f04a30043c124c010f050f0043c18f4010f05430043c1b94010f04d90043c2644010f07f90043c218c010f08010043c201c010f086f0043c2054010f08190043c269c010f011f0043c1bac010f06e70043c0b4c010f06330043c09bc010f02db0043c16bc010f05ab0043c1c74010f03f70043c125c010f04250043c1044010f056f0043c123c010f001d0043c021c0153062b0054c18a4015306830054c01ac015305670054c030c015307110054c0444017d) (ReplayFast.packedGroup 3 0x829000ec2724003b06eb000ec1b9c003b06db000ec1b64003b06d7000ec1244003b001d001ac27d4006b04b1001ac14d4006b09fd001ac200c006b01c3001ac1c6c006b0799001ac007c006b0497001ac2024006b04a3001ac14c4006b052f001ac203c006b024f001ac0814006b06f3001ac07ac006b01f5001ac2054006b02c9001ac0b2c006b02cd001ac0b3c006b0847001ac2064006b001b001ac1ecc006b0029001ac216c006b0037001ac076c0e1d0031808f800c60c7e00318146800ba003b0491000ec00740063004f0018c00d4006302cf0018c0b34006302c90018c0464006300090018c208c006308250018c209c006308290018c002c006309970018c00cc006302110018c09bc0063))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b1001ac127c006b06e3001ac1b84006b06df001ac0aac006b02cb001ac0b34006b02cf001ac1ecc006b0035001bc11fc006f0975001bc25fc006f022d001bc20d41099003581e4800d60dfe00358239800d6042a052e800ec0464003b0009000ec208c003b0827000ec00c4003b026f000ec18cc003b049f000ec002c003b0a3b000ec047c003b) (ReplayFast.packedGroup 1 0x6b09f5001ac200c006b0809001ac203c006b0815001ac2064006b09a7001ac28ec006b))))
def a20 : List (Nat × Nat) := [(5,0x1fc0f3067030013c040), (10,0xfc07983c01da0cc), (13,0xb802000fe071036013c09a030), (14,0xfe079833813c07902e813c09a040), (15,0x1fa0f307083701820bb), (16,0x3cc1b80bb04801f00e0010), (24,0x1fc0fa0790278134076037), (25,0x3cc1b80c105f02ec16e09e04081fc0f204f02000ec06e01f), (26,0xfe079830417c0bc05c027810007f03c81d80e206e02f01700a004d02000f807001e), (53,0x4781fc0f306082f81760ad050827810007f03b01c409e03b01b80c403e011), (84,0x8003cc1c20c005c02640f0040)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3800f8000e000600378224800de0a2a0037828b800de0a3600378127800de03f206f8801ac128c006b0a3b001ac131c006b04c5001ac1324006b01c1001ac093c006b0449001ac132c006b01f9037c4000e09460003823f8000e00120003808c8000e003e000382248000e006a0003800181742006b002b001ac070c006b0119001ac0844006b04a3001ac0024006b0997001ac209c006b0823001ac047c006b0829001ac2094006b024f001ac04bc006b01af001ac00d4006f028d001bc0914006f06f7000d400d60056003580e1800d609460035851d800d613820035808b800d60a0600358023800d600f20035803e800d604460035801e800d60322074a800fc00ac003f01c3000fc0464003f0211000fc128c003f0009000fc209c003f0823000fc047c003f0829000fc2094003f06db000fc1b64003f06d7000fc1724003f082f000fc173c003f045d000fc177c003f04a1000fc2954003f09ab000fc2004003f0807000fc2034003f0813000fc176c003f0981000fc049c003f001b000fc0984003f02cd000fc09a4003f00c5037b4001e1052000783628001e104a0007835b8001e132e0007851d8001e104e000784118001e023e000783aa8001e08fe000780038007e08e2001f819d8007e0e56001f849b8007e0156001f82518007e08aa001f82278007e0a02001f82998007e0992001f82e78007e0baa001f80458007e0422001f80e18007e0056001f81278007e048a001f812c8007e051a06f68003c1d54000f06b70003c28ec000f011f0003c001c003f0937000fc0f14003f04a3000fc1154003f044f000fc288c003f0533000fc1464003f04c9000fc173c003f0061000fc18f4003f0085000fc0064003f005500364001e08fe0007851d8001e0dd2000783738001e08e6000781e08001e067e0007800f8001e14220007839c8001e091e000783f08001e037a0007801a8001e0962000782838001e09d600078003800de003200378301800de0c6200378029800de00ba0038801ac06f4006b011f001ac0844006b0035001bc13a4006f04ad001bc0184006f002b001bc0064006f07d9001bc01f4007900358023800d6006600358257800d6000e00108019c18c4006700470019c0184006706030019c1fa40067007f03f24007e0a66001f82808007e0a32001f82648007e0422001f800c8289a003b0009000ec20a4003b000b000ec1b14003b0825000ec1adc003b0997000ec28ec003b000d000ec209c003b0823000ec0464003b06eb000ec1b9c003b06df000ec1b94003b0031000ec0074003f0035000fc0844003f0037000fc007c006704a30019c0b74006700330027c1da4009f03c70027c013c00d7033f0035c0cec00d70a1f0035c1c7400d7006b0041c0e1c0107038b0041c020c010f068d0043c233c010f073d0043c11d40685008383628020e0dda008383758020e0faa008383ee80e8a00d708270035c208c00d704c70035c13fc00d705170035c0064144d001f808c8007e0012001f84118007e104e001f84148007e0016001f84cb8007e104a001f835b8007e003a001f801a8007e006e001f81088007e0062001f81378007e1476001f808f8007e00d6001f80418007e009e001f80438007e0ba2001f82638007e003e00b58227802d6081600b58391802d60a2e00b5827f802d600320a268043c11fc010f01190043c0844010f00090043c20a4010f000b0043c1b14010f08250043c1adc010f09970043c28ec010f08270043c208c010f011f0043c24dc010f03810043c11cc010f033f0043c0cec010f0a3d0043c01ec010f02ab0043c1fbc010f02570043c044c010f010b0043c13cc010f07590286401ee08e6007b815c801ee057e007b803c801ee00f6008780688021e01ee00878087826da009f047f0027c047c009f06eb0027c1b9c009f05cb0027c171c009f004f0043c0e1c010f03810043c0e2c010f071d0043c15d4010f05870043c157c010f04970043c2684010f02570043c02d41315008383628020e1476008380418021e0e96008782398021e01260087849b8131a010702110041c088c010702cb0041c0aac010707ef0041c095c010701130041c01dc0107009303ec401de147600778263801de070204b88035c1b1400d70a3b0035c0f2400d703c70035c1bfc00d704730035c013c00d7074b0035c088c00d702cb0035c1fbc00d701130035c1f6400d704c70035c11340995004f82e58013e089a05c6801bc0844006f026f001bc18cc006f049f001bc1b14006f0a3b001bc047c006f02db001bc093c006f02ab001bc0ae4006f02cb001bc0b34006f02cf001bc1ecc006f00370027c11fc009f03c90027c1bfc009f04730027c1d2c009f04c50027c03ac009f006b02ba400de049e0037816d800de0dc60037836e800de0dc20037836f800de0dca0037800d800de12ea003784d2800de092e0037811f800de092a0037811b800de047200378116800de106a003783f0800de109a003784d3800de10320037840a800de101e00378404800de0afe00378273800de099a00378359800de0e86003781c2800de06d20037834e800de128e034e801ac0074006b0119001ac0024006b0823001ac209c006b0031001ac002c006b0997001ac047c006b0829001ac2094006b0037001ac14c4006b02db001a400de0a6a00378004800de105200378005800de0d8a00378412800de0d6e003784cb800de023200378413800de10460037808f800de0dd600378373800de089a003781e3800de0e3a0037823f800de070e003781c0800de07160037824b800de0a4200378291800de0a3e003784d0800de04ae0037805a8262a006b09f5001ac200c006b0809001ac203c006b0815001ac2064006b0a3b001ac12c4006b01c3001ac14d4006b026f001ac18cc006b06c5001ac1adc006b06eb001ac1b9c006b024f001ac00d4006f0205001bc2804006f052f001bc1a14006f0755001bc113c006f0723001bc11fc006f071d001bc13ac006f0497001bc078c006f001b001bc0a1c0e25) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x47f0001c128c00070003001bc14cc006f0531001bc1124006f00a100384000e08fe0003851d8000e0232000380048000e104e000384118000e023e000381088000e000600378030800de003e0037801a800de038600378015800de0032003783ec800de00fa003c800fc0214003f008902624000e08fe000380048000e104a0003835b8000e1476000380068000e0232000380018007e003e00378262800de095e00378264800de011e00378224800de095a0037851f800de0d3e0a56800fc128c003f0827000fc208c003f011f000fc024c003f00d3000fc2704003f07ad000fc0914003f02cd000d4000e0232000381088000e09460003823f8000e0012000384138000e10460003801a8000e0386) (ReplayFast.packedGroup 2 0x378297800de0a6600378239800de13ae0037819a800de13b200378283800de0a6a003780fd800de05ae06f88001c0464000700090001c00340007000b0001c0074000700070001c20a4000706c50001c2094000706b70001c265c000708270001c208c0007011f0001c24dc000703c90001c0f140007))))
def a21 : List (Nat × Nat) := [(1,0x7f03cc19c0a004f013c09a040), (3,0xe203f81e60e1066030413c07f03c013c09a040), (14,0x7f03cc19c09e03c813c09a040), (15,0x1e60e0048008403e01d), (25,0x27813005e02480f8076037010007c03a019), (26,0x4041fc0f3078038018207f03c017809e04d01d80dc040010), (27,0x8003f81e60e0060828413c07f03c01b80bc05002680ec06e01e), (59,0x1e60c105881c005c010), (61,0xbf83cc1820bb05b82b814209e02f013c07c03b01b80c003e00e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d90002c1b5c000b033f0002c0d04000b033b0002c13ec000b05130002c011c000b06310002c180c000b00610002c18f4000b00190002c25ec000b07350002c01d4000b020b0002c083c000b00590002c1f94000b08470002c216c000b07e10002c078c02b5000380048000e0016000384cb8000e1476000380068000e0232000384138000e10460003808f8000e104a00038001800160a56000582608001604220005801580016000e000583aa80016003a0005823980016067e0005819d8001609f20005828880016008e00058318800160c06000585138001614260005800b8001600fe000582b88001600b6000581c280016000a055a800ec001c003b000b000ec28ec003b000d000ec000c003b04c1000ec14ac003b0009000ec20a4003b06c5000ec2094003b06b7000ec265c003b0937000ec0f14003b05b5000ec113c003b004d02dc4001e0006000780068001e0a8a000783728001e09b6000784c88001e0ff2000784318001e1002000784038001e101a000784098001e107e000784d38001e14aa000782ef8001e0232000782958001e0422000780058001e1476000782608001e0012000784148001e0d8a000784128001e0d6e000784cb8001e104e000784118001e023e0007824e8001e0b66000780e68001e01260007800380076126e001d81e2800760b6a001d825180076009a001d82dc80076135a001d8224800760c66001d813780076025a01248003c28ec000f000d0003c1304000f052b0003c16cc000f00930003c0734000f01190003c0844000f00090003c209c000f08230003c047c000f08290003c001c003b026f000ec0b74003b003b000ec13e4003b0335000ec1444003b09a3000ec0184003b09b9000ec1f4c003b05b9000ec1e640b690007851d8001e001a000782608001e0b66000780e68001e0a8a000783728001e09b6000784c88001e0ff2000784318001e1002000784038001e101a000784098001e107e000784d38001e14aa000782ef8001e0a56000780158001e0232000781088001e0012000784138001e10460007808f8001e0b6e0007800380076135a001d822980076009a05b48003c16dc000f0a3b0003c1304000f05b30003c024c000f09d70003c1e94000f03350003c123c000f05110003c2764000f00610003c16e4000f02d703c04000e0012000384148000e0016000383628000e104a0003835b8000e132e0003851d8000e001a0003808c8000e104e000384118000e023e000383758000e0dd2000383738000e0db60003836c8000e0dae0003800e8000e000e00038001800d608e60035801b800d604220035801a800e6078e0039823f800e6009e0039801c800f6007a005580df8015605c20055816b8015600a6005581c08015607160055851e80156019e0055838e8015613b20055821780156066a0055821f801560a020055826480156132a005584a18158a007b0473001ec28ec007b0a39001ec1314007b0335001ec070c007b002b001ec1454007b0019001ec284c007b007d001e400e6023200398004800e6104600398413800e6104a0039835b800e6006a00398027800e6042200398239800e614760039808f800e600720055851c80156098a0055819a801560056005584ec801560a2a005582e58015614260055815c8255a00730119001cc002400730823001cc209c00730825001cc1adc00730035001cc013c00730211001cc11cc00730997001cc003400730829001cc1bb4007306e9001cc1b9c007301bf001cc00e400ab0055002ec126c00bb005d0035c175400d709d70035c1e9400d7043f0035c26d400d703170035c0d34072d005d8362801760dda005d8375801760dce005d838d801760e3a005d84ec8017613d6005d81928017606be03a2802ac046400ab0009002ac208c00ab0827002ac11cc00ab0211002ac06fc00ab0825002ac1adc00ab0035002ac013c00ab0039002ac11fc00ab0a3b002ac047c00ab0829002ac014c00ab0381002ac28f400ab007b002ac033c00ab02ab002ac1e6400ab00fb002ac124400ab0079002ac088c0e95005382e78014e0ba2005384eb8014e066a09d88027c0844009f011f0027c093c009f02570027c01dc009f004f0029c173c00a705890029c0df41369004f80158013e08fe004f82398013e1476004f83748013e0dce004f81c08013e0716004f82c58013e01a2004f82aa8013e0e72004f803e8013e123a07e0801ac11cc006b0a3b001ac0024006b0827001ac2094006b0823001ac0464006b04a3001ac00d4009f05c90027c20bc009f04e30027c1324009f05df0027c2644009f0a550027c269c009f08190027c2054009f080f0027c2024009f08030027c013c00a7024f0029c173c00a7044d0029c175400a700b70029c26ec00a705010029c0cd413a1004f851d8013e0992004f80158013e0b92004f80df8013e0946004f808c8013e0422004f80048013e1052004f84138013e104a004f84118013e025e004f80d78013e0072004f80d68013e0302004f82ea8013e009e005382268173a006b04a3001ac0464006b0211001ac11cc006b0009001ac209c006b0823001ac047c006b0829001ac2094006b049d001ac1124006b0453001ac00d400a701c30029c00ac00a700a70029c093c00a7012f0029c06bc00a701ad0029c060c00a701810029c013c00a705490029c270400a7063f0029c0a3400a707ad0029c091400a706f70029c0ae400a702d10029c1eec00a7025d0029c01e400a7098f0029c1a2400a7067304c34013e049e004f82518013e0422004f808f8013e0db6004f836c8013e0dae004f801c8013e135a004f84d58013e0bbe004f84008013e14aa004f84038013e108a004f84068013e1026004f82ed8013e009e0053842c8014e1082005380fa8014e0146005383a58014e02260053816580ab2009f02730027c19640f95003980fc81be2006f0473001bc28ec006f04b1001bc14cc006f052f001bc070c006f0133001bc0814006f0037001cc128c007309bd001cc07e40df1) (ReplayFast.packedGroup 2 0x1e089e000780e98001e0b82000782e18001e0c66000781378001e0c7e000783db8001e1312000781528001e0f6600508002c151c000b06e50002c1374000b09910002c1fe4000b08630002c2004000b08070002c2034000b08130002c176c000b08550002c28ec000b04c30002c047c000b09c90002c1b6c000b))
def a22 : List (Nat × Nat) := [(1,0x1fc0f3067027809e040), (2,0x79838419c0c105081fc09c04d01d80dc04001f), (3,0x70308083e01e60e1067030410007f038813809a03e01d80dc060011), (41,0x10007983c01c00c105081f00f0070)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1334 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1334 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 59, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1334 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<187) : outRef i%2≠0 → outRef i/2<1334 ∧ newAt (outRef i/2)=i := by
  by_cases he0_1 : i<64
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<187 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<187 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<187 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<187 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<187 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<187 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<187 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<187 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<187 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<187 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<187 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<187 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<187 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<187 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<187 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<187 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<187 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<187 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<187 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<187 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 54, newAt (1280+i.val)<187 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1334) : newAt i<187 → wantedMask (newAt i)=get4 s23 i := by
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
    · by_cases he15_18 : i<1152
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
      · by_cases he18_19 : i<1216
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<6451 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<6451 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 59, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<6451 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<187) : outRef i%2=0 → outRef i/2<6451 ∧ wantedMask i=rootMask (outRef i/2) := by
  by_cases he0_1 : i<64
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2.H2 := by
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
