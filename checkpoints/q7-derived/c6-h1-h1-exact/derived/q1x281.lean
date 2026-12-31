import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x1004400217840e1bb46ec0fec94c104c4121bc86f121488511ba993b09a4263097c2a364e81ed1d701c71d607561d541c4647070004ac52704b45ae032410516c01e2049c12305782ae03e429e0a640f606e023a08ac22708981b306c41b006b417305a0164058c0f003b80ed03a80e9 else (if page < 2 then 0xcd042f1088b962e54d3e10a4b981084b973260424325cb90665997f658d95564f992109e02790a0427d09e8be065f9962655192032882072a102100830bdc08fcbe20640be30748bdd0740bda073cbd9658595364f191f2e7014229ec14405140d2043810d0430ae02b7810a2b746ff else 0x4065018091101607681d942d90b107590ae42b5983650815105fc17e045d043044d03902d101d406c0b1405101266e59a46665982659995865059242624d6127089ca36349572588d45259495635089613510e32668d9986595940648c7302ef473a1cd87321d8075f6688abd165598a)) else (if page < 4 then 0x2ea8ba92ead09f49e19f167b19a865a994464a117226a09ae26b09aa276c96d25a914f25ad15125b11bf479d15021c887821c510321cd10221d910147507101c6070f42647161c3871546f109710dd0fd10f108f423843943e90f966ed9a765a428b0a311540b150b8086c247091901c else (if page < 5 then 0x67259a047b8f1f3c70f1b3c64ef73be4efd47a8efc47a4eff47b12a26865a0f67cd9c8667ce693998e6165f4ded4708e4747051c449f9a0e67c99ed677d9b566a599e661996b45ccd6f35d0d9b3674d4f3530d4d4ac0cb332c8cb94428cb14424cb7442129d4a3cb3e2ea0ba72eb90a1 else 0x57a95e90f8d44e53fd4bf0a45511503d49054094fe53f540a522d4db08754d952214865214199054c154055545e5135407501540450000d76870f7d3f4cfd84928fd4492cfdd4bc4fd549312f249412f34ceda1f6879a1b68459f567019ac662596e65812043cf0f3a3ce4f376869a10))) else (if page < 9 then (if page < 7 then 0x527cb852df4b7f2e08b812b40ad22b4d428509d6e650996de50916da508d6d92a609b226e09b626d56165949543583960d59b5547584953a593960a59ac93624dc93e24f0939543965320d484320dc83853607501d3d63b526149758cd63252596171b1c6d81b2c5a816a541d506d5ed else (if page < 8 then 0x5d2d77859f174c59c979f59e174a5e80ecf3b60ed43b48ed05dece153868e16385d5f95ba16ea35e0d7955915585c0155655717315be56f8557d7445bed72e5cb56f75d08d2d34d0d2e34bd5165b8551c5b8d7175b8173231e0c8b31f4c7a31ed7192f48bd02f454a35c694a25c55712 else 0x60dd4f944d115f45a916d45a116145bd16945b10f453a54e85fbd4e75fb57ec53997eb5fa94a960b14a6609908251b946d5fa146c5f8542e600d42a5fe57f840a502840bd02740b902d409902c40ad02a3ef4fcb3f0cfbe3fd0ff83fc16905d78ffd5d7d68f5eecf423d0d6775d25679)) else (if page < 11 then (if page < 10 then 0x4aad2aa4aa173a5ce573f61217385cf98475cf584663192964a152804a057095c218225c1d70e608570d60818b749c9246491524349092415a098545a0d8505a151f347bd65c59898415985840598183f47251ca58a1627606d626606962b60651b655c183b55bd56e61398126045838 else 0x77018804640b85f4d7d75f557d85f698d55f598a85f6d7dc4e4938f4e3538c4e2d7bf5f157c64dc53704dbd36d4db97b362658ce62753414cfd7a45ea18935e8d7a75ea5895632d3364cd53324cd1333621d3144c5578361fd87e62058bd4bb52ea4b952e84b9d7545d59750616d8cd) else (if page < 12 then 0xc5c3150c503070c042f20bb82ec0f183bc0e0c3760b543670d5c30d0be0fd000010074ea53964de13464cf531c4c4d3094be52b54a8d29349fd26e494520047b51dc471518d442d0a33d68f3239ecdb43680d5d32e8bef2ebcaf22abca77277097821e476c1c685ce15dc4400b3024e else 0x3a48e8437ecdf3372cdc03460d1033e0ce3335ccc83140c3c3090c172ff0a6b298c51029184f028f091f245c8ec1270499206c8131f6c7c11ec06ae19dc63c17b03bf0e903990e203870dd43740dcc3780dc83710dc036f0db836d0db036b0d8035a0d2c3400cf033a0ddc3270c7831b)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x1fe87f21fb87ec1fac7e31f847e01f487b81edc7a71e647971e587ea1e107761dd46a81a2868119b866c1988660197c65e1958652194465018d063318946a719e060c17f85fc17ec5f917d85e217845df175d2ca48910dc435106513d0f9513c4f833db44e93d904e83af0eb73abce9b else (if page < 15 then 0x2c34b0b2c28b092be4af848950d529450662928f96291cf843db8a3f28f8eb03a14a343444a2033e4cf03390a1c3144c3d30c0c252838a0c2ff4b632ce4a0027fcb142c0891a23e88f123bc8ee23a08e5238c8e123608d523508bb22e08b722b08a92294899225c896225091923b4883 else 0x2280f269d9a6243590d0418504f3e18f6f3da4f603d74f5b3ac4eab3a54e8c3a28e863a00e7d39f0d123428cf233a4ce5337ccdb3368cd13334c5230f8c3230a4c273098c203070c1b3048c10303cc0e2fd8bf42fccbf22d90b4a2cf4b3a2cd4b332cc4b302ca0b262c94b242c64b18)) else (if page < 17 then 0x2bc504949e5024408d263299d2a149f527a49a926649885ca412101f46f886b32ac8643cac86932a8eec219cca43ba870a2e8470239c87082e80e2e2ab856f15c8aaa39bcdb315c0aa836c4db036b8aa72a84a2828289fc27ec567134848611cc1d507241b906c81af04400ef03b0095 else (if page < 18 then 0x57215df5b495d75ed15da5b3979557656cd5e3577157616cc5db576b4fa56c55ac96b15abd6ae57595d056c558455f149d526d4915239489521d4845201429507140850194034ffd3eb4f455935279494508941550253e84f7d3d24f1d26b4c44db24c0d2fd42fcbed2fb10bd4a78aee else 0x5c8d831631d6ed5bc18bb5bb980862e16cf5fd17f35ab16bd5af18ca5aed8bc62e56ba62cd8b062b164860c1891591982e580d600580960161e980561e17f25fc57f061b557857155c1570187b56fd87461c186c4f1100159617365ebd6575cd579e59597335e7578f58897035881702))) else (if page < 22 then (if page < 20 then 0x4b7d58e219498e54c1586459553415f537204c8e13565d6d44bacd3c2a18c7c48d98105aa53bb22bd47834e93ac4cc484635b4ca735cc9af1b480d83ee4fbb07ad5734d986cd2aed35b4d6936a26b4d712cfc1c24b909874eacfca5f352a63cd508d61d98b5638177063697225c95833 else (if page < 21 then 0x14dd08509955623ef0963358ceef20c168b20bc960398139131c897e3f154f44ff555904d420e597543b60d06eb5e1d6ab55e957926917a64e2026855d15774fe0c711b4c7372e7d2e3554572911586fe53d4863274978854c412e5ed95bc35dd588611581f08c8fe95688fe60484b84 else 0x27d91dd492519046e11ba21206db495925749d1260497d25e478d1e2467d19e467519c43dd0f60b352f04a692994a6c030010908742192fb4bf0fcf5f20f7944f179a3b797723899a7769cda6f69ada656991a636985a606979a5d6971a5b6969a596959a55694da526945a4d6930035)) else (if page < 24 then (if page < 23 then 0x5216aa5d694105bf8d3101193b957846e24f9897a5b106e63974a79268cf0c51f9477005c9f427c4015114c02e00b001b2f30bc52f0cbc22f24bca2f34bc62b34aca2b30acf1d187411d1c74b1cfc5a606981a806800dd3330e253890e2334d4c8e3234b882e1ce873f34fcc3b749f7 else 0x49ccbd749c4d5409f021114d16104339255455c6e72d68f1e259072b4968c880a1d4b8561d28a4df0c49078c4441a74c9e69a004d45601282e012c42f99253471cd514df47121120ee8359000709dcfb51cd425709a82861109362080979b5aa01ff1c8d6a15b053f725a4be4352c04c) else (if page < 25 then 0x2e48ef627e487d452c87a3e14e124fb4edf253d6d73f10e5628654f853cd3af32bd53e32940320fcc839178160f63714b9077820b3ebc3f509680c61cf012a48ec6d901246e052f42762a0c1f85bd813a4f7413e1b0d2de3c34ab94c84a7c327d7ac5ef0b8c3b9cab455c586920fcee0 else 0x1a7a4bb133c5628f874e88fb64ea01e535fc4074e8cfe3562570a3f954b7441d86a0b3873369a92582ee55db46cd3c1101579708486764f18b8d)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0xa0024008810900f6014402282ef03ce03fc17980590b3800a429f0538004602bc02a84fc027213a006c80d70116037c258000f0016128800d846e08b411600178424082806c402e807f01ea0df81b50013062808e414b0143050000b413601c30062000c0fe00010300028c00b81c70072012c01d8049 else (if page < 2 then 0xda04347330e360102386070b00ed1bbc37700c68dba1ae833d06760075006a029c0fe82e505da2f801278bd00346040c5410a5c05e22238035885c10a020f8418082e105820a8407080a0ff8009c3f9013b0f4c1e8809480c905d2013c00c812f00a603dc05c8021007a044401b809500e205240158087 else 0x13601ccb92171e2e385c68b8a014101e60b1417e82cb022e0544a8915100132032ca8113f20bbe4e7003485eb26084bf812480fb25f44be097b064502664ac894f129a023a4a48168926a24c4473087d10dc21b4436003c90be033a015c08a9094211c06b484002bd049a0c141288259008e095c00f8ee0)) else (if page < 5 then (if page < 4 then 0xbe8180fe21fbe003a01f4fd71fac3f247db00939f5c3ea07d20fa31f423e387c38f851ea00246020c0aa9e66020a04f416f82cf00c676f8ecb016701de74480f882e704aa0194661812136846bf80f59acc359402ac15f9a72028e077c046814505826568ca10025315404fc0e480672f785dc0bad01fb else 0x1d2a289449289005f6a1e808082eb01129fb13f527da03769e3013fa782013e069c066801502569d800b4a7504e9c9d213a22740000e9c0137f26f24dd09af810482774d409a58006a678008203f532225d8007e97092dd25b84b6c96a1254246003da02cc0e780b7020e0664056a298452c0c05133220e) else (if page < 6 then 0x5c2802456c001e301ce01bd689014b0562b1716062bc0576c0b855bb2b7456e0adb95b42b6656b8ad695ac2b5656a8ad495a82b4e5698ad095a02b3e5678ace959c2b365650ac6958b2b145600abe95750033558c0314030aa8854bca95952a2a525418a828092804d013a016d4cc29860576a5b94b5028b else 0x21e0885a6a02f961acc3500638043026abd097982f2e0586bbc977602e303febac00c28223)))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x600fa00ec091065007002f804305e807f01840a903100da038c15103fc0190518034023802d012c03a01381480008000020c0390630117044c0470004003011406f055000b007400e010403201580c800bc04802040fb008404d001412c005003d0090119008c03e048c03f0028008 else (if page < 2 then 0xd81160290194012801702dc194037c078065013f05ec19406501940098194065002900a01940650194065012d02b805006341520650194065019406500490420194042819400b8105034819401b8194001819404bc14702fc0af0650044065017e06500cd009c137010019403a807b else 0x65019406501940650194065019406501940650129038019406501940650194065019406500e906500b2065019405e0042033c0cc00400b803180e6015002b065018b027c194013019404ac05103d414903ac0d8065009b065019402cc08d0650046064c07e065003c041c0e70198139)) else (if page < 4 then 0x60c06d0300194065019406500dd065010b035419400dc19405f01940338194065019406501940650194042419406500c500101940030194065019404cc1940650194065001a065008a065019404b8194019c194065008f0650106065019406501940650075065019406501810650194 else (if page < 5 then 0x4c419406501940470194065019406501940650194065019406501940650194065008402080db065008501a408706500a5065019406501940650194065001206501940650194065019406501940650194060019206501940650194065019406501940650194065011d06501940650194 else 0x6500b504ec190065019400d406300e006b04e004f037006c06101720394194065019406501940650099039019402d019406500b6061c0cb0344088050c19406501940650177065019406501940650194065019406501940650194065019406501940650194050019406501940650194))) else (if page < 9 then (if page < 7 then 0x6501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406500860650102 else (if page < 8 then 0x6501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194 else 0x6501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194)) else (if page < 11 then (if page < 10 then 0x6501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194 else 0x6501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194) else (if page < 12 then 0x650194065019406501940650194065019402a01940650194065019402ac19406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194 else 0x650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406500a006501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x6501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194 else (if page < 15 then 0x6501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194 else 0x6501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194)) else (if page < 17 then 0x6501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194 else (if page < 18 then 0x6501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194 else 0x6501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194))) else (if page < 22 then (if page < 20 then 0x6501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194 else (if page < 21 then 0x6501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194 else 0x6501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194)) else (if page < 24 then (if page < 23 then 0x6501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194 else 0x6501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194) else (if page < 25 then 0x6501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194 else 0x65019403641940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194065019406501940650194)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x184042019008c101080640238408202100ec101080740238404201d00cc1010807403308074032011c2041010807f0808403e0118202100f80470808403e0198202100f80670808403e01d8202100f8076100f80740331f08cc7813c05e01f008003e01a00747813c05e01f008003e01600747813c05e01f007c0340160077c036017007c742331c04e017007801d00d00500196c07601f00df601f00d802ed80ec03a01bb601f00e806fb00f8074037f00e806c01719088e102c80840331804c00e004001900b00500111804c016007002000c80580291804c016007002000c80500110807c0320178b025806c01e00c005c024006ae01f00b801eb807c0320178802400a0030010004401c00c8802400a0030010004401c0088802400a00300100044018008a20110068026780bc03e00f9e01f007801e780bc02200f9e01f008803e7804401e0079e011007802e680b403a00d9a02d00880366807402200db403a011006cd01680340173403a00d005da01d006802ed008803401724052019004c9014804401324032011004d20190088026480a401200792019004801e900c802400f48044012007c8044012007,0xd790d4b0d1d0cef0cc10c930c650c380c0a0bdc0bae0b800b520b240af60ac90ab30a4f09eb0987095b094508e108b308860858082a07fd07d107bb078d072906c50661063405d005a20574051004ac0448041a03ec03be039003620334030602d802aa027c024f022101f301c60199016b013d010f00e200b400860059002c0000) else (if page < 2 then (0x4c016004001880b80580280087102080c402304062029008f101880b40530406202d014f102080c405f0406202f008f101880bc053880bc0520118203101780a7880c405e02dc405e02d008c101880bc05b880bc05a0299784b65e12997847e5e11d9784665e1119702b807c03001780a804c00e9702b80dc03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00e9702b80dc03e01780a804c00efc06202f015cb42532d08fcb423b2d088f103680c405b2c05600f006002d01500900192c05601b007803001680a80492c05601b007803001680a80192c05601b00780300168090019b406202d015e202d0158037f01d80bc0572a05500e805c02c0158088015ac07602f015f602f015802f580ec05a02bec05a02b005eb01780b4057780b405600bec05e02d015ca423f2908eca423329088f103480c40532805400e006002901300900112805401a007003001480980492805401a007002901300900112805401a0070030014809001126053019806c02e013808800d9c05e027003ee02f013801f380a404e007ce037014809f380bc052027bc052027003ee02f014809f08104042019,0xd830d1f0cf10cc30c950c670c390c0b0bdd0bb00b820b540b270af90acc0ab60aa00a8a0a740a5e0a4809e40980091c08b808540827081107fb07e507cf07a1073d06d90675061105e305b60589052504f704ca049c046f0441041403e703d103bb03a5038f036102fd0299023501d1016d013f011200e400b60088005b002e0000) else (0xda0510268116e814409a0459a04b0228036e8134096045d604f025802ed813c09600bd605b027812f5816c09a04b9e04d025802f5813c09a04bb604f026812e92129a48466900c803401600a004902300228812408a0099204702280273813c08e007ce057027811e7812408e007ce04f024811f1409a045002e2819409a045c502a813408b8a0490228017140ca049022e28154092045a084ee8212fa084b682129a0847e8211da0846682111a0030008203e01e00e0060020a0030010004101f00f0070030c102080c40438204101f80870408203f018ff01f80bc03ffc07e03b00fff01f80ec05ffc08203f00fc101f80bc03f0407e037017c101f80ec03f0407e03b017c101f80ec06f3b097cec25b3b08fcec2333b088ce817403e01e00ec06402a00d4e817407a01f00f00760320154e817407a01f00f007603200d4e817407a01f00f007602a00d4e817407a01f00ec06402a00d7b01d80ac037f80ec05601b9b84be6c0b603b00f8070037019009a6c0b603b00f8070037019005a6212b,0xc0c0bde0bb00b820b540b260af80aca0a9c0a6e0a400a1209fc09e609820954092608f808ca089c086e083f081007e107b207830754073e0728071206fc06e606d006ba06a4064005dc05ad057e054f052104f304c504970469043b040d03df03b1039b0385036f0359034302df027b021701b3014f012100f400de007a00160000))) else (if page < 4 then (0x1e40d2065014f10348194053c40d2067014f1034819c093e40e2069033d8429f610a6d8425f6108fd8423361088d801c008003081780b80580285801c006102f01700b00500105801c008003081780b80500105801c008003081780b00500105801c008003081700b00500104081840ba021fe05f027807ef815c09e01ffe05f02b813ef816c09e01ffe05f02d813f0817c09e01ffe06102f815ff81840be05bc205f02d813fe817409a01dfa06102e80770817409a01dfa06102e8137081740aa01dfa05d02d8137081740b601dc205d02d8136040f206102cf902c8124033e40c205900ce102c8124033e40c2059024f902c815c033640ae04900ce102c815c033e40c205902be102c815c093840a2049008f1030814409b840a204f008f1028813c093840a204f024d10278134023c40a204f026e1028813c09b4f09dd3c25f4f08fd380dc05e028013c09404600753819c05e028013c0940460076781bc0be04fcf027812c01f9e05f027812e980cc03601700a004d02500336813408a00dba04d02280376817409a045,0xc5d0c2f0c010bd30ba50b770b610b4b0b350b1f0b090af30a8f0a2b09c7096308ff08d008a208740846081807ea07bc078e07600732070406d606a8067a064c061e05f005c2059305650537050904db04ad047f0451042303f503c70399036b033d030f02e102b30285026f0259024301df017b014c011d00ee008a005c002e0000) else (if page < 5 then (0x2fa141be84b6f80fc04001f40f40740360172f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f3d81ac0b603bfe07b02d80eff81ec0d603bfe07b035816fe81ec0d603bfa07b035816ff81f40f603bfe07d03d816ff81f40f606bbc85c6f2161bc853ef2141bc84b6f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f803c81d80e806802c00e2ee127bb03d80fc07703901980ac036fe077033815fc81dc0ce037f2077033815ff81e40ee057fe07903b819ee2161b8853ee214db88526e2137b884bee212db884a6e211fb803c010007103701b00d0050b803c00e206e03601a00a0030b803c010007103701b00a00308103881a40630207103680c7f81bc09e02fde06702780bf781ac09e02f8103e81c40dbf40da04d016f1036813405bf40e206d016fd03881b409bb40d604d016fd03681ac09bc40da06b016f103681ac09bf40e206d035c081e40e2069b403a00e00690330190090028f206902480a7881a4092029f207103480a7c81c40d2049,0xcaa0c940c7e0c1a0bb60b520aee0a8a0a5c0a2e0a0009d209a409760948091a08ec08d608c008aa0894087e081a07b60752073c06d806aa067c064e062005f205dc05c605b0059a0584056e05580542052c04c80464040003d103a203740346031802e902bb028d025f0231020301d501a70179014b011c00b8008a005c002e0000) else (0x1ae09f04c825edc13e09904be8028012208e0460220021620a10488226c4142091047d8824411e08dae04f024011e08a043003b3c15e09f047e7827c11e087cf04f823c1179e0af048823f3c13e091047d7827c12208f9f048823c10f3e091047822f7419a09d046e602b012008d04502100199a0ad04e82373415a08d045e6827411a08bad04e8234117940aa04d023811808b0056402601200890430210011900a8048022410c0840046402a01300890430210011920a904c822724132091044e482a4112087c904c822410f52099044821e64122089043e3029812c08e044021c00d810bbe0020008103f01f00e00600204081e40c20418103c81c4083020790388186040fa061020c081f40e20618103e81e40830207d03c81c6040fe061020c081fc0e20618103f81e40e30207f03e8186040fe07d038c081fc0fa079bf85f6fe179bf85c6fe161bf853efe13bbf84befe129bf847efe11dbf03f810007f03d01d80dc05ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebf03f80fe07a03b01b80bc03ebe85c6fa161,0xcf10cc20c930c3d0c0e0bdf0bb00b5a0b2b0afc0acd0a9e0a6f0a400a1109e209b3095d092e08ff08d008a1084b07f5079f0749071a06eb06bc068d065e062f05d905c3055f0530050104d204a304740445041603e703b80389035a032b02fc02e602d002ba02a4028e02780262024c0236022001bc015800f40090002c00160000)))) else (if page < 9 then (if page < 7 then (0x5782b415608be805c02c01520a605200a3a01600a90530290110028e805c02a414c0a404400a3a01700b00548298110028e805c02c01520a404400a2d815c0a8053828810c026e605b02a014e0a2043009b9816c0ae053828810c026e705b829c10fce0af053821f9c16e0af053db82bc14e087e705b82a414f6e0a9053821f9c15e0a9053d782a414e087b705782a414fc80ac054029414408401260028413c09c04c0240041c00c0050827813809801070030014209e04e0240041c00c00508278130090010708304142099e1060828413bc20a104e82478414209d04ce0828413a099e1060828413f820a104f82470414209f04cd0827c132091c1050827c13b4209f04e82670417e0a104fdf028013e09a04b023803dbc0a004f826812c08e00f6f02f814009f04d023803dbc0be050027c12c08e00f6f02f813e09a04b023803d7e0a104f823f841ba0a104ede028013a09a04a0230039b80bc050027413409400e6e02f013a09a04a0230039b80bc050027412808c00e6e828413a08dda05d027813809b049006b6817409c04d824811401adb05d827c137b609d04d822eec13a09b045ed827c13a09bbb04f82741373e09d04d822f841b20a104cdc028013209604a0220031b00b8050026412c09400c6c02e014009904a0220031ac0b604c025c12408600b6b02d813c097049021802dae0b704b821f5c13e097043eb82dc132097,0x102b0ffc0fa60f500efa0ea40e4e0df80da20d4c0d1d0cee0cbf0c900c610c320c030bd40ba50b4f0af90aa30a4d09f709c80999096a093b090c08dd08ae087f0850082107f207c3076d071706c1066b061505e605b70561050b04b5045f043003da03840355032602f702c80299026a023b01e5018f013900e3008d005e002f0000) else (if page < 8 then (0x1fe0bf05d82bffc17e0bb05bff830417e09fff06082fc15f820bf057827ffc1820bf05de082fc17609fc105f82ec15ffe0fb05f82eef81780bb05902a813403afa05f02f01760b205500ebe817c0bc05d82c813403afa05f02f01760aa04d00ebe81780bb05902a813403aff07b82fc16f7c0b805b82c814c09601b7b02f81700b7059025806dec0b805b82c814c09601b7b02f816e0b2053025806d7e0b7053825efc16e0b3053df82e416e0a7c005882b81580a804800c3c01620ae05602a0120030f106082c4123e20b10548247c41820b1054e082c4152091f105882b4123e20c105882b7c41620ad054e082c415a0a9f105882bc123e20c105882bf041620af054f882c415e0adc105882bc15b620af05682a70417e0b1057df02c015e0aa053023805ddc0be05802bc1540a60177702c015e0aa053023805ddc0be05782a814c08e0175f82bc14e08fbf05782ac14f7e0b1057823efc1620af053df82c415e0abb105782ac14fe20ed05882b6f01600ad055029011802cec05e02c015a0aa05200b3b01780b005682a811802cec05e02b41540a404600b3b01780b0056829011802cbf05d82bc157d40ba05702b01560a20157502e81580ab0510228055d40ba05702ac14408a0157582bc15608beb05d82bc157760af055822fac1760ad055f582bc15a0ab,0xf410f120ee30eb40e850e560e270df80dc90d9a0d440cee0c980c420bec0bbd0b670b110abb0a650a360a0709d80982092c08fd08ce089f08700841081207e307b407850756072706f806c9069a066b061505bf0569051304e404b504860457042803f903ca0374031e02c80272021c01ed0197014100eb00bc008d005e002f0000) else (0xe1068833c19bdc0de068033c1940c60476f034019e0ca063023809d9e0c7047813f7c19e0c7027ef833c19604fcf065831c09fa20cf047813f7c1a20cf027e8833c18e04fd1067832c09fd80dc068033419408c02676833418a08ddd066831411bda0dd06683174419a0c5046f6834419a0c5dd068833418b9a0cb0628237b419a0cb062ee83341960c5db067832c117d60db067832f3c19a0cb045f5833c19a0cbe806c03401920c60440123a41920c5044ec832418a089e906c832418ba20c90628227a41920c7062f3833c18e087e706b833c18f9e0c9063821f9c19e0c9063eb833c1920c7e5062821408baa0c50428117941aa0c5022e6831410a045e5066831408baa0cd06281172418a085022f2832418a045d5064831408b9a0c906281170417c0bc05c02c014004080030417c0bc05c02c00810006082f81780b80500102000c105e02e01600a00204041820a1020c041820b1020e082c41420418083041620a180830417a0b180830417e04180830417e0b1c105f82c41430107f830417f800bf05d02d815c09e01f7f02fc1740b6057027807dfe0bf05b827ffc17e0b7057ff82fc17609f,0xd500d210ccb0c750c460c170be80bb90b8a0b5b0b2c0afd0aa70a780a490a1a09eb09bc098d095e092f090008d108a20873084407ee07bf079007610732070306d406a506760647061805e905ba058b055c052d04fe04cf04a00471044203ec0395033e02e702b702870258022801f801c801980169013900e3008d005e002f0000))) else (if page < 11 then (if page < 10 then (0x7e03c01da0ea07203300d9f80f007683a81c80ac0367e03b41d40e406602b00d9fa0ed06682b7c41da0cd056fe83c41da0adfd07883b419bda0eb06682b7f41da0eb056fe83b41d60cdf107683ac15be20ed0758337f41e20ed075fd03b81d80eb06502a80d5f00f007483981c80c80347803a41cc0e406402a00d1f00e907303901900a80347c83a41920a9f10748324153f20f10748327a41ce0c9054fc83a41ce0a9f9074839c193e20e907382a7c41d20e7064fc83c41d20e7f607703a01ce0c6053019a000e106f03701b00d00304001c20de06e03601400608003841bc0dc06802800c10007083781b00d00500182000e106e03601a00a00307f837c19e09fff070837c19fc20df06b827f841be0d7067f0837c1b609ffc07003741b40d40660173801ba0da06a033013805cfd06e833413bfa0e106e8277f41c20dd066fe83741b609dfd06e836c19bc20dd06d8277841ba0db066fc03641ac0d406402600b1f00e006c835019009802c7c8364192099e106c8324133f20e106c8327641ae0c904cfc83641ae0c9e106c835c133c20d906b8327d81bc0d806b831812c056f10708344123e20e10688337c41a20cf048f0834419e091f1070834419fe20d10678327841a20cf064f8834419e0cd,0xe830e2d0dd70d810d520d230cf40cc50c960c670c380c090bda0bab0b550aff0aa90a530a2409f509c6099709680939090a08db08ac085607ff07a8075106fa06a306740645061605e705b80562050c04dd04ae047f0450042103f203c3036d031702e802b9028a025b022c01fd01ce01780149011a00eb00bc008d005e002f0000) else (0x11600b89004c3801e1400b0107883841830107c83c41830107e83841830107e83c41830107e83e41830107e83e41e30107f83841830107f83c41c30107f83e41830107f83f41830007f83e81ec0ee06f01fa000ff07d03d81dc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0fa07b03b81bc0be03f7f83dc1be0bfff07d83dc17f0107f83dc17f0007e83e81e80ec05e01f2000fd07d03d01b80bc03e4001fa0fa076037017807cfd07d03d01d80dc05e01f2000fd07a03b01b80bc03e7e83ec1da0bdfd07d83b41bbfa0fb07a83b6020fd07d8377f81f80fb079036817407afc07d83c81d40da05d01ebfc1f60db05dff83ec1d60bbff07d83ac1b7fa0fb06d82eff41f60eb05dff83f41f60bbff07e83ec1b7fe0fd07d83ae000f907b03d01d00b803c4001f20f607a0360170078f907b03d01d00d805c01e2000f907b03a01b00b803c4001f20f40740360170078f907a83a41b3f00f707903981ac0b603b7f03dc1e40e606b02d80edfe0f707382dffc1ee0e706bfc83dc1ce0d7ff07c83dc1affe0f907b839e000f107703b01d00d00384001e20ee07603a0160070f107703b01d00d005801c2000f107703b01a00b00384001e20ee0740340160070ff077839c15ffe0ef07582bfc41de0cf057ff83c41de0cf8083f41e20ed,0xf1d0f080ef30ede0ec90e990e690e390e090dd90da90d790d490d190ce90c920c3b0be40b8d0b370b080ad90aa90a5209fb09a4094e08f708c80899086a083a07e4078e075f0730070106d206a306740645061605bf0568051204bb0464043503df0389035a032b02fc02cd029e024701f0019a014300ec00bd008e005f00300000)) else (if page < 12 then (0x30013c09002000780216c09e04800d803c010ae04f024005c01e00870027012006000e0042d813809001b0070021c00980480180030010c004c02400800180085b026012003600c0043c01260900380043801260900300042e812609001d0042d812609001b0042d81200360098042b81260900170042b012609001600427012609000e00426012609000c00433c18a0c10278114083c506271408901040ff81fff40fbf607bf903cfb81dfd40ebe6073f1038f681b7ac0d7d2069e7033f28197840c3ba05ddb02dec81675c0afa2051cd026e48126fc07f7a03db901cd980cec40635e02fad016d580aea40534e027a5012d1808e840433e01f9d00ecd806e640332e0179500ac880463c01f1a00d,0x876082d07e4079b0752070906c00677062e05f205b6057a053e050204c6048a044e041203c903b3039d03870372035d03480333031e030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0xc805d024c09003ac005d024c08003af005b024c0e0036e005b024c0c0036c005b024c080036ba05b024c074036f0057024c0e002ee0057024c0c002ecc057024c09802ec0057024c08002eba057024c07402eb6057024c06c02ee0056024c0c002ccc056024c09802cc0056024c08002cba056024c07402cae056024c05c02cf004981c0047c0093030008f80146060009e0024c080023c005181000277409301d008fc013c093038007b8013c093030007b0013c093020007b0013c04000f004eb813c02e00f004fc01380930380073801380930300072e813809301d0072b81380930170072b01380930160073c01300930380063001300930200062b013009301600627013009300e0063cc1c00900300043801980900300130021c00c80480180090010cc06002400980400086403001200480200043f816c09003f00d8021f80b604801f006c010f805b02400f00360087982d81200360085b02400e60360087802d812007001b00438016c09003000d80219c0b6048013806c010cc05b02400980360086402d812004801b00430016c09002000d8021740b604800e806c010e005702400c002e0085b02b81200360170042d815809001b00b0021c00a80480180050010c005402400800280085b02a01200360140042d814609001b0042d81200360118043e013c09003c0078021c009e048018003c010,0xfd00f940f580f1c0ee00ea40e680e2c0df00db40d780d3c0d000cc40c880c4c0c100bd40ba50b760b470b180ae90aba0a7e0a420a0609ca098e0952091608da089e0862082607ea07ae0772073606ed06a4065b061205c90580053704fb04bf0476042d03e4039b0352030902c00277022e01e5019c0153010a00ce009200490000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x38019809c0300130039f80c804e01f009001ce006402700c004800e66032013804c0240073cc18009c02000738018009c0300100039980c004e013008001cc8060027009004000e6402e813804801d00733015c09c02600b8039900ae04e012005c01cc8056027009002c00e7002a013806001400733015009c02600a0039900a804e012005001cc0051827008001cb604e00d804601ccc04f027009801e00e64027813804800f0073cc1c00980300063801980980300130031c00c804c0180090018e006002600c004000c66030013004c02000638017409803000e8031980ba04c0130074018c805d026009003a00c6002e813004001d0062d813007301b00633016c09802600d8031900b604c012006c018c005b026008003600c6602b013004c01600632015809802400b0031c00a804c0180050018e005182600c0018c00518260080018b604c00d8046018e004f02600c001e00c66027813004c00f00632013c09802400780318009e04c010003c018ae04f026005c01e00c66027013004c00e00632013809802400700318009c04c0100038018ac04e026005801c00c78024c0e6070e004981cc0c1e00cc04981c0099c00cc0498180099c00c80498180091c00c80300120027800930398103cc180040009f0030012606002066030012604c020660300098040009e40300126048020640300090040009dd024c0e603af005d024c0e003ae005d024c0c003acc05d024c09803a,0x10ba107110280fdf0f960f5a0f110ec80e7f0e360ded0da40d5b0d120cc90c800c440c080bbf0b760b3a0af10aa80a5f0a1609cd0984093b08f208b6086d082407db07920749070006c40688064c060305ba0571052804df0496044d040403bb038c035d032102e502a9026d023e020f01d30197015b011f00e300b40078003c0000) else (if page < 15 then (0x38015c0a803000b8051980ae054013005c028c805702a009002e0146002b815004001700a3301580a802600b0051900ac0540120058028e005181cc0c1c00cc0518180099c00cc0300130047c00c80518180091c00c80300120047800a30398103cc180040011f0030014606002066030014604c020660300098040011e40300090040011f002e814606001d6002e814604001d6002e808003a011f002b81460600177002b80c002e011e602b814604c0176402b81460480176002b81460400176002b808002e011f002b01460600166602b014604c0166402b01460480166002b01460400166002b008002c011db02b006c02c011d702b014602e0167002a01460600146002a01460400146002a0080028011db02a006c028011d702a014602e0145602a014602c01479838013c06000f70033013c060026007b8019009e030012003d980c804f013009001ef3060027808001ec004f01cc08001ee006002780c004000f66030013c04c020007b2018009e024010003dc00ba04f018007401ec805d027809003a00f6002e813c04001d007b8015c09e03000b803d900ae04f012005c01ec0057027808002e00f7c02b013c078016007b8015809e03000b003d800ac04f010005801ee005402780c002800f6602a013c04c014007b2015009e02400a003d800a804f010005001ee005182780c001ec0051827808001ec004f010004601e,0x101e0fd50f8c0f430efa0eb10e680e390dfd0dc10d850d490d1a0ceb0caf0c730c370bfb0bbf0b830b470b0b0acf0a930a570a1b09df09a30967092b08ef08b30877083b07ff07c30787074b070f06d30697064e060505bc0580054404fb04b20469042003d7038e034502fc02b3026a022101d8018f014600fd00b40078003c0000) else (0x8a009002d801fa01cb74c1a17cc1c00cc0300133801980730300133801900730300123801980c80300130091e60e00600180081e60cc0600130081980c00398130081900c00398120081c00c80600180090040cc064030009804802079838017406001d7002e80e606001d70033017406002600eb801900ba0300120075980c805d013009003af306002e808003ac005d01cc08003acc06002e809804001d64030017404802000ebcc1c00ae03000bb8015c07303000bb801980ae030013005dc00c8057018009002ef306002b808002ec005701cc08002ecc06002b809804001764030015c04802000bb801740ae03000e805d800ba057010007402ef307002b00c002cf306602b009802ce006602b00c004c01670032015806002400b3301900ac0260120059e60c00560100059800ac0398100059980c0056013008002cc806002b00900400167002e815806001d00b3301740ac02600e8059900ba056012007402cc005d02b008003a0167002b815806001700b33015c0ac02600b8059900ae056012005c02cc005702b008002e01679838015006001470033015006002600a3801900a80300120051e60c00540100051800a80398100051c00c00540180080028cc06002a009804001464030015004802000a3801740a803000e8051980ba0540130074028c805d02a009003a0146002e815004001d00a33016c0a802600d8051900b6054012006c028,0x1060103f102e10160ffe0fc20f860f4a0f010ec50e890e4d0e110dc80d7f0d430d070cbe0c750c2c0bf00bb40b6b0b220ae60aaa0a610a1809dc09a00957090e08c5087c0840080407bb0772072906ed06b10668061f05d6058d054404fb04b20469042003d7039b0352030902cd0291024801ff01b6016d012400db009200490000))) else (if page < 17 then (0x1dc0ce027d2067023f7034819f6819408ba40ca045da069032eb011f3035f3033eb033f3032eb032e7032d7023805fb815c08f640aa045b6057fa03d00efd01e80b7d0168077e810407b0407a01d8203d016fd01e80efd01d8077d01d80b6080f4077e4072019f2039014f202900cf902080e6080e4033040720298203901bf5012ca015f402be8097d01cf5019e6015cc04be80cf9019f6037019e50168096d01480973011d60239c0472808fa01900ae6013d804ee0139602b005d601b005ec01e00bac01a00bd80340171c04e0079c012007b802400f1401a005,0x6d906b80697067606550634061305ff05eb05d705c305af059b0587056605450524051004ef04ce04ae048d046c044b042a040a03ea03c903a80387036703460325030402e302cf02bc02a902960283026f025c024902360223020301e201c201af019c01890176015701440132012000ff00df00c000a000810060004000210000) else (if page < 18 then (0x3d01780b80590290129ea095f5052d28257d417b7a095bd052fa82e6e412b720a5bd05cfa82cecc12b660a5b9059dd82dc167520a5042d682a414b660a3ab051d3828e94147aa09d04ace826412b660939b049cb824f2c13608bab04d822eac11e08b9b047822f2c11a08bab046822e6c11a08b8f046822f1c14e087a704b821f1c112087a7044821e5c1120878f044821f1414a085c504482168c1274608b93045d1821e4c10f16087a3042c982162c10b0e085f2075032fd03c81d7980cfd81cfa81cfd81ac097bc0d602bda06b015ed035812fd81b40d79c08e027,0x6e206990684066f065a06450630061b060605f105dc05c705b2059d058805730551052f050d04f804e304ce04b9049704750460044b0436041403f203d003ae038c036a03480326030402e202c0029e027c025a02380216020101ec01d701c201ad01980183016e015901440123010200ee00da00c600a500840063004200210000) else (0xed07582afb41d60cbfb07683af9c18e0a7f7073829fdc1de0e7e9073829fa41ce0c7f7074839f9418a0a5ed0728317a41ca0c5f207503981c80a2f3051f5828fcc1d7ce0a3f3073f5839f94147e60e5eb072f38397ec1b609bfb06d832fec1be0dbdd06d826f741b60cbf706b825f5c18e097df06b825f641ae097f706c835f641ae0c7df06c835fd41aa0c5dd06a8317641aa0c5dd06c8357c81b40d606a024bcc127b6093d7049ed835f54127e60d5db06aeb8357901a80cc0640314109a80cc0640314108044fd05e8277f417a0adfd06082f70417a09dc105e82b7f417a0bbbd05d8276f41760adc105e82efe41820b9c105c8267041720a9b905b8266e416e0a9,0x81807f607d407b20790076e074c072a070806e606c406a206800644062f061a060505f005db05c605b1059c058705720550052e050c04ea04c804a6048404620440041e03fc03da03b80396037403520316030102ec02d702c202ad02980283026e022501dc01ba0198017601540132011000ee00cc00aa00880066004400220000)))) else (if page < 22 then (if page < 20 then (0x10007e83c41c80cf06282bc15a0930387f833c15e09f049ce817407f02d80f807803b0190076800c0040010407c0300106e02f013a093048fe838413e09d049ff83f41c80e1067831413e099049813f8419e09f0498246c208003c81d80b002000c805bf41f40f906e03040f91804c016004001900b0022f81700b705702a0126036e605702a014e093f507402c01520a68003f41e20ee074033c19a070b802000e206c030813c06002f9601c40d803c01d80bc05a024ec06082b415208c0164001e40e106a033c19a0c104c82480c1c50668327c81de0e406782bc1459e0af051024811e084e282b013c085016007ba81740ac05582881157004001c40d004f02480c005f760a204f826c10c0848003e41ec0f406482e00f1fa0d505e028013a09a00e5c00f207103701a00c20500185f00fa07a03a01c40c203c016dc010007103701a00a0030b002000c205e02e0140041b00c105c027413208800c67832414c096047022010e0068003841820be05d82e013a0408003841820be05e02e013e0408e00f004001d00d0050019e40df06a033c13e0928003f41f40f406e02ec0f9700a004e826412c08800c4b80dc03e01800bc0540268003f41e80f106e02f015a07c8003f41e80dc06682f015a07c8003f41e80f106e033417807cb002000c205e02c01400417004001c40d806802800c2d007003481980c80480145d027807c03c01d80c805e02000f80580170007e83c41dc0cf06682c00e1fc08003f81e80dc05e02080f807803801800828812408a0430213841820be05e02e0160040e106f03701b00d0060fe03c01d40e405e02c015a0aa05201b2fc0fe04001fc0ec071030813c07dc50268127f41ea0d5fd07a8397f41f20f5f3059fd83cfac1960abfb07582afec1d60cb,0x144d13cf1393132212cb128f125311d6119a113610ed1096104010040fc80f640f000e9c0e530dd50db20d690d200cd60c8d0c290be00b890b330acf0a6b0a1409bd0967090408a0083c07e5079c074506ef0698063405d0056c051504be046703dd037902e202a602500207018a011900f600d400b20090007b0066004400220000) else (if page < 21 then (0x47013805c01e00ec04001f00e8053cc190048b604f02600bc05801f00dc04c02000f806401d0007883b01a00cf0578246000c105682a4140040f3064012008203b00ffe03c010007d03a01c40dc06102680f00617e04001fc0fa06e02f00f8077b80c505e027413408500e4001fe0e106e033c19a0a0c505e028013a09a0428072fc08003f81f40e204f01f00ec03f7807c02000f207402f815c0710007f83cc1e20e106781fb141780b005682a810a02ca001f40e204101f00f006002901070830417c0b805682a4081dc0bb05802bc14c08ee606b032018e086f106782f815e0aa048c6013005802080e003a0190047802b00e206e036014009203c01680a805200c8003841bc0db06c034013b700b005482981480888003f01c20de06d03601a80d00665d01e809e03e01d80dc03e01d00cc001f20f60728314171fe0f2077839019e0a2f907903841b40d90497e83c81c20dd06b024bc010007d03881b80d006102f014009a0208003f41f40f906e02effc1fa0ee06f030417c0bb03f4001840bc05802800f804001f00d003bfc1e40df06a027c125fe0f206f835019e092e283c81cc0cd05782ac1440920437603301780b0056829013809004200b36018209d04c82200313a03d00f807803b015006af007d03c81d00c204901c00a7fc1fa0f107703401600ad03877033c17c0af0548298123f80ed07383301597e07f02000fe07d03c81c80dc06603201780a803e011004ac00e004001840bc04f0248080033dc0be05802bc14c08e96013407603001780b405201d9e04e0260126041010c001f20f407383841920b8fd07082f013a093048e0026008203e01c00c004001d00c80580110007f83d81ce0e106782fa000f807083781b80d0064024e000f107703a01a00c005702a01200700186e02f014009d049f141ca0cde28394193b80bc056024c09a011006fe03e01e00930408107a815c0ac055824ff01f00e0049820408380090028010407c03c01c00c00400110060022a0126028,0x16df166e164c15b5155e151414cb144113dd1387133012da1269120511ae115810e710911048100c0fc30f5f0ec80e710e280db70d470cfd0cb40c6b0c220b980b4e0aeb0a6e0a2509dc096b08ee08a5084e07ea0787073106f5063605c5057c051804cf0478042f03a5034e02ea025f0223020001dd0187013e010200b900220000) else (0xba05a7051008b821b641c00da030016b811bb41c0060db86b106b03500ac054db86b306b015b6c1b0c1ac056b5057f04e0072d415fc130018e5c70307303900cc064e0a0e607201980c9cb8e0a0e603372e38283900c9cb0e060e403271637683900c9c10db60da02d70236c83680b5b70d660d402a6da35883500a9b60d5e0d402a6c234c83500a9ac0d0e0cc0266ae3428330099600aaa0920480048021d58e820f003875639683a80d5d00e2e0ea03572f07501aabf022810c08400500180095501140840050013441974190048d0c65b0640123b51d041e4072eae0f203971419c040e28338181c502701038a0c0027710175c401d71016dc401b756397f2c382f0436eeda359eb2345eb0344eae343e8a330e8832fe8632ee8432de6031ce5e31be5c31ae5a319e342fce322fbdfa2e9df82e8df62e7da82c0da62bfd54043021000c004,0xa340a0209b609840938090608d408a20870082407e507b30781074f071d06eb06b906870655062305f105bf058d0541050f04dd04ab0486042d03ee03bc038a03580333031002ed02ca02a70291027b0265024f0237021f020701ef01d701bf01a7018f0177015f0147012f011700ff00e700cf00b7009f0087006f0057003f0000))) else (if page < 24 then (if page < 23 then (0x12805401a00600290130023c81e20ef072033c145f20f107703b01a00b0b805802a414808f043f883b01ce0d006782c0153dc0be05782a815208e0174f02000e4071034015009e04901d80c005e022010007c03401200700133c144092048823c109b00b804f82741320968e02700b80410100074034019dc06682f013a09a042e002b00d804101d80e005e02d0120083cc18a0ac05402963c04f02080dc04001f00d0066f00f804001f40f207102c012407128054012407003001480980496007002000fe06102c013c092020e2830017603bea06d033019608ada05d027813608ae406a033019004401200500180097703901a80cc0640115a40e406a0330190045c80b405602a008802400a0030012ee0b203900e806c033011004b02022009002800c004bb808802400a00300122e022009002800c004be83a80f406e03601ac09402a9d83a80f406e03601ac09402a9783a80f406e03601ac09402a9683a80f406e03601ac09402ab083a80f406e03601ac09402ab883a80f406e03601ac09402abf83a80f406e03601ac09402aa083a80f406e03601ac09402abc83980ec06e034019c08c026a783980ec06e034019c08c026b883980ec06e034019c08c026bf83980ec06e034019c08c026a783680f405e02e016c09401a9783680f405e02e016c09401ab083680f405e02e016c09401abf83680f405e02e016c09401a8f83680f405e02e016c09401abf83580ec05e02c015c08c016a7822809402a00d003801800bb8822809402a00d003801800b8f822809402a00d003801800b8f821808c02600b0038010007c705f905b02b806c02ec705fb05b00db1b17e416c036c685f705b00db1a17dc15c02ebf45d105600b2fc173c15802cbf45d105400a2fc173c150028cbc63306002e808003acbc63506001032e18cc180040cc063705d00eae916a4144022,0x154914f214a91460141713c1136b1286123d11f41190114710ca108e102a0fb90f550ee40eb40e780e3c0dcd0d830d390cca0c660c1c0bd20b880b240ac00a5c09f80994093008cc0868080407a0073c06d80674061005ac054804e40480041c03b8035402f002a402720240020e01dc01aa01780146011400c80096006400320000) else (0x7b03b81d00e7067832416e0a903375638183f41e40bc05802b41480a203200ec05e02c015f5638281a80cdd58e06071037819005f5c08003881b80d805001f00c005e0260074b00d803c01800b405400c8e027009a03c0100074034014d806483041700a904e82678019806a03301900c004ceac70303501980c9d58e06071037819009fc408f017808201f00d0067901c00a804901a80cc06403000a2f808003e81e80e206501e5f810007f03e81b80bc03b00ffa03600f807603001680a804801aeac70307201fc0e206f0327603341820ad05482740595c08003f81c40ce05e02800f806002f0076082741340990466682f014009d049f5638183900f207103501a7fc1f20f207703901a80cf06082f814409203f7903901c00ac03501980c80600165701b807c03c01d80c005e02d0120038019f80f2072030017c0b40590270064025c80e004c01a80cc0640300063ab1c0c2e00e404001c40dc05002480c005bbb0d5f55010804f017803c009d58e060e403f81bc0c804f9e04c01780b003e010007c03201600700239c1700b00548290110028e8210107903040fc0720384001fc0e206e03581780a003e01800afab1c0c1c806a0330192f00f804001e40ec06802c74038b81bc09e02fff07c83c81dc0e406f03501820be05102480fd7803e81e40e204900cff03c81c80e206e03401900bc05402800f8076030011004af808003e81d00e206b01e00ee000fa07a03a01c40dc06c03400f006130058022009004001a00a0030012b815006801f00ec07003001780b40520260077102000c105f02e01220408003f81e80ec06e01f00f007602a00d44012004f02480c0052020008803ab80f403e01e00ec06002f015009803400e9702b80e206b01f00ec06002f0076782e815c09e04e01c80e2060027813008a03b01800bc05a02000f80740280128003f41f40f906682ec0f93b05600f006002d015008003a01a0064001fe0fd07a03341780bbf2076839819a0ad05147c15809c01e00c005a02a010007403400c8f02780fe04f01f00bc04001f00d7903bc1ce0e405c02c01560a9052028b9c18e0b805802a41499a0ad051024811a086e086af07003500c005f02a013c03fd58e5a0cd05e02b414808c01d80bc057d58e060e4037819009e02faa8084027807c01e004,0x1a4719d7192318f118a5181b17c41760170a16b41675162915d21562150b14a7143813df138912ff12c31287122e11971127109d10210fbe0f310f190ecd0e740dea0d940d3b0cbe0c720c1b0bdc0b450afb0a3e09da095d08ee085708000783071206880617051804c1044303ec03a3031802a7022a01e10198012500a5004c0000)) else (if page < 25 then (0x4a015006801c00dc05e02d014f1018a04501ddce051008ae8028813c02200f70435883500c205f02a013fe01980c005d02b815809e0360130082024010007b8a0e006603201800600207883b41d40bf05b82a414409101b7983141780b80548216000fe07d03b01b00b804f01f00f0077c009c04c024c04201fee074039c1ae0cf05b829b8a0cc0640300146040e2830016e0379602b00d803c01800b4047dc0be05802bc15408eee05f02bc1540a604766027012008d0450213e01e60bd040810405b000708378192099048fe83cc1c00cf062830017e0ba04e02040fc079027811408203c016d54005001800918030812407001900a00478419a0bc04e826411801cf306002f016e0a40200070031e60bc05b829013a099d620f3dc05e028013a09a04644012007103080c003e0110070033c015808003881b80d805001e00c005a0240067141e60c004281023809c02d813404001d00d00500232e05701b808203e01780a802200eaa8085005001bf81b408003f81d80bc05c02d813c09a03e01d806a780bc05802780f803e01900b00440110007083781a00c906082640c1920c506082e013a09904b0062aa021009e01100780127009e04d02080f006e02000f8074034019bc05802b41540a40465702b009a04501f00f006002f01680a804c0240074b015804d02280f006002d01500923809c02e00f003e01d00c8033e01e60e906402a2820a804c01a00b003801800a40400190046803141600a00488217e010007903401840bc05802800e00400190046c03141700a004c82140310007883b819a0ad04881c38a0c105d80ee5c0ae02780f806002f015009bb5840418207c03c4a415806b01f00f006002f01680a804c024b802000e206e027813406002d8003f41e60ec05e7101820bfae03701b007c03c01b80c005e02d01500a6f808003e81e40d806b01e00ee500a80340194070030014809bc81be0dd06a025c125bb0d320da06b0353f41aa0bc04e826812201cbe02000fa06c02d813407803b,0x170716a31673164e160f15b6151214bb144b14021385133c12e6129c126c121511cc1183113a10f110a70fcf0f9d0f460ef00e8d0e440e2c0de30d720cdb0c9e0c2d0bbc0b8a0ae60a690a0509a2095608cc088307df076e070a06ce064305fa0563050d04b60486042203e3035802f402b70294020a01a6014200f900ba00640000) else (0x7141fe0e506783201260810380182000ff07883b01d00e106781c3f818009304081e7f41c20cc0560274127c5060024c0ca040fd07883901a00cf058024c103c50728300126040e2024c10380090028010407c03c01c00c005202000c80440190007883b81d00d006002b815a0a80185601e807c03b01800b405402000f8074023f00f607203801800be05d824c103f00f607883901c00be05d824c10207e020fe83841980bc05602741270007883b81d80d0054fc03c01c00c00498204083fa0e105e027412608ce2819409bc08d5e0da06b0352bf02400240109d02e807c03b01c80a8035c08d63cb8e0a0660324bc1fa0f406e02f00e206e03601ac0a004a01800ab901980c80628257821acc0abe40e406f034019e0ca06302bc1440920424f01840b805802780f804001f00d0047fc1ec0ee07383781b40be05d4b015806c01800b405400ce283001300850200063c41c80d4068833c18a0849701b807c03701800bc054029,0xb3f0ace0a6a0a2e09e509a80945090808e5084107c3073906c9063f05e9059f0549050004dd049e046c041503fd03cb032602ea02c5023b01be015b010400ba00640000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1633 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<6778 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank) i else 0x200000000000000000000000000000000000000000000000008000002000008100000000000008000200010001000000000000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6779 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6779 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6779 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6779 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6779 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6779 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6779 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6779 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6779 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6779 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6779 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6779 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6779 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6779 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6779 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6779 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6779 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6779 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<6779 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<6779 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<6779 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<6779 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<6779 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<6779 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<6779 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 33, refAt (1600+i.val)<6779 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1633) : refAt i<6779 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_13 : i<832
  · by_cases he0_6 : i<384
    · by_cases he0_3 : i<192
      · by_cases he0_1 : i<64
        · have h := seedPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · by_cases he1_2 : i<128
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
      · by_cases he3_4 : i<256
        · have h := seedPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · by_cases he4_5 : i<320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
    · by_cases he6_9 : i<576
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
  · by_cases he13_19 : i<1216
    · by_cases he13_16 : i<1024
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
    · by_cases he19_22 : i<1408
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
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<6779, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1633) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6779, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1633
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14702f5c05240bd7014b02f5c09640bd70c6302f5c17ac0c8305e50320c2da40c8300a50320c223c0c83083b0320c20940c8300d30320c09440c8309a30320c088416a505eb8340817ae0c8605eb82f5819060042064180ce800d204130cb30104c2aec0413092d0104c020c041309d90104c229404130b5b0104c120c04130cbd0104c12f40413092f0104c22a404130a0d0104c2924041309670104c10ec0413047d0104c160c041305bf0104c32ec041305c50104c168c041305ad0104c0aec041308430104c0ae404130ab70104c1764041305d70104c1744041305470104c1524041304c50104c1324041305930104c0bdc041305b50104c1274041303590104c27f4041303d30104c166c041301230104c1a64041308770104c08240c8306410329c1a040ca706610329c1a1c0ca70653032fc19ac0cbf0853032fc2d4c0cbf013b032fc05b40cbf0221032fc02a41671064184258190602760641809e81906029606418093819060bca06418332819060bc6064180ce819061416003482f2c212c0bcb0b6902f2c02940bcb082d00894049e0cbe012783378049e0c82012782f28049e0042012780ce800d2024701270091c04840247012303344049e0cd601278093819d20d330843034cc1a64111b06810446c1984111b06430446c17ac111b08530446c0084111b019d0446c04ec111b013d001a41a661086069982e781a66125e0699849681a6612560699849381a6611520699842581a660276069980a581a6604b20699812881a6610760699844681a6610620699844a81a66157e0699808981a66103e0699863d81a660c8a0699854981a6615360699855081a66193a069985f681a66015a069980588197a0c8b0a870322c2a3c0c8b0b130322c2da4161d03ff865980ffe157603ff824180ffe097a03ff849780ffe115203ff850680ffe149203ff84ec80ffe0baa03ff82eb80ffe125a03ff845280ffe0ac603ff82ae80ffe07de03ff865b80ffe0a5e03ff84b380ffe16b603ff826780ffe087603ff828980ffe08fa03ff827a80ffe0a8e03ff865d80ffe098a03ff826480ffe0b2603ff817b80ffe065e03ff824e80d6207df05d101f7c32cc07df09d901f7c176c07df05d701f7c24bc07df092d01f7c249c07df0a4f01f7c14fc07df044701f7c25ec0a250083815d8020e05720083865e8020e0baa008382e78020e19660083855d8020e0bb6008382eb8020e125e008384968020e1136008384938020e1152008386608020e14920083848f8020e010603ef825e80fbe08fe03ef850a80fbe095a03ef823180fbe141203ef828980fbe194a03ef82e080fbe09be03ef84ad80fbe12de03ef82b180fbe0aba03ef82e880fbe07de053e8041c249c0107089b0041c32cc010705db0041c2aec01070cbd0041c0ae4010702bb0041c33040107091f0041c24bc010708a90041c2924010708430041c173c010705d90041c175c0107092d0041c24ac01070a050041c328c0107069f0041c196c010706990041c267c01070c830041c13cc010709e30041c2afc01070c7b0041c053c010705a30041c3294010705c10041c2a1c01070a010041c137c01070a8d0041c16fc0107096f0041c25cc01070a910041c2a64010707f90041c301401070afb0041c2fb401070b950041c0ffc010708eb0041c16a4010709110041c24640107091b0041c330c010706830041c199c010706450041c209c010709ff0041c208c010701150041c193c010709fd0041c19c40107008305ebc305418fd011580328045600960115809d804560296011485cac24bc172b08a905cac2924172b05d505cac175c172b05ab05cac1574172b0ca905cac12fc172b068305cac04940c9d03ff849380ffe113603ff865980ffe0bb603ff855d80ffe197a03ff815c80ffe057603ff866080ffe123e03ff849780ffe115203ff852480ffe0bae03ff82e780ffe140a03ff865180ffe13c603ff827980ffe190603ff865280ffe0b8203ff826f80ffe0b7e03ff82ec80ffe0d3203ff80a780ffe0d3e03ff855f80ffe125a03ff849580ffe0cb603ff863d80ffe150e03ff854680ffe152203ff854c80ffe0ff203ff860280ffe15f603ff85f680ffe12de03ff850080ffe133e03ff82d180ffe0baa03ff855b80ffe07fe0b95832782e56097e0b9584fe82e560ac60b9582ae82e560ce20b9582e882e560a660b95820282e5617060b95834182e560cf20b95842582e5613fe0b95841382e5619020b95808f8044a07ff092701ffc226c07ff0cb301ffc176c07ff0abb01ffc32f407ff02b901ffc0aec07ff0cc101ffc247c07ff03ff05cac164c172b006505cac2f5c0c8903ff849380ffe113603ff865980ffe0bb603ff855d80ffe197a03ff815c80ffe057603ff866080ffe123e03ff849780ffe115203ff852480ffe0bae03ff82e780ffe140a03ff865180ffe13c603ff827980ffe190603ff865280ffe0b8203ff826f80ffe0b7e03ff82ec80ffe0d3203ff80a780ffe0d3e03ff855f80ffe125a03ff849580ffe0cb603ff863d80ffe150e03ff854680ffe152203ff854c80ffe0ff203ff860280ffe15f603ff85f680ffe12e603ff84b780ffe12b603ff850080ffe133e03ff82d180ffe056203ff842180ffe156e03ff846780ffe119a03ff85ca80ffe11e203ff866180ffe198a03ff85ae80ffe0a6603ff865580ffe07ca03ff81ff830760b3a0c1d8503830760ce20c1d860e8331e17060cc780168331e0bda0cc786408331e01b20ba08662c13cc198b0cb30662c2aec198b05d70662c1a0c198b084b0662c04ec198b014b0662c209c198b09ff0662c0454198b01130662c012c198b05d10662c1914198b04b102a7427fe196609ff82ed827fe0bae09ff8056827fe016209ff8333827fe13fe06708661c233c198708cb0661c0f740cf10b95827982e5613520b9585ca8330e0aa60cc382dc8330e09620cc383418330e0ba20cc383228330e10960cc380258330e02760cc380a08330e02960cc3853f8330e105e01108660c33041965) (ReplayFast.packedGroup 3 0x12782d68049e1086012782ea8049e156e012782ed8049e0bae012784968049e114a012782898049e0b8a0127827a8049e09ce0127865d8049e12ce012785ad8049e0b7e0127821d8049e0a3a0127823e8049e0b06012781048049e0abe012782d58049e074a012782048049e13e2012781978049e13e6012781e98049e0986012782cd8049e0b6a012782ef8049e0bc6012783358049e024e05e1842581786027a013a82efc01e40bbf063702efc01f40bc10079803a801e600f205de82f5c18fc0bd70075031c4178e108605e382f58178e0cc205e3831f8178e0cca05e382f1819061096064180ce81906003a0641809d81906027a003482f5c210c0bd705cf02f5c214c0bd7013b02f5c04f40bd7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4bd0093c24bc024f08a90093c2834024f0a490093c1754024f05cf0093c175c024f092b0093c049c041304cf0104c259c041305210104c14bc041303e302af4049e19660127855d8049e0106012782418049e141a0127865b8049e0b460127865e8049e05720127815d8049e07fe012782e68049e097a012784978049e1152012785248049e13b2) (ReplayFast.packedGroup 1 0x24f0cbd0093c0ae4024f02bb0093c020c024f03ff0093c1734024f0cb30093c2aec024f))))
def a0 : List (Nat × Nat) := [(60,0x130093048010404201d), (65,0x1900c004982040f2041), (138,0x6002e808203e01e00ec07003201800a803e01d), (145,0x1740b6057024c08203f), (147,0xfd07883841800ba04982040f2041), (503,0x7e03ec1e20ee07083781a00c905d024c102070), (511,0x3fc1ec0f107083241800ba04982040e0060), (751,0x1380980498240082021), (754,0x13a06002e815807a036010407c03b01c00bc05a020), (757,0x2b01380980498104058021), (802,0x18d0b9e0c005702b00d804101d80e0048020), (1279,0x7e83c41c80e0067824c102070035818007602b), (1482,0x7f83e01ec0f1072038019e093040818008203f), (1633,0x3d81c00b8053024c0c0036)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d8297802360b56008d84b38023616b6008d8566802360b7e008d821d8023608fa008d82c1802360412008d833d80236011a02eb841380bae05d6032d84fe80cb60752032d82f780cb60ca2032d826580cb600da032d822380cb609ae032d826180cb60992032d850080cb6065a032f807d80cbe0c8e032f809d80cbe0096032f80a580442041305830104c12f4041305d50104c1574041305ab0104c212c0413092f0104c1a8404130abf0104c2b44041308a50104c2284041304050104c100c041306510104c19cc041302f30104c2ed4041300b10104c31640413063d0104c01a4041302090197c135c065f0a010197c03b4065f013b0197c052401a50209821d808260b7e020982658082617fe020982cc808261402020980678082601da020980a4804ea003b004d000ec173c003b0127000ec2824003b0cb3000ec2aec003b0cbd000ec12f4003b092f000ec22a4003b0083000ec2834003b0a49000ec0ac4003b02bb000ec210c003b02b9000ec1754003b05d7000ec24ac003b001d0104c259c041305210104c14bc041303e302af400760d0a001d865980076141a001d84ec800760d3a001d864f80076124e001d8496800761256001d8454800760cba001d863d80076150e001d8546800761522001d854c800760ff2001d86028007615ca001d8497800760d42001d855f8007615a2001d855d800760906001d825e800761492001d82ea80076156e001d82eb80076114a001d84ad8007612de001d821d800760a3a001d84bb8007616b6001d8566800760cf6001d823e800760242001d8413800760b06001d8104800760abe001d82e88007605d6001d82f780076003a032f819780d2e00da034b84fe8194205d706850175c27c405d70c590175c194405d7063d0175c293405d706470175c246c05d704af04fb400760d0a001d8413800760242001d8425800761966001d85068007613b2001d834e80076193e001d849380076125a001d8495800761152001d832e8007618f6001d854380076151a001d8548800761532001d83fc80076180a001d8572800761576001d824180076156e001d82f780076033a001d81978007613fa001d8175800760ca2001d807d80076003a034b809d80d2e1236034b865080d2e027a034b82c0800d2065f06850197c212c065f092f0197c1a84065f0abf0197c2b44065f06730197c2ed4065f00b10197c30fc065f011f008940bae140202eb865980bae13b202eb834e80bae157602eb824180bae097a02eb855b80bae0bb602eb82eb80bae13fa02eb832880bae003a02eb848d80bae095e02eb865380bae099202eb81da80bae11ba02eb822480dea04130cb30104c2aec0413043b0104c120c041304bd0104c24bc041308a90104c283404130a490104c24b4041309d90104c22940413095b0104c2d6c0413047d0104c160c041306850104c14740413067b0104c04840413069d0104c327c041309270104c24ac0413065d0104c31ec04130a870104c2a3404130a910104c2a64041307f90104c301404130ae50104c1a8404130abf0104c2b4404130acd0104c25dc0413096f0104c212c04130ab70104c176c041305d70104c155c0413008d0104c0bac041309fd0104c0e94041305ef0104c19440413019d0104c01b40413001d0104c246c041304af0104c328404130a110104c1544041305810104c0d2c041309e50104c18f404130a0100d8c03ec1961001d82f78007600da001d80ce800760242001d8425800760b5a001d8323800760096001d800e806c6186201b1831e806c6093a01b18226806c60afa01b18166806c6140601b1807d82802011b06850046c19ec011b01210046c24bc011b06a10046c2afc011b0ad10046c19cc011b04090046c2ed4011b00b10046c27d4011b09f10046c27cc011b06470046c17bc011b05df0046c03cc011b019d0046c0074011b0c3f0046c03640069004d8454801360572004d8093801360cba004d8493801361256004d8496801361966004d804180136141a004d84ec801360d3a004d864f80136125e004d835080136157e004d8568801360ff6004d857380136193a004d8550801361536004d854980136151e004d85448013615fe004d8541801360bb2004d82ed8013602a6004d863d80136150e004d8546801361522004d854c801360ff2004d856c8013602ae004d82e7801361412004d855d801360906004d865e80136097a004d8524801360baa004d855b801360bae004d846780136114a004d8450801361136004d84668013616ba004d8488801360a66004d81f2801360ac6004d82af801360722004d82e6801360b56004d81f1801360802004d8339801360cf6004d8290801360ca2004d80168013612b6004d821d8013616b6004d823e8013605e6004d850d8013618b2004d8323801360c7a004d850f8013610aa004d861880136009a008d80248023615c2008d85648023615ea008d8046806c603b601b180d8829ea024f0cb30093c2aec024f00830093c120c024f0cbd0093c12f4024f092f0093c22a4024f0a0d0093c2924024f02b90093c1754024f05cf0093c175c024f092b0093c233c024f08cd0093c049c04130b5d0104c0824065f0cb70197c2444065f05330197c0f94065f05630197c157c065f03a10197c1734065f03e30197c1484065f095b0197c133c065f0a070197c13d40a250209865980826141a020984ec808260baa020982ed808260bae0209849780826125a0209849580826124e0209852780826088e02098289808260a16020982e280826073a020985148082609f60209829d808260ac6020982af808260b9a020981f181482024f0cb30093c2aec024f00830093c120c024f0cbd0093c12f4024f092f0093c22a4024f0a0d0093c2924024f09d90093c0aec024f02b90093c1754024f05cf0093c176c024f05d70093c24b4024f092b0093c249c024f03ff0093c1734024f01270104c293c041303ef0104c111c0413055f0104c144c0413050b0104c0f8c0413039d0104c28a40a41) (ReplayFast.packedGroup 4 0xc050026c2bec009b0ae70026c2aec009b05cf0026c328c009b0a050026c176c009b089b0026c320c009b0cb70026c24bc009b069f0026c2afc009b0cbd0026c2924009b02b90026c2adc009b05d70026c2294009b06790026c1484009b01210026c256c009b04cf0026c10ec009b09770026c2d6c009b0acf0026c144c009b09ff0026c1714009b04f50026c2744009b004d0104c049c041305830104c11f404130c5f0104c12fc041306710104c00b40c9d012783338049e0b46012780468049e14b2012784fe8049e0bda012783278049e033a0127800f8049e00da0127801a8049e018a00bc8046c199c011b05a30046c19c4011b02210046c3034011b00d30046c2804011b00e30046c0f34011b00bd0046c007c0bd9004d8333801360b46004d82ac8013608fa004d82c180136074a004d8338801360812004d81108013605d2004d8069801360bda004d807180136003e00bc800ec020c003b02bb000ec210c003b02b9000ec32f4003b05cf000ec049c003b0a09000ec0134003b008d000ec17340039008d8342802361096008d865980236141a008d84ec802360d3a008d864f80236124e008d8496802361256008d8454802360cba008d863d80236150e008d8546802361522008d854c802360ff2008d86028023615ca008d8497802360d42008d855f8023615a2008d855d802360906008d825e802361492008d82ea80236156e008d82ed802360bae008d8452802360ac6008d82ae802360ba2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x830026c2834009b09d90026c1a6c009b0c9f0026c249c009b092d0026c24ac009b08a90026c196c009b0c7b0026c2a1c009b0a8d0026c2a44009b0a990026c1fe4009b) (ReplayFast.packedGroup 0 0x9b02bb0026c0074009b06830026c212c009b05cd0026c32cc009b))))
def a1 : List (Nat × Nat) := [(14,0x1c20c004982040f2041), (38,0x7b83001740b604982040f2041), (70,0x7883801620ae056024c0d806b030013c09a03e01e00dc05400e), (147,0x7f83c41c00cf05f02c41580aa04981b00d6060027813408203e01e00dc05400e), (216,0x6002400a004101f00f0070029010006402200c)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8384658020e18ca0083828e8020e0106008982018022606d203da8041c32f40107092f0041c22a401070cb30041c007401070cb50041c0134010709670041c1474010705bf0041c32e4010709270041c24ac0107092d0041c195c01070c7b0041c2a1c01070a8d0041c2c1401070a9b0041c2a8401070c9d0041c2b9c010706950041c2afc01070acf0041c2aec010705db0041c226c01070c830041c32dc010705a30041c171c01070a490041c1754010705cf0041c2adc010705d90041c175c0107066d0041c0884010700830044c278c011305130044c1a3c0113091f0044c1714011304f50044c05b40113043b0044c2ffc011306630044c132c01130a010044c208c011300a90044c1664011300890046c285c011b05610046c32ac011b05d10046c19f4011b0b410046c2134185500898331802260cda008982d58022607fa0089860c802260cfa0089807180226109a0c2a8041c32cc0107001d0041c32d401070cb90041c249c0107092b0041c24b4010708a90041c195c01070c7b0041c2a1c01070a8d0041c2c1401070a9b0041c2a8401070c9d0041c2b9c0107092f0041c1a5401070abf0041c013401070acf0041c2adc0107066d0041c088401070cbd0041c259c0107051d0041c319401070abb0041c176c0107089b0041c320c01070cb70041c168c010705d30041c175c010708cf0041c232c010704cf0041c25cc0107068b0041c247c010703dd0041c0f6c010708eb0041c23c4010709030041c16ac010704050041c0ff4010709a90041c18ec0107064d0041c19f4010705b90041c12b4010704b10041c06e40107002d0041c31ac010700b10041c1a44010700d30041c074c0107019f0041c07c403cd004d8659801361576004d82ed801361136004d800e80136196a004d8493801361906004d865b801360ba6004d82e3801361256004d8496801361152004d832b8013618f6004d854380136151a004d8582801361536004d855080136193a004d8497801360d2a004d855f80136155a004d865e801361492004d865c80136156e004d82eb80136119e004d84658013612b6004d82978013609ce004d8577801360a26004d8652801360412004d82e080136009a008386328020e05d2008381ef8020e07ba008382018279a009b0a010026c211c009b05c30026c256c009b05a30026c1754009b05cf0026c24bc009b092b0026c19dc009b02490026c0224009b05210026c158c009b05610026c12fc009b04750026c16ac009b04e50026c1674009b03a10026c19b4009b04090026c3064009b03830026c0384009b0c7f033140076197a001d82ea800760b9e001d865980076156e001d855d800760bb6001d82eb80076125e001d8496800761256001d844d80076124e001d8454800760572001d8421800760576001d8158800760106001d84ec80076141a001d852480076003a004d8502801361946004d834f801360cb6004d834d801361906004d855f8013618f6004d864f80136196e004d855680136150e004d82d180136151a004d8548801361532004d83fc80136180a004d857d80136009a008d85ca80236011a010584ad804160b86010582978041609ce01058577804160ac6010582b0804160a26010586528041604120105825f8041608ea010582e0804161402010583278041609ca01058090804160b3a010581d0804160ce2010584f380416010e010581118041601aa010586618041601c2010580838041618ca0105812480416012e0105841680412011b0cb30046c2aec011b05cf0046c32f4011b02bb0046c020c011b0a0d0046c0074011b0ca30046c0134011b0b950046c2764011b069b0046c327c011b09270046c24b4011b092b0046c22a4011b065b0046c31ec011b0a870046c2a34011b0a910046c2a64011b07f90046c3014011b0afb0046c2b9c011b0a050046c176c011b089b0046c320c011b0cb70046c168c011b092f0046c1a7c011b0abf0046c2924011b02b90046c2adc011b05d70046c259c011b0acf0046c16fc011b04cf0046c10ec011b05130046c132c011b05c50046c13d4011b05990046c199c011b08530046c0234024f0bff0093c0da4024f0a010093c19c4024f08230093c0884024f00a90093c02fc024f00e304d7402360576008d800e802360b9e008d8502802361946008d82eb802360572008d8497802361152008d865e802361966008d855d802360106008d8506802361492008d82ed802361136008d8493802361906008d84b380236099e008d82898023609ea008d83338023610a6008d82e2802360876008d8026802360b7e008d82658023613b2008d834d80236193e008d8496802361256008d832d8023618f6008d854380236151a008d8548802361532008d83fc80236180a008d857d8023615ce008d834f80236157e008d856780236172a008d865b802360baa008d855b802360cf2008d80468049e13fa012781d18049e073e012781df8049e0c9e012786548049e0bda012783418049e004e012784ff8049a011b06790046c199c011b05990046c2284011b08a90046c19c4011b03730046c02a4011b03cd0046c023405d7002902f6401361966004d82ed801361136004d804180136141a004d8493801361576004d82e780136003a004d8651801361906004d850280136125e004d845480136197a004d8524801360562004d815c801360bae004d849580136119e004d8466801360b9a004d8174801360a42004d802680bae12b602eb826780bae16ba02eb848880bae0a6602eb828980bae07ca02eb81f480bae09ea02eb81c88281a05d30cb30174c2aec05d305db0174c226c05d309270174c320c05d30cb70174c24bc05d308a90174c292405d305d50174c2adc05d305d70174c233c05d308cb0174c319405d3051d0174c0f8c05d309670174c170c05d3052f0174c139c05d3055f0174c329405d304750174c139405d302090174c0f8405d3039f04f44082611d6020984788154a0243002d0090c009c024306710090c29e40bd9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x105855f804160e4e010583eb804160f62010583c980416005a0105842680416104601058072830b2011b0ab50046c2adc011b05d90046c206c011b07430046c1ce4011b07010046c1d64011b00e50046c00b4011b084d061640226160e00898547802261512008982cc8022611ae0089855a80226156e008982ec8022618f60089863c80226150e0089858580226161e0089801680226151a008980728022610460089861680226109a0b088041c176c010705d90041c1f1c0107074d0041c1f1401070abf0041c31ec010701550041c2ee401070a870041c325c01070b130041c2a8c01070a9d058340136125e004d8454801361966004d800e80136196a004d80268020e12ce0083865e8020e119e) (ReplayFast.packedGroup 2 0x11b0ab50046c235c011b00830046c1664011b0ab70046c0234020b078f0082c1f54020b07af0082c0394020b084d0082c208c020b00bf0082c038c1831008d82cc80236156a008d855b802360bb6008d82ec8023602aa008d80468041601120105854e8041615460105864b804161772))))
def a2 : List (Nat × Nat) := [(14,0xc004982040f2041), (38,0x3f41e20c005b824c102079), (65,0x7141e40e4066030015c0a2035019808002e), (68,0xcbc0c005d02b81580a8053827809a04001f00bc054022), (70,0x7903901980c005d02b81580a805382780d806a033010007c02a), (260,0x2000fd07d03b017207c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1218093804860242013f83bf804fe0f82013f83e7804fe0f9a013f838c804fe0eaa013f855f804fe1322013f80aa804fe02a6013f863d804fe155a013f83e5804fe15d2013f8543804fe084e013f8242804fe1626013f851c804fe0a26013f8657804fe1526013f82b1804fe0b8a013f83d1804fe1536013f82e8804fe0a62013f8411804fe1542013f85e3804fe15b6013f857d804fe15fa013f85dc804fe00a6013f805682f82024f05c70093c168c024f050b0093c121c024f048b0093c1dfc024f00fb0309403a6108600e9855a803a6157600e98281803a60b8e00e984f1803a601d201278093804fe0b46013f8076804fe0a16013f824381e62024f08430093c2ad4024f0abb0093c140c024f05c70093c278c024f0ab70093c176c024f01210093c1cbc024f07df0093c00b4024f084b0093c049c027f013b009fc164c027f0065009fc01a4027f006d009fc1bfc027f06d7009fc18cc027f08d1009fc26c4027f030d009fc22ac027f02cb009fc24d4123d012783cc8049e02920127806b8049e028a012780838049e03fe0c088090c140c024305c70090c278c024305d50090c121c024304bd0090c32fc0243050b0090c284c024305630090c14c4024305470090c1324024304c50090c24d4024302f70090c24c40243047d0090c124c02430b5b0090c2264123d010785f78041e016207de8074c2ad401d30abb0074c140c01d30ab70074c176c01d305d90074c175401d305c70074c055c01d301550074c03a4020f04270083c10ac020f04850083c28e4020f099b0083c142c020f05130083c158c020f057f0083c168c020f039d0083c14c4020f05470083c1524020f0a130083c24c4020f05850083c2dc4020f05b30083c1244020f04930083c11f4020f05b50083c1124020f04990083c2304020f08c90083c0bec020f05930083c0d5c020f058f0083c0c9c020f05870083c0414020f013b0083c04fc020f01430083c0524020f01070090c3064024307110090c02940e3d010780168041e01ae010780688041e103e010784448041e031a010785e88041e17960107802f8041e17ce010780528041e007e010780028041e102a010783f082d5a020b084b0082c214c0f5500e9855a803a6157600e98281803a60b8e00e984f1803a6156e00e982ed803a60baa00e98648803a6010600e98285803a60a2600e982d1803a6073a00e9807480416097a010582b1804160a92010582a28041611fe010582cb80416115a035a8074c2ad401d309910074c176401d307970074c1cb401d307dd0074c1edc01d3002d0074c212c01d308230074c029418590083855a8020e0bb2008382ed8020e02aa008380ab8020e13220083855d8020e156e008382d88020e090e008382458020e0fe6008383b58020e0f2e008383968020e0fba0083834b8020e0c62008380768020e005a008384258020e00da0083809d8020e027a008380a48020e006a008380198020e01ae008384058020e00060083805882d5a001f0ab50007c2aec001f05030007c171c001f09730007c278c001f05bf0007c2574001f095b0007c254c001f05990007c235c001f0ab70007c176c001f05d90007c1754001f00830007c144c001f05110007c32fc001f05b10007c11bc001f048b0007c1214001f05a30007c158c001f0c730007c1744001f008d0007c03a4001f000f0082c2644020b01550082c1fa4020b075f0082c2afc020b0c7b0082c2ee4020b0a870082c325c020b0a8d0082c2a8c020b0ac505824003e0f1e000f83918003e0c5e000f83f28003e005a000f80378003e1742000f81038003e001e0105804e82dfa01d30ab50074c023401d30ab70074c088401d300e90082c1e3c020b07230082c1f54020b062f0082c1f94020b002d0082c02c4020b006f0082c2e84020b00d90067403a6156a00e9855b803a6044200e982ec803a6132200e980b6803a60c5a00e98390803a60fa600e98014803a600de00e98058803a6019e00e9806c803a6168600e980c2800d2011b07c50046c26440f850083855a8020e1576008382818020e0b8e008384b98020e13c6008384ae8020e12b6008384a98020e0b320083846b8020e0bb6008382ec8020e0baa008382e28020e09ea008380418023610d2008d84398023610e2008d863d80236157e008d854380236155a008d857480236011a00e983bc803a60f3a00e9838a803a60f8a00e983df803a6162600e98411803a6132200e980a9803a6015a00e98583803a60f8600e9854e803a6084e00e98242803a6154600e9851c803a615ba00e98285803a60ac600e982d1803a60ba200e98298803a617c200e9802982b8a011b0ab50046c2adc011b008d0074c03a4020b078f0082c1f54020b07af0082c0394020b08230082c2134020b0c190082c038c017d00e98046803a6156a00e9855b803a6044200e9855d803a60a0600e982ed803a60bb200e982ea803a6132200e980b6803a6020a00e980748041e0e1e010783d68041e005a010782138041e019e0107851c8041e1686010782e88158a01d305030074c171c01d3084d0074c041c01d305a30074c03a4024300e50090c142c0243048b03054041e0442010782ea8041e1832010780718041e16860107805f8041e0ba2010784118041e0ac6010783c68041e084e0a388082c2ad4020b0ab70082c05b4020b09910082c0234020b02210082c2aec020b05db0082c1764020b05d50082c1f4c020b071b0082c1e14020b07a50082c109c020b002d0082c0394020b0a390082c034c020b05630082c17441685008d805480236016207a48041c16fc0107095d0041c254c010708d70041c2ad4010705db0041c1764010700830046c0234020b081f0082c31ec020b0a870082c2a34020b01050083c0554020f01070090c0294024307d70090c2c2402430abf0090c2a7402430bb90090c325c1545010782df8041e12ba010784a98041e0f62010785878041e157e010785478041e1772010785838041e192e0107855182a72020b07d50082c02940f5d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4de8090c2aec024305030090c2adc024305db0090c1764024305d50090c171c024307c90090c0484024f09670093c139c024f052f0093c158c024f046f0093c28e4024f0ca50093c144c024f04270093c170409bd012182ed804860bb201218217804860852008c8074c140c01d305d50074c171c01d304bd0074c299401d305630074c14bc01d309670074c25ac01d30969065f4003e07ae000f81ec8003e07aa000f82cc8003e11ae000f81fe8003e156a000f855d8003e0a06000f82ed8003e0bb2000f82028003e07c6000f82d58003e0baa000f82e38003e0bae000f84a98003e12b6000f84ae8003e0b7e000f81b68003e12e6000f84bc8003e06ca000f84f18003e001e00e9815d803a601d2) (ReplayFast.packedGroup 2 0x24305d70090c176c02430abb0090c03a402430ab70090c1764024305cf0090c0484027f02bb009fc1f44027f0127009fc10bc027f0429009fc1f34027f099103e54049e0a06012782ea8049e0b8e012784b38049e09ce012782978049e0ac6012782378049e1472012786528049e0a26012782138049e0b82))))
def a3 : List (Nat × Nat) := [(7,0x7f83f41e20e706002fc16e0ae0538248102079), (65,0x7883441900c005d02b815009e033018009a04101f00e005e026), (70,0x7141980c806002b808002e), (116,0x2000ff07e83d81e20e6070833c18a0a2), (130,0x1c00ba056018008203d), (131,0xe006602e80cc064030013005e02b), (144,0x1c507f83f41ec0f1073030015c0a204902040f202e), (147,0x4001fe0fd07c03d81e40f1073039019e0c5051024809e045)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96d0077c263401df01ff0077c0de401df03c30077c15f401df00ef007dc07c401f702b9007dc31cc01f70029007dc213401f700a5007dc06ec01f700fb008bc2644022f0721008bc18b4022f006f008bc00cc022f00c5008bc045c027f0c2b009fc20b4022500fb82e9803ee0e4600fb8317803ee03a600fb8037803ee195a00fb8019803ee0de600fb80f5803ee123600fb80f3803ee0b72054a8077c2ad401df0ab70077c0aec01df08430077c041401df00ef007dc1cbc01f70633007dc00b401f7006d007dc00cc01f7013d009d403be132200ef8396803be0f6e00ef8318803be00da00ef800f8280a01db0c670076c0aec01db07710076c26440ed9008980078022607fa0089855a8022615760089828180226156e008982ed802260bb2008981f1802260baa008982e3802260bae008982e7802260b46008984cf8022603fe00898044803b60a1600ed8243803b608de00ed8245803b6090a00ed8236803b60ac600ed8076803be130e00ef82cd803be120200ef81be803be11aa00ef8093803be0b7e04ca8044c171c01130abb0044c175c011305030044c168c0113099f0044c2adc011305db0044c1764011305cf0044c022401df059f0077c13d401df09190077c28b401df04870077c122c01df04850077c03b401df04d10077c237401df013f0077c2364073100ed807d803b601da00ef8079803be01de022383168088e1322062e8079c1e3c01e7099103c6403b6057600ed8079803b601da060c807dc023401f702cb007dc0aec01f700fb0309402260b8e0089855d802260bae00898281802260b46008984cf802260112022382678088e09a20223811180ba6011a02e9816580ba601ee02e983d080ba61322079e8165c1dec0597099103be4088e044602cb815c80b2e01ca02cb83c780b2e1322078c815cc1eb40573099103d74088e01ce022380768088e0eea022384c881dda011305c70044c2aec011305d70044c140c011305a30044c267c011302230044c176c011301ff0044c2adc011305d90044c173c0113008900934088e044602b983a980ae60e7e02b983a780ae6132202b9807b80ae60ea202b9826d81cd204470223015cc319c05730745015cc136c057300e5039d4088e01ce022380768088e0e92022383998088e13220223826d81d1a011305d70044c176c01130abb0044c140c011305a30044c07fc011305c70044c267c011305d50044c259401130a650044c0484011302230044c0aec011300e703de4003e07fa000f855a8003e1576000f82818003e156e000f82ed8003e0bb2000f81f18003e0baa000f82e38003e0bae000f82e78003e11ae000f80078022601d20089809080226011202b982d180ae6133e02b9809f80ae603fe02b9809380ae6130e02b982b180ae608de02b9828580ae6044602b9815d80ae601ce07bc8111c2494044705db0111c310c044707b30111c247c044700e50111c136c0f2901ff82e3807fe12d601ff84b481442027f0503009fc171c027f04f5009fc0614027f0511009fc25a4024d008981f18022607fa0089855a8022611ae00898007802260242008982eb802260bb60089855d8022601d2008981eb8022607b2008981ea802260a060089855b802260bb200898202802260b56008982ea802260ba6008982e3802260b9e0089809f802260576008980dd80226011201ff84aa807fe12ae01ff84b5807fe12d201ff8217807fe12da01ff84c6807fe085201ff821b807fe086601ff8289807fe0a2201ff851c807fe091601ff8238807fe08da01ff8235807fe0ac601ff82e8807fe0a6201ff8498807fe0b6601ff8248807fe094201ff8014807fe03fe0223848c8088e135a0223847f8088e0b7202238468812ca03ff01f100ffc166403ff08d700ffc2ad403ff0ab700ffc0f4c03ff036300ffc266c03ff018d00ffc1eb403ff099103d7400a6005201ff8016817fa03e30ab500f8c1f5403e3099103e9406360afe018d842680636014a018d860c80636071e018d85cf8063601c6018d808f806360b1a018d80898063605aa018d8416806360b0200c08044c1664011308d70044c0ff401130ab50044c2aec011305030044c2adc011305db0044c1764011304050044c0f8c011305ab0044c171c011305cf0044c049c011309250044c1ca4011307d90044c310c011301850044c00b401130c830044c1ecc0113008900c6c3294031b051300c6c1e54031b05c100c6c211c174d0089846b802260ece008986258022615460089854e80226160e008985478022615120089857f8022615060089855a80226156e008982d5802260b32008983ec802260f66008980528022618320089807180226109a008983498022612c200898632802260b8a0089827980226017a008983f680226003e008980448063618e20c9a809fc0f8c027f03fd009fc2ad4027f08d7009fc003c027f0121009fc175c027f05db009fc2aec027f00e9009fc1664027f0503009fc2adc027f05d9009fc1014027f05ab009fc1754027f05cf009fc020c027f0127009fc261c027f07ef009fc1cc4027f07e3009fc158c027f0843009fc00b4027f084b009fc11bc027f013f00c6c2764031b07f700c6c0614031b07bd00c6c0294031b0c5700c6c316c031b0c1900c6c30b4031b014900c6c165c031b013b00c6c3134031b0069036c4061609ea0185848c83042027f05c7009fc29d4027f0991009fc1fdc027f04f3009fc278c027f0ca5009fc170409bd0083855a8020e15760083855b8020e0bb6008382ec8020e0b8e008382de8020e12d6008384b48020e085e008382148020e0a26008382888020e18e6008382d88020e0916008384218020e027e008384c88020e0e5a008383ee8020e0c62008380168020e1096008380368020e02760083809e8020e02920083801a8020e01a20083800f8020e0446008383db8020e07860082809fc2ad4027f0ab7009fc1cbc027f07df009fc18cc027f002d009fc212c027f006d009fc04ec027f0149009fc3064027f00d1009fc088c020d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xc582d58031607c600c5820280316001e00c5804480316120200c5807780316194a00c582738031601da00c586388031609ea00c582ed8031612d600c582e280316156e00c582ec803160baa00c584ae803160b7e00c582688031618d200c582658031608ee00c5823c80316088200c58239803160ac600c582e8803160a6200c5849880316086a00c584cd80316018a00fb815d803ee108600fb8082803ee01f6011784c88045e0e5a011783ee8045e0f96011783db8045e0c62011780368045e0276011780a58179201f70105007dc1f3401f7072f007dc1f7c01f707b9007dc18cc01f7006d007dc04ec01f7014b02f240316156a00c5855b803160bb600c582ec80316011a00c580f880316057200c5863980316005200c5842680316014a00c580c680316103a00c5863d80316150e00c5854680316160a00c5854d80316018a00fb83f5803ee0fca00fb856b803ee157e00fb80a7803ee192e00fb85c1803ee01a600fb8071803ee023e00fb805f803ee105a01128062c2adc018b09910062c0664018b07210062c18b4018b006f0062c007c018b00350062c0314017900ef855a803be157600ef8281803be156e00ef8236803be01de00fb82df803ee09a204ca8077c175401df0ab50077c2aec01df05030077c175c01df0ab70077c11bc01df05630077c174401df09870077c122c01df05b10077c03b401df059b0077c176c01df05d90077c173c01df01270077c048401df096b0077c25a401df) (ReplayFast.packedGroup 0 0xc581fe80316156a00c58632803160bae00c5855d803160a06))))
def a4 : List (Nat × Nat) := [(7,0x3fc1fa0f106002fc16e0ae0538248102079), (20,0x30013c090027810005e00f), (65,0x4001e20ee07283801800ba05702780f206001f00c005e026), (68,0x3fc1fa0f106002fc16e0ae04902040f2031), (98,0x3fc1fa0f107383801980c806002fc16e0ae0548248102079), (118,0xe283801980c8060028c102079), (119,0x7f83f41ec0f107003441980c806002e81700ae054829813c09204081e407c030), (121,0x7141980c806002a0080028), (194,0x10007e83cc1e20ad), (248,0x1980c806002e808003a), (255,0x2000f1077039418a0b0), (348,0x7141980c806002b008002c), (357,0x7141980c805702a005c028)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8700a0c2ba402830a8d00a0c2c1402830ac500a0c2a8c02830c9700a0c2b7402830b8300a0c2fb402830ae300a0c05b4028300b100a0c06f40283005300a0c2cb401a5013f855a804fe156e013f82ed804fe0bb2013f8639804fe027e014184c88050602aa014180a9805060fe601418396805060fba014183b5805060f960141855f80506005a014184258050618f60141855680506150e0141857480506151a014185488050615860141855080506178e0141856d8050615f60141857e805061706014185f68050600a6014180588050614620141808f8034a027f0ab5009fc176c027f05d9009fc1f34027f072f009fc1fd4027f076f009fc1f7c027f07f1009fc00b4027f0abf009fc31ec027f084b009fc0534027f014f009fc2ab4027f0a87009fc2fbc027f0107009fc2ba4027f0a8d009fc0884027f0a91009fc034c027f0a99009fc047c027f0ad5009fc043c027f0adb009fc014c15f900ef853e803be188600ef84c8803be057607f68048c0314012300890048c003c012303fd0048c2ad401230abb0048c140c012305db0048c1014012303e30048c16ac012305d50048c175c012304870048c12f401230a650048c158c012305310048c14bc012300c70048c03bc0123091f0048c2274012300910074403be12b200ef84a9803a2018f05bb0063c24dc018f09350264402460b7e009182e880246156a0091855d80246090e009182dd8024618ca009182ed802460bb2009182e9802460b8e009182eb80246112e0091844c802460af20091821a8024616b600918498802460b660091863480246087e009182e08024608fa009182c18024605e6009180488031e0a1a00c781e38031e05ee00c782618031e098a00c782da8031e092a00c782dc8031e095e00c780778031e011a00c780f88031e057200c780798031e057a00c786428031e014a00c784238031e104600c785d38031e103a00c780428031e018e013f809f805061322014183918050600c606f2809fc1c84027f006303784031e057200c784268031e0bb200c7809f8031e132200c786158031e0e4200c783788031e018e0141840c8050600960bf2809fc2134027f0723009fc1a34027f06f3009fc2d34027f004b009fc0054027f0b970518403be156a00ef855b803be0bb200ef82e7803be108600ef809f803be10a600ef8032803be027600ef80a4803be04b200ef80a0803be059600ef807780516105a0145840b80516104201458448805161062014582d28051604a20145812680516169e014585b480516014a0145843c8051601a60145811082d520283085300a0c2ad40283006500a0c04ec0283014500a0c0504044708230111c088c057f0093015fc01d4057f0011015fc1f6c057f06ef015fc0084057f0c29038e401d6156a00758366801d6132206ca8032c01d400cb0065015fc01a4049d0075812b801d600ea02bf835780afe132206b0812bc1b6c04af0991036e4088e1046022384298088e156a0223809d8088e0282022380a28088e028e022380a58088e0126022381118095e04ae02bf800880afe0e5602bf838b80afe144206da812bc1aac04af06b1012bc2884049d022384298088e156a022382ec8088e0446025781278095e00960257853f8095e105e01108127c1a9c049f099103544088e1046022384298088e0022022380c68088e0dd60223837c8088e014a0c2a80c6c012c16d9013f855a804fe13a6013f808b804fe023a013f809f806361322018d8374806360d7a018d840c806360f4e018d842a8063614fe018d80a0804ea023b0065008ec01a40d45011783ba8045e132207768048c16cc012305d10048c2ad401230abb0048c121c012305bb0048c174c012305c70048c175c012305cf0048c1714012304f50048c151c012304c90048c1314012305b50048c1254012305930048c0d34012301170048c20ac012308290048c20b4012308170048c2084012308910048c20c4012305a50048c04740123013b0048c0964012302510048c093401230b4f0048c0244031b02cb00c6c2da4031b077500c6c26440eed00918127802460276009180a580246028a009182bc80246156a0091804980246012e009184028024616960091804880636015e018d85b480636021e018d80288274a023b0ab5008ec175c023b05cf008ec0234023b01f1008ec0ae4023b02bd008ec0294023b02bf008ec02fc023b024d008ec095c04a10117855a8045e0b9e011780778045e108e0117808b80476011a011d80f8804760572011d805280476109a011d8411804760226011d808e802fa022f011700c6c04fc031b085300c6c208c031b013b00c6c31d4031b014500c6c052c031b009300c6c0634044706cd0111c00440fb5018d8429806360bca018d808880636009606ec809fc1afc027f07b5009fc1ea4027f0011009fc212c027f0c25009d4045e156a011784c88045e01f6011784e98045e0dd2011783d38045e10aa011780258045e0276011780a58044201f70ab5007dc264401f705d9007dc214c01f70823007dc04ec01f70147007dc30ac01f700bb007dc008401f706eb007dc02940ddd00ef855a803be059600ef8079803be108600ef8077803ee132200fb8384803ee0f0e00fb83ba803ee0dc600fb8425803ee014a01148077c1c2c01df07770077c1e2401df06e50077c214c01df00a5008a40316001e00c581fe80316156a00c5855d803160a0600c582ed8031607c600c582ea803160bae00c582cd80316120200c58062803be0b7600ef8243803be097a00ef8652803be0ac600ef84b5803be0a8e00ef8264803be126a00ef848f803be113a00ef846f803be115600ef8074803be09a203788062c2404018b00890062c003c018b03fd0062c2ad4018b0abb0062c140c018b0ab70062c176c018b05d90062c1014018b03e30062c16ac018b05d70062c173c018b00ed0062c03bc018b0ca50062c25ac018b04f50062c031401f70127007dc249401f70a7d007dc247c01f70991007dc31bc01f70c43007dc316c0f75) (ReplayFast.packedGroup 3 0xef855b803be0bb600ef82ec803be0baa00ef82eb803be0b9e00ef821b803be086a00ef8077804fe024e013f851c804fe0b7e013f82b1804fe0ba2013f8298804fe027e0141815d80506011a014180f880506028201458391805160fd6014583b0805160fca014580168051603a60145855f8051618f6014580a680516029e0145855680516150e0145857480516151a014585828051615360145856b80516192e0145856e805161706014585f68051615c6014580588051600a6014580b98051601a60145806f80516165a014580ef8017a02830ab700a0c176c028305d900a0c26440283015500a0c054c028307e900a0c1c840283075f00a0c2afc0283002d00a0c074c02830c7b00a0c2ab40283))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa9b0087c2b5c021f0c970087c2e0c021f0bed0087c02c4021f00d30087c037c021f00d90087c047c021f010f009fc017c027f010d009fc019c027f05d1009fc1bcc027f091b02a84043e0b1a010f80258043e0de6010f848d8043e0652010f86018043e0b26010f85d0818ba021b010f0086c20ac021900ef855a803be01da00ef855d803be0a06) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc910087c2adc021f05d90087c174c021f07230087c1fac021f07610087c1f94021f002d0087c074c021f0abf0087c31ec021f014f0087c2a1c021f0a8d0087c2c14021f) (ReplayFast.packedGroup 0 0x87c07c4021f0ab50087c0234021f05db0087c24e4021f09370087c2494021f))))))
def a5 : List (Nat × Nat) := [(50,0xe2833019009e04e0260082021), (58,0x1980c805d0260074018), (72,0xff07e83c41c20cc064030017e0b70570248102079), (98,0xff07e83c41980c806002fc16e0ae0548248102079), (99,0x2000e106f03541a00c5), (119,0xff07e83d81e20e006603201800ba057027812408504081e407c030), (125,0x3201800ba05702b013806c026810407c03801800b4052020), (134,0x4e817407a01f00ec05401a), (135,0x2000fd07203541980c806002e815c0a204f01980c204c02000f8060029), (139,0x7141980c805602a0058028), (142,0x2b013809802080b004201f), (198,0x11c04e017008203b010007c03a019), (295,0x7141980c804e0260038018), (299,0x7141980c804f027003c01c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f83f78007e0e62001f83f18007e0f7a001f80828007e1086001f862d8007e014a001f862b8007e1822001f82e28007e00c2001f83cd8007e18e2001f831a8007e00da001f800f8020e0276008380a3802f200c307bd0030c1fbc00c3059b0030c208c00c30b670030c2da400c30c4d0030c01a40db1002d81f1800b607fa002d855a800b61576002d8281800b6001e002d8032800b60122002d8506800b6156e002d82ed800b60bb2002d82eb800b60b9e002d815d800b6005a006183f6801860ec601268016c06ec005b02bb0016c16ec005b03fd0016c2ad4005b0abb0016c0194005b04850016c176c005b05d90016c109c005b00890016c140c005b0ab70016c1014005b03e30016c16ac005b05d50016c175c005b01570016c054c005b01990016c020c005b08a30016c229c005b09630016c2594005b05950016c1d3c005b07030016c1954005b075b0016c1da4005b0a390016c00b400c301d30030c158c00c305310030c24c400c30b590030c2d6c00c305b30030c10e400c3047d0030c0bcc00c300c50030c1cec00c308470030c03b400c304470030c124400c305890030c0c0400c306b70030c01ac00c3005d0030c2f0400c300610083c07bc020f00050083c0104020f01e70083c20dc020f082f0083c06f4020f09a105a8403b60e7600ed82e8803b60e9e00ed82e3803b6195e00ed8285803b60a2600ed83a2803b605ee00ed817a803b60b8a00ed82a3803b60a9200ed8411803b6014a00ed8624803b617c200ed802581b82018b05c70062c136c018b03cd02854020e0576008381f18020e07fa0083855a8020e1576008382818020e001e008380488020e090a008385068020e0112008386328020e156e008382ed8020e0bb2008382028020e0bae008382e78020e024e008383ec8020e0242008383b38020e1896008385518020e153a008385838020e151e008385448020e15fe008385418020e0e52008380e98020e030a008383d98020e109a008383498020e1312008384b08020e0b56008380528020e005a00838041803160f2a00c5848080316194a00c581ee803160b8a00c5863880316193600c582c48031600de00c5800f8031600ba00c58064802f2010707290041c0614010701550041c055c0107059b0041c2d9c010700830062c019c018b006b0062c1bdc018b091b06274020e03a600828048c16fc012304cf0048c10ec0995008380168020e0b92008380c28020e0d26008383b38020e0f66008384268020e1046008380528020e1856008386168020e0192008380718020e010e008380428020e00be008380698020e00a20083811082d5a00cb00890032c0ff400cb0ab50032c2aec00cb05030032c2adc00cb05db0032c176400cb04050032c0f8c00cb05ab0032c175400cb05c70032c175c00cb00c50032c024400cb00ed0032c0194010709530041c255c0107096b0041c25a40107098d0041c10cc010701ff0041c048401070a390041c144c010705630041c16c40107048b0041c14c4010703d30041c24c4010702230041c16cc010705b90041c020c020f02bb0083c06ec020f01f10083c03cc020f00290083c041c021f09910087c055c021f01530087c1a24021f07e90087c1c84021f075f0087c18b4021f01d30087c01bc021f01e70087c322c021f01eb0087c0144021f00530087c00cc021f000305a84041e0e46010783f28041e0c5e010780e98041e00de010785d08041e03d601e68041c2ad401070abb0041c171c010705db0041c25a40107096b0041c144c0107048b0041c1764010704330041c16f4010709570041c254c01070ab70041c31cc010701410041c020c020f08430083c2074020f00870083c31ec020f0a870083c2a34020f0a910083c03bc020f010f0083c1cbc020f07f10083c041c02870bef00a1c18cc0287002d00a1c08840287006d00a1c2e84028700d9061f4043e1096010f855b8043e0bb6010f82ec8043e1322010f80a98043e0fe6010f83968043e0c62010f85618043e157e010f80168043e00da010f85508043e155a010f809d8043e15b6010f85758043e0286010f857e8043e170e010f80298017a01df0ab50077c1f7c01df099103ee4019601de0065855a8019601da0065855d80196156e006582ed801960bb2006582eb801960b9e0065848f80196124a0065849b8019612720065849a80196024e006584ad801960b7e006580878019604460065809f8019600ca014583ef80516132207dc809fc1edc027f099103dc4019618e6006584258019603be006580a0801961086006582ed8019619220065855b80196014a0065841180196028a006580a48019601c20065807180196027600658032804fa044705d30111c2464135901df83e58077e132207cc80a2c176c028b05d900a2c3064028b081d00a2c31ec028b0a8700a2c2a34028b0a9100a2c051403bf072f00efc1fc403bf002d00efc053c03bf00d300efc088417dd014582ed805160bb2014584c88051602aa014583f9805160e5a0145856180516157e014580168051615420145806980516178e014585c182bea0283079700a0c26440f31013f82e9804fe0a96013f84d6804fe0b8a013f805f804fe0f6e013f84c881ee200cb05930032c210c00cb05d90032c23ac00cb09190032c246c00cb0065009fc162c027f030b009fc15f4027f0093009fc081c027f07f1009fc30ac0f6d010f855a8043e0bb6010f849c8043e126e010f84928043e156e010f82ec8043e0ba6010f82eb8043e0576010f80468043e03e2010f80798043e021e013f84c8804fe02aa013f83f4804fe0e42013f83af804fe157e013f8016804fe18f6013f8543804fe151a013f8582804fe158a013f8551804fe192e013f85c1804fe17da013f80b6804fe0162013f8069804fe01c6013f808f804fe027e0141808680506168601418025805060b8a01418378805061236054a809fc176c027f0939009fc24dc027f05d3009fc1744027f0883009fc1544027f05a9009fc2464027f02b9009fc208c017d) (ReplayFast.packedGroup 3 0x8430041c212c010700830074c171401d304f50074c1d2c01d300a50074c208c01d30c2d0074c2f8401d300850074c014401d3005305a84020e1096008380628020e0e7a008382d98020e0b8e008382898020e0a1a008382238020e078e008382488020e0e96008381808020e014a008384118020e0d72008386158020e00d2008380a3804ea00c305c70030c124c00c304c90030c130c00c305470030c0bdc0a19001f80168007e07c6001f81fe8007e156a001f855d8007e0a06001f80078007e00ca001f80488007e141a001f80448007e18ca001f855b8007e0bb6001f82ec8007e080a001f82d58007e0baa001f82eb8007e0b9e001f80748007e0242001f80938007e12c2001f80c28007e0fee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x427000fc1214003f002d000fc007c00c308a30030c229c00c309630030c259400c30a390030c158c00c305d10030c14c400c309310030c2d6c00c304390030c11f400c305830030c0bcc00c300610041c1dc4010707050041c1d74010707650041c054c010701570041c03140107073d0041c1964010707730041c1d5c010705b30041c16540107) (ReplayFast.packedGroup 1 0xfc0224003f03fd000fc2ad4003f0abb000fc140c003f05db000fc1764003f0405000fc0f8c003f05ab000fc1754003f05d7000fc0194003f))))
def a6 : List (Nat × Nat) := [(15,0x3fc1fa0f1066030017e0b70570248102079), (72,0x3d81e20ee073833c1920a6), (98,0x4001e20ee0680324152091), (119,0x1c00cc06402e80c003a), (159,0x7141c00cc06402b00c002c), (160,0x7141c00cc06402a00c0028), (239,0x7141c00cc06402b80c002e), (273,0x2000fd07a03c41b80ad)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x251820b80c92049b04b10126c0b74049b05730126c0d3c049b09ab0126c23f406490249842b82982047308ab01684088615520221855380886191e0221856f808861242022184918088615ee0221842f82b8a000700030110c022c16fd01eb82e3807ae193e01eb810b807ae17d6022a80ddc0f3c0377048f0611406b611a601ad849b80ca2034f02e300d3c0b9413350103811c8040e04be010380818069e1062025280ccc13040333046f0263402060b760081863b802060102019980f280666134e019980de80666035a0106807ac03d40333085300ccc086c0333001900ccc029c17e90139809c80666029200d08039c066c00e70beb0039c171c00e7022b0039c270c00e7020f0039c07ec17d9005780cc8015e038e0057863b82702008704bd0063400061032000182c5800060002004380398010e18820043802b8010a0347089f00d1c22940347059100d1c0cd40347033900d1c250c0611016982be80b3a02cf05d900b3c176c02cf043700b3c283402cf016700b4c266c02d30991033f4059e0bb6016782ec8059e141e0167821b8059e0d02099a80a5c0bc402970505062f4051e11b20147846b8051e077e0147817380ec2028b08e100a2c167c028b090d00a2c0ee4028b03ed00a2c0ebc028b0a6300a2c0d9c1399014382ea8050e133a014381448050e106a014381498024a027b0857009ec21540df90127855e8049e181e0ba48090c20ac02430831013b4043e155a010f85558043e021e0121857480486192a012184aa8048610da0ace8087c219c021f086905fd4041e15ba010785548041e15c60107849482be201fb08fd007ec23bc01fb04d9007ec15b40a4900e982c0803a60b1e00e982ed803a613b200e9853780b7a013f02ef004fc0bb41335009d82c7802761206009d817e8027611a2009d819e8027616de009d8194802760b72009d817080276126604b48044c2dac011302d904cd4020e0b9e008384c58020e1482008382958020e0ba2008382e680a2a00ff0585003fc03f4188d00278013801fe03a6005c803ec0ac400fb027f003ec2acc00fb084b003ec2abc00fb083d003ec2f9400c9006f82dd801be0ad2006f82468131200db05d30036c09fc00db014b0036c28c400db02790036c221c00db087505f6401ae155e006b85f4801ae16ca0bcc8032c09fc00cb02590032c224c00cb00630032c2eb400cb02550032c092417d9006384498018e175a006380fb82fb200c3035d051540136077e004d82828288a008f090f0023c0c9c008f03250023c0c5406a5002d8422800b60b16002d80b3800b602d2002d801f800b610720092800fc246c003f0ab1000fc2ad4003f0405000fc0c54003f0335000fc27241475000f80d38003e00fe000f80088003e0016000f80198003e1072000f80238314a001b004d0006c1754001b05c70006c175c001b05cf0006c16ac001b03e30006c1014001b03fd0006c2ad4001b05d90006c176c001b0abb0006c3194001b05030006c003c001b00890006c007c001b05af0006c267c001b04810006c10b4001b04250006c10bc001b04310006c13cc001b09e30006c3294001b05c10006c309c001b04df0006c28e4001b095f0006c25c4001b05630006c14c4001b09310006c018c001b05bb0006c0aec001b01bb0006c00b4001b03d30006c167c001b09190006c0184001b047d0006c160c001b00650006c266c001b0b890006c2314001b04690006c0e54001b05b90006c12c4001b08e50006c23b4001b05970006c0f74001b05890006c0c04001b000d0034c01a400d7006b0036c01fc0bfd006982f9801a600de06ac8006c2ad4001b0ab70006c003400d305f30034c1a9400d306ad0034c1b2400d3004b0645400361092000d8034800360346000d8005800360f1a000d838380036001a006d80e9830e20017000b0036c00cc00db009d0049401a60bfe00698316801a60c16006980e9801a600220bc08031c2ad400c705db0031c176400c7042d0031c109400c705cf0031c2aec00c704810031c140c00c704f30031c329400c705c70031c278c00c70c270031c175400c70a390031c158c00c705310031c24c400c7042f0031c170400c704df0031c25c400c7095f0031c10c400c7099f0031c319400c700630034c12b400d30a6d0034c132400d303110034c250400d300690036c2dc400db02f90036c11f400db04510036c266c00db057b0160401a60b26006982d7801a607a6006981ac801a600c20069816e811a200c70ab50031c2aec00c705c70031c278c00c705db0031c176400c704250031c10bc00c705cf0031c120400c704f30031c329400c705c10031c137c00c709710031c257c00c704310031c10b400c7099f0031c16bc00c70c650031c00b400c703d30031c167c00c709190031c018400c7047d0031c160c00c700650031c266c00c70b890031c231400c704690031c0e5400c705b90031c12c400c708e50031c23b400c705970031c0f7400c705890031c0c0400c700630034c020c00d3009f0034c212400d301b90034c1e5c00d307e70034c18c400d306fb0034c002c143100638031801a60da600698359801a600da05f48031c01a400c707250031c018c0de90069803e801a600d20600804fc020c013f0849004fc03a4013f0057004fc027c020f00ed0083c1c34020f07910083c1b9c020f018d03c5403b6012600ed8005803b6002206308074c27ac01d300410074c206401d306e70074c002c0bf10083855a8020e156e008383698020e0d76008383678020e0bea0083836a8020e1086008384258020e17420083809e804ea00cb05b30032c0c1400cb08af0032c124400cb05b50032c128400cb058b0032c240c00cb03dd0032c239c00cb08e90032c0c3c00cb02230032c164c00cb04b101aa401861232006182e98018608ae00618228801861356006184cd8018611e20061847480186060a03dc8016c16cc005b0b710016c11f4005b04510016c266c005b057b0016c0c14005b04910016c0b04005b05b50016c0b0c0941) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2cf83ff800c2058709290161c146c191102c1843c80b0604220bec815fc171c057f022b015fc2694057f087705fc40af6126202bd818b80af614d602bd819580af6065202bd82328247a03c7050900f1c141c12cd0033825d800ce096e09308018c00cc0063003100f1c2004186501c384208070e14ae01c380f68070e03c201c380f18070e03860c76815dc23f4057708f7015dc163c064902b982e780ae6149602b9829680ae612e604e08158c174405630951029f40a2e118e028b84618318204ff098d013fc263c123d0277847e809de1922027784b58152a04b302dd012cc12c404b304f9012cc094404b309ab012cc106c04b30419012cc0c9404b308f901c94094611f60251847e809460726) (ReplayFast.packedGroup 2 0x2e1847380b8611ea02e181f580b7e18360b5c80fdc256c03f7095500fdc21dc03f701fb0577409560b9e025584498095205a309b5019a40b3e18fa091c809dc0d3402770489017d4035e0b4200d7806b804ee0292013a8012c2374004b03b50012c0dfc0735002380128008e004602cf862a80b3e187a))))
def a7 : List (Nat × Nat) := [(0,0x13805b02680e003a01a00c8058022007), (1,0x9402a00d006701800a4022007), (5,0x5402400d005001c00c0052024010006402200e), (6,0xff07e83c41800bf05b82b8102079), (7,0x2a01200680308124070030014806402200e), (15,0x7101fe0fd079028013e09d049023803c01c), (17,0xaa8110048014009e045018008002200f), (18,0x2f015e0ad054823011602c), (19,0x11e04f018409e03e010007c02c011), (22,0x14905401a00b00300148080032008), (24,0x1550220090042014009e0450180080022008), (25,0x1e40e106f835013e092), (33,0x4001fe0e106a834019e0c5), (35,0x3801b80c005d8274130094048023004001c), (38,0x3c419e0be057829812208e), (43,0x1c10d6216006a02000c2054027813404001d), (48,0x3b819e0be05b82bc152091), (49,0x1d58e0617c04001f40f2071034819007803b), (50,0x75638185041f008003e81e40e206401e00ec070037), (52,0x30013c0980480184080021), (53,0x38811e03f01e40e406002d016408202000f8068032012), (54,0x756381850410007d03d01d00d206601f00f007601a), (55,0x3fc1e20e106f037019a0a0), (57,0xeac7030b802000e20640278134060029), (62,0xeac7030e205041f007d03d01e40e2041), (63,0x8801c40c204100f804401c00c), (64,0x3821ac42c00d404001840a80500278134082019), (65,0x17e08003f81fa0f906e03601760b804001fc0bc03e), (68,0xdc06682f014409d04d024811a086), (78,0x1f80e006d02f016e09f04e826813208d), (79,0x19e0a204f824811e084), (107,0x30008203e01e00e006002f015009804000e), (116,0x38a0dc06482f015809d04d024011a08a), (118,0x9403801900a804801a00c003801800a4048019), (122,0x4b00e204d02080bc05a00b), (126,0x3f41f20f106c032412a078), (129,0x5c41f00b604001e40ec05801f00e006e016), (131,0xe086b106a01680ac054), (135,0xeac705), (144,0x5f01f808003e81e80b8033), (147,0x2000ce06082e0122040), (156,0x6002b810006e02080f807803801800bc04c00e), (157,0x70833c13a0910470230110010), (158,0x1f80c804e012008203d), (161,0x15008003f81e80dc06802f010407c03801800a4040008), (162,0xf1077031417c0bb05b82bc15a0aa051027c07402e), (163,0x3c417c0af051827c12202e), (165,0x3c419e0be05782a814c09f), (179,0x7141ca0ba051022810c03a), (180,0x1900a804c022410c084), (204,0x8003841b80d806782800c004f), (209,0xbe05b028013e09a04c0238116016), (211,0x14409f049024411e084), (214,0x35418a0bc050027413401c), (221,0x3c41c20c50608280122085), (225,0x1c10d620e006a026010006102c014009e0410100074032008), (241,0x1fe0f2077839015e0a2), (245,0x1d58e061c50b802000fa071028013c09a030), (253,0x1cb8e060eb03881a408a029), (272,0xe086b3), (284,0x32018a0a8048022410c008), (292,0xa001f40e204101f00c0052020), (294,0xfd07083341820bc05682740f801c), (296,0x3d41d80dc06082f015a09d046010405801c), (298,0x5e010007d03c81d80d0038), (300,0x1fa0cd06082f015a09d03e010405801c), (315,0x10007e83701980c806282f012a07c), (319,0x1fa0f5066032018a084), (325,0x1dc0be05802bc13608b), (344,0x1f80fb07903a817409b), (348,0x4001f20f607a03c01900c505c02a014e068), (349,0xf506e028013a08c), (350,0xf207203581a80c806282f014009f04e825012401c), (351,0xeac7030b802000e206c028011406002f), (352,0x1d58e06071036819808a02d), (353,0x3fc1dc0e706f035c17c0ba), (359,0x7101a80cc064031410803b), (360,0x1e40d406782f814009f04d024811c01e), (367,0x71417603b), (368,0x38a0fa05f02ec154095)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9582f3802561936009585418025615fe009583128025605f20095811080256154a0095854f80256152e0095858c80256162200958557802560bb2009582ed802560856009584ec802560baa009582f4802560b460095809b80256157200958211802560b56009584c98025605260095804a802ce072600b3851a802ce05ae00b3861a802ce146600b384588266a012b05f1004ac2abc012b05d9004ac176c012b09d9004ac186c012b0157004ac10ac012b05e7004ac17a4012b0605004ac181c012b0625004ac0be4012b0221004ac2a94012b0a9f004ac2a5c012b0b19004ac2a2c012b0b01004ac2a14012b0ad3004ac23e4012b0597004ac2374012b030b004ac1824012b057d004ac0b1c012b0847004ac02540167008b0540400de122e00378557800de141a00378312800de0c460037855f800de0c0e00378302800de0bce0037864d800de15060037857f800de15120037858b800de152a0037854e800de15460037864b800de13b20037830d800de193e003785ef800de034a003782e9800de05f2003782ed800de0bb200378213800de02a6003780e7800de0856003782ea800de0b7600378110800de154a0037854f800de152e0037858c800de15520037814d800de04820037812e800de006e00b382e2802ce030200b38107802ce043600b385f6802ce17aa00b380f6802ce162200b38121802ce138600b380db802ce035600b38143802ce051a00b382d1802ce0be200b3857c802ce0b5600b38099802ce0ba200b38483802ce125200b38211802ce069200b38259802ce146a00b3847d81532006f0241001bc2abc006f0a0d001bc1894006f0623001bc2afc006f0607001bc1814006f05e7001bc326c006f0a83001bc2bfc006f0a89001bc2c5c006f0a95001bc2a74006f0aa3001bc325c006f09d9001bc186c006f0c9f001bc2f7c006f01a5001bc171c006f0aad001bc08bc006f022b001bc1704006f0203001bc07dc006f05a3001bc1824006f0aef001bc2414006f00370059c17c4016702cd0059c0dd4016703770059c2374016703610059c183c016700eb0308400de0c4a00378311800de157e00378557800de141a00378303800de0c0a003782f3800de193600378541800de15fe00378544800de162e0037854a800de153a00378551800de192e003784ec800de0c360037864f800de17be003780d2800de0482003782e3800de045e003785ea800de0b860037814d800de05f2003782ed800de0bb200378213800de02a6003780e7800de0baa00378554800de036e0037801b802ce15f200b38083802ce016600b78494802de037a00b78135802de02e200b7859f802de165600b7808480a22006f01b7001bc2124006f0aaf001bc2834006f0625001bc188c006f0abf001bc181c006f0605001bc179c006f0c9b001bc2a0c006f0aff001bc2a24006f0b17001bc2a54006f0a9d001bc2a8c006f0c97001bc2764006f061b001bc327c006f0bdf001bc0694006f0241001bc171c006f022f001bc080c006f0609001bc2414006f022b001bc168c006f0bd5001bc0a6c006f02f9001bc176c006f05d9001bc109c006f0153001bc073c006f0157001bc1754006f05e9001bc0884006f0aa5001bc2a7c006f0a97001bc2c64006f0a8b001bc2c04006f0a85001bc2b4c006f0245001bc0a1c006f028d001bc16ac006f0133001bc222c006f0423001bc005c006f0593001bc0c14006f09ef001bc0cfc006f003702fe402ce039e00b3864b802ce17be00b382e3802ce0b7600b38554802ce15f200b38083802ce125200b380de802ce03d200b3814d802ce048200b380f9802ce04ba00b380f6802ce0b8600b38135802ce041e00b380b8802ce167e00b38595802ce051200b38117802ce045600b380e8802ce030e00b382ce802ce016e00b38066802ce101e00b38059803fe040600ff82d1803fe020200fe80f6c2fb403db0bd500f6c090c176d01d182e380746045e01d181158074617aa01d180998074604d6028880e7c073c03a301d100834079e0c4201e783148079e038a01e782dd8079e0bae01e783118079e157e01e785de8079e0aea01e783138079e109201e780db8079e112601e780f48079e04ba01e781408079e04a601e781218079e17da01e781308079e0426027a80f0c239c03c308e300f0c0bdc03c302ff01864071e0c3601c782da8071e093601c7800b8187a008308e90020c238c008305190020c125c0a51001780e38005e00ee001782dd8005e1032001782c58005e03ce001780f68005e03e60017801f8005e0082001780c38005e10060017800b8315203930b1100e4c1d0415fd019d815980676039201e080a4c0524033b061b00cec1884033b09d900cec06840c31014980cd80526033a0620806cc034401b3014904fc4029e0bb600a782ec8029e084e00a782168029e0d8600a784c881b12006b0a0f001ac2834006b06c5001ac26440d8500138009800d6014e0035801a8036601b200d28182c1b7c060b0b01057940c0615720301820b82ada01bf00d1006fc037c00b9001b83018006e00360712817ec1cdc05fb0b0d057f40bee0afa02fb845780bee08960238817cc043c05f30abf017cc21ac05f30871017cc21bc05f30c95017cc2b2c05f30955017cc256c15d902f784c480bde11b602f7835a80bde0d8e02f7857880bde157e02f7858080bde021e02f7854580bde044202f7858c80bde154a02f7854f82a5a05eb02f3017ac185c05eb0341036040bce068602f381a2817c205e306490178c0eec0c9502ef81dd80bbe079205fa8176c1ab405db07230176c0b3405db0991039040bae12f202eb84a28296a05d3061b0174c26440c3102c583c080b1613220782802cc17c400b302c50304400ee1026003b8406800ee00b2003b85a4800ea05cf083d0173c20fc05cf08410173c1e0c05cf02cd036240b960f1e02e5816681b4205c70ab10171c2384156901fd847e807f611e201fd847d807f606f201fd829180c2a005f059b0017c07f4005f00930017c00bc1349) (ReplayFast.packedGroup 4 0x5bc17f4016f05b7005bc217c016f0607005bc1814016f05e7005bc326c016f0a83005bc2bfc016f0a89005bc2c5c016f0a95005bc2a74016f0aa3005bc1894016f02f9005bc0884016f0aa5005bc2a7c016f0aa9005bc17a4016f0aaf005bc176c016f05d9005bc2764016f0427005bc186c016f0af9005bc26d4016f0439005bc0bfc016f0491005bc0ccc016f0337005bc1734016f0555005bc16ac016f03f3005bc1634016f062b005bc30ec160500b38122802ce03560bb6804ac2abc012b0a0d004ac1894012b0623004ac2afc012b0607004ac1814012b05e7004ac326c012b0a83004ac2bfc012b0a89004ac2c5c012b0a95004ac2a74012b0aa3004ac325c012b09d9004ac186c012b0c9f004ac2f7c012b01a5004ac0be4012b05db004ac1764012b0427004ac054c012b01cf004ac2b9c012b05d5004ac16ec012b0221004ac2a94012b0a9f004ac2a5c012b0b19004ac2aa4012b05c5004ac0604012b020f004ac086c012b01e9004ac0794012b0bed004ac2b3c012b0bd5004ac2c44012b05b5004ac06dc012b01ab004ac164c012b0243004ac17c4012b0af9004ac041c012b0907004ac0254016709c70059c0a74016702870059c0a34016705ab0059c04d4016705d10059c09bc016704230059c1854016703b70059c0e0c016706110059c0fac016701310059c07840bf9009582f880256120e00958121802560b2600958303802560c0a))
def a8 : List (Nat × Nat) := [(9,0x5702400dc05001f00c005e02d010004401c00b), (11,0x55406601b00c205e02c014009a04a01c0074032004), (13,0x7c02b013c09003c007803a00d), (23,0xb804a01000710360194070030014809002200d), (26,0x38a0e505b026006c018), (27,0x2c20fd07c03241820b604802000fe079038818406c010), (29,0x9601b008803601800b803c00c004), (32,0x3e41d00e706b8324166078), (44,0x5b024011208701b00a0030010), (74,0x2c00c906082f016c09004001fc0f2071036818406c010), (83,0x38a0d505b026006c018), (89,0xbc03e010007f03c81a00c2057), (91,0x4041b00cf064830416c0a004c824011c08002f01700b605402780d803c010), (108,0x30015c080037010407c030017809804000e), (111,0x5702780dc05e01f00c005e026010007c02c00e), (164,0xe283c016c090028813c06c010), (206,0x16007001f40e206102c014004001d), (227,0x55407c83641980c905b02400d805e028012807003600e8064020004), (228,0x17e8b4e0b6056028806c02c), (231,0x1c10d620d403f81840be054), (243,0x74138184041f80f206082d812007003201840bc05002680d8032010), (246,0x3ab1c0c2f00f807202000fe07903881a80c8058), (254,0xf907a82a414c0a004c8220050018), (354,0x7141980c805b02a006c028), (369,0x3880b3), (370,0x6603241800890260100050018), (371,0x3301920b60448130082039), (372,0x7141980c805b024006c010), (373,0xc8063829c12e086), (374,0x1c5066030015209e044810003c018), (375,0x3041620a904f00b803c010), (376,0x2c415209e02000b803c013), (377,0x30416c0a104f80d8030010), (378,0x2d814209f02000d8030010), (380,0xe0a0f2), (381,0x1d20c5054024011e089), (382,0x17e8b4e0b6054028806c028), (384,0xe282c414204e), (386,0x1748afe0b6051027006c01c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x607002ac189400ab02f9002ac088400ab0aa5002ac2a7c00ab0a97002ac2c6400ab0a8b002ac2c0400ab0a85002ac2b4c00ab0aaf002ac176c00ab05d9002ac186400ab00550051c054417010071802e801c60c3a0071844c801c611a2007181a4801c6122a007182c7801c6120e007182c5801c60bce007182f4801c60c0a00718303801c60c4a0071817c801c6044200718552801c6153e0071854b801c6163200718545801c6160200718542801c615a60071864d801c615060071857f801c615120071858b801c6152a0071854e801c6154600718557801c60bb6007182ec801c6061a0071861a801c60b6a0071849a801c60c3200718174801c602a2007180a6801c605b200718628801c6064a007185ec801c60c3e00718258801c60b1a0071818c801c606260071863b801c6033e00718314801c61606007182fe801c6056a00718092801c6170200718038828f200bb08d1002ec0d2400bb0915002ec163c00bb0907002ec162c00bb05e9002ec189400bb0aaf002ec176c00bb05d9002ec177400bb005d0051c028c016f030d005bc30d4016f0935005bc0ba4016f0451005bc0b64016f0325005bc2f64016f094b005bc1174016f08c3005bc24c4016f093b005bc24f408f500a3844f8028e11a200a381a48028e122a00a382c78028e120e00a382c58028e0bd200a385578028e0bb600a382c48028e060e00a384a28028e128600a384a08028e137e00a38051802de119200b78461802de117a00b7823d802de064a00b78222802de08ba02e88051c163c01470aaf0051c176c014703290051c0cac014704650051c22ec014708c10051c0ba401470445023d401761132005d8468801760692005d848a801760b1e005d83128017605f2005d811080176154a005d854f801760c0e005d8302801760bce005d864d801761506005d857f801761512005d858b801760bd2005d8557801760bb6005d82c880176013e005d8189801760652005d819580176035a005d82dc801760b02005d82328017605ae005d84da8017605a2005d830d801760c1e005d819b8017607e6005d81fb8017607f6005d84298017605fe005d8581801760c22005d8315801761262005d80528017601ce005d8253801760956005d830f801760c52005d81568017604ca005d810e8017604ea005d813e82fd2009f04110027c163c009f09150027c0d24009f08d10027c0cac009f02d70027c183c009f0aaf0027c1764009f05db0027c0ca4009f04650027c186c009f01530027c055c009f0c9f0027c0ba4009f0a0d0027c29ac009f01ad0027c16ac009f05e70027c17a4009f06050027c181c009f06250027c0be4009f02210027c2a94009f0a9f0027c2a5c009f0b190027c2a2c009f0b010027c2a14009f0ad30027c326c009f0a830027c2bfc009f0a890027c2c5c009f0a950027c2a74009f0aa30027c325c009f0aa90027c188c009f0abf0027c1874009f002b0027c0bfc009f03f30027c0fdc009f004f002ec0fec00bb0931002ec2c0c00bb0611002ec18ac00bb04a7002ec12ac00bb00a5002ec039c00bb0b83002ec2f1400bb01d9002ec187c00bb0629002ec034c00bb02ad002ec0a5414e1002b830e800ae0b1e002b848a800ae0692002b8468800ae0656002b816b800ae0c1e002b8429800ae0bce002b82f4800ae0c0a002b8303800ae0c4a002b817c800ae0442002b8552800ae153e002b854b800ae1632002b8545800ae1602002b8542800ae15a6002b8557800ae0bb2002b82ed800ae0652002b8232800ae0c36002b80ab800ae0afe002b862a800ae113e002b864d800ae1506002b857f800ae1512002b858b800ae152a002b854e800ae1546002b80d6800ae02a6002b856e800ae05d2002b82c0800ae180e002b82c4800ae120e002b82c5800ae0bfa002b8183800ae0056005d8494801760932005d857180176137e005d85f88017603ae005d80b5801760afa005d8222801760c12005d841f8017601ee005d803d8017600ba00a380388028e186e061e803dc208c00f700a3003dc032400f70193003dc026400f700bb003dc201c00f7017f00c7401560b72005582fe801560b1e00558303801560c0a005582f3801561936005585418015615fe0055854480156162e0055854a80156153a00558551801560c4a0055817c80156155e005582ed801560bb20055830c8015605d2005580a68015609620055862880156020e00558314801560c3e005580e680156056a005580cf8015600e20055802d8015603de09c08027c0bfc009f03130027c06b415f1004582db80116155e004582ed801160b6a004582c980116008a004f82f88013e120e004f860f8013e0c4a004f817c8013e0442004f85528013e153e004f854b8013e1632004f83038013e0c0a004f82f38013e1936004f85418013e15fe004f85448013e162e004f82f48013e0bb2004f82fb8013e00f6004f80338013e1572004f855e8013e0bfa004f804f8013e016e004f820e8013e083e004f82d18013e0b56004f81d98013e07f6004f81f98013e0c22004f83158013e1606004f81128013e04de004f84278013e009e0055814480156051e0055814a80156052e00558594801560222005580868015602d6005580ba8015603160055841780156014a005580688015600aa00cd858880336100200cd85d480336078200cd804281822016f05fd005bc217c016f0aaf005bc1764016f0861005bc16d4016f0607005bc1814016f05e7005bc326c016f0a83005bc2bfc016f0a89005bc2c5c016f0a95005bc2a74016f0aa3005bc325c016f0625005bc0be4016f0221005bc2a94016f0a9f005bc2aa4016f0623005bc2afc016f05e9005bc176c016f00b70066c1864019b02e90066c053c019b01b30066c283c019b042d0066c189c019b0af90066c26d4019b05750066c15bc019b05670066c0bfc019b06210066c18a4019b062b0066c0ccc019b0bdf0066c098c019b085d0066c16ac019b03f30066c0a24019b0b030066c0a5c019b02a10066c048413f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x55817c8015604420055855280156153e0055854b80156163200558545801561602005585428015615a60055864d8015615060055857f8015615120055858b80156152a0055854e8015615460055864b801560c460055855f80156155e005582ed801560bb2005582c68015606360055818c8015606260055845e801561606005582fe80156060e0055819280156024a00558490801560b66005584a0801560b72005584df801560afa0055802a8022e13b2008b85f88022e0c36008b83048022e193e008b80ab8022e02a6008b862a8022e1702008b80838022e03ae008b80b58022e00b6008b85938022e04e2008b85f68022e011600a380af82c7200ab05fd002ac179c00ab05e9002ac181400ab) (ReplayFast.packedGroup 2 0xa382e88028e0c1e00a382dc8028e0bae00a382a18028e0c5200a3810e8028e04ea00a3813e802ea011701250045c014c00b500558038801560b120055802e801560c3a0055844f801560afe0055844c8015611a2005581a480156122a005582c780156120e005582c5801560bce005582f4801560c0a00558303801560c4a))))
def a9 : List (Nat × Nat) := [(21,0x40019c0c105b027813a09a04c825c12008b02080f806c010), (34,0x1820bc05b027012008003081780b805b02c80d8042010), (39,0xce06082fc16c09d04d026412e090045810406c010), (42,0x1820b604e826c132090045810406c010), (46,0x19e0c105b0274132090045810406c010), (56,0x1820b604e826412c090045810406c010), (61,0x23e0ce05602a00bc04f026812808a03c01c00c005a0290070030010007), (69,0x11e04f01780b604101d807c02c00e), (81,0x10107d837416c0ac0480134078036018009002000c)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x151800a8054601f2013280a6c2abc029b062500a6c17a4029b060700a6c0ba4029b014f00a6c1824029b061900a6c2af4029b004f00a6c2754029b0ab900a6c04a4029b00c900a6c028c029b05e700a6c1814029b02f900a6c0884029b0aa500a6c2a7c029b0a9700a6c2c64029b0a8b00a6c2c04029b0a8500a6c2b4c029b0c9b00a6c2a0c029b0aff00a6c2a24029b0b1700a6c2a54029b0a9d00a6c2a8c029b0c9700a6c188c029b0abf00a6c176c029b05d900a6c266c029b0a3700a6c15fc029b037f00a6c1144029b014d00a8c25e402a3060f00a8c033402a3062100a8c0524026d014f81b08053e06be0a3680a6c17a4029b060700a6c013c029b09d500a6c04a4029b00c900a6c1894029b0aaf00a6c176c029b089f00a6c0dfc029b045100a6c28dc029b060f00a6c25e4029b00f900a6c03340c4100a182cc802860c4a00a182f4802860c0e00a1802780286019200a1855780286157a00a1830b8028613aa00a181fb80286025600a182fb80286136a00a182c880286157200a18051802860bce00a183028028605f200a1811080286154a00a1854f80286152e00a1858c80286151600a1858080286150a00a1856980286193600a185418028615fe00a1854480286162e00a1854a80286153a00a1855180286192e00a1831180286157e00a182ec802860b4600a181dd80286076e00a181de802860c1200a18307802860c4200a180a480286104600a1842c80286026e00a183fe80286002a00a1854080286116e00a1819980286066200a1817a802860b2600a182c680286108a00a1840c80286136e00a1805082d82026f0205009bc1664026f0ac7009bc3154026f089f009bc0024026f0371009bc2dfc026f05bf009bc08cc026f02c10116404d6025201358088804d60c4a01358311804d6157e01358303804d60c0a013582f3804d6193601358541804d615fe01358544804d6162e0135854a804d6153a01358551804d6192e01358557804d61572013585e1804d60bd201358027804d601920135855e804d60c2e013584ea804d607ee01358095804d60bee0135830c804d613ae013582d0804d615ce01358051804d605f201358110804d6154a0135854f804d6152e0135858c804d6151601358580804d6150a01358569804d6075601358511804d60b3a013582d1804d60776013581db804d6077a01358304804d60c1e01358310804d6029201358102804d610460135842c804d602660135800a804d6158e013581c4804d6159e01358108804d6017e0135811a808b20267060f0099c208c026706210099c167402670aaf0099c0ba4026706190099c0444026706070099c1814026705e70099c326c02670a830099c2bfc02670a890099c2c5c02670a950099c2a7402670aa30099c325c026701290099c2b9c026706250099c188c02670abf0099c2954026700c10099c1714026702110099c0864026702350099c2b3c026706290099c2f24026709830099c245c026705d70099c0aac0267054f0099c12b40c3d012b84da804ae0b22012b819f804ae024a012b8199804ae05a2012b8498804ae0626012b81818266a02530aaf0094c283c02530a0d0174404960b220125819f80496062e02d08088c2abc022305db0088c17640223014f0088c0554022306190088c27640c350109855780426157a010982f4804260c4a0109806480426136a0109830380426009e0109804f804260c2e010982ed804260c420109864180426019a010982ba80426129e010984a4804260a160109828980426078a010982e28042609f6010982e9827b2020305ad0080c126c020304830226403fe0b6a00ff82e1803fe0baa00ff8312803fe05f200ff8554803fe0c0e00ff8302803fe0bce00ff864d803fe150600ff857f803fe151200ff858b803fe152a00ff854e803fe154600ff8038803fe019200ff857c803fe0bd200ff824d803fe0c4e00ff8122803fe109200ff8143803fe053e00ff859d803fe04a600ff82e8803fe04c200ff8136803fe0b9600ff8314803fe0c2a00ff8522803fe0ae609b2807bc0aac01ef02a9007bc187c01ef049b03134039e159e00e784b38039e10da04ca8066c2df4019b0c83023e40326155e00c982ed803260bb200c9821380326085a02e8805bc2484016f05b300834028e155e00a382ed8028e0bb200a380ab8028e02a200a3830d8028e13b20618803dc0fec00f70615003dc242c00f7031d003dc14f407cd00718557801c60bb6007182ec801c6029a007180a9801c60c32007184ec8186a00bb0bcf002ec034c00bb082d002ec047c0225005580ec801560b72005582528015609520055830f801560c52005580cf801560352005581538015614e20055814d807a2009f0aaf0027c176c009f05d90027c10c4009f042b0174400ae11a2002b81a4800ae122a002b82c7800ae0bd2002b8312800ae155e002b82ed800ae00ba002b8038800ae00aa002b8194800ae0656002b80d6800ae009e002b8603800ae1176002b8015801ee0b2203348015c181c005706050015c179c00570c9b0015c2a0c00570aff0015c2a2400570b170015c2a5400570a9d0015c2a8c00570aaf0015c176c0057058f0015c2454005703490015c0154005701ad0015c1764005708d10015c0ca40057032b0015c11940057061b0015c054c00570add0015c17a4005706250015c0be4005702210015c2a9400570a9f0015c2a5c00570b190015c2a2c00570b010015c2a1400570ad30015c15fc005701570015c3154005702d70015c183c005708530015c0ba400570a0d0015c22fc005705810015c01c400570c070015c01740057004f0015c16240057061d0015c227c005708990015c241c0057058b0015c17f4005703070015c2e04005709290015c251c005709410015c2b8c005709bf0015c2fc4005701d70015c05ac0057057d0015c18240057083f0015c208c005700f70015c01ec0057008b0015c1854005703e70015c028c0057002b005bc04ac016f0129005bc18ac016f055d005bc078c1635) (ReplayFast.packedGroup 4 0x151830b8054607ee0151830380546155e0151855e805460c4a015180948054613ae0151806480546026a01518315805460bd2015184da805461766015180278054613aa015180958054605d20151855c80546022201518302805460bce0151864d8054615060151857f8054615120151858b80546152a0151854e8054615460151864b805460c460151855f805460bb6015180a88054e13360153851b8054e029a015382288054e12f2015385f58054e019a062080a8c164402a3089f00a8c22dc02a3036b00a8c0cc402a3096700a8c163402a3038700a8c260c02a3031f00a8c156c02a3092900a8c17340a4101358312804d60bd201358303804d6009e01358064804d6155e0135855e804d60c2e013584ea804d607ee01358095804d60bee013584da804d60b2201358174804d60c3201358094804d613ae0135855c804d6022201358051804d60bce01358302804d605f201358110804d6154a0135854f804d6152e0135858c804d6151601358580804d6150a01358569804d6193601358541804d615fe01358544804d6162e0135854a804d6153a01358551804d6192e01358311804d6157e013582ed804d617860135809a8054601420151863080546029e0151830480546029a015182bd80546116e0151845c8054606d60151862a805460666015184b380546068e0151822780546070e015181c0805460c3e015180668054616060151830780546033e0151831080546109e))
def a10 : List (Nat × Nat) := [(21,0xc105b0274132090045810406c010), (39,0xb6048021406c010), (42,0x1ba0db06682d812007f037015c09e04901f00ec06c010), (46,0xba05701e80dc03e01e00ec06002f01680a801c00c), (56,0xb6048015406c010), (61,0x1fe0db06082d815409f04800e806c010), (80,0x2d81620af053827c12006e024810006c010), (81,0xb604800d8020005), (91,0x704358835c0b4054), (100,0xd505b024006c010), (102,0x7903c41c80de06a033c1940c6062828811c084), (115,0x1d58e5a0f607903b81d40e8072031814c0a2), (123,0xd906482d812008103f81c406c010), (127,0x3841b20d6064830416c09004001fc0dc06c035817809403e01b00a8032010), (128,0x3e41d00e1067832418c088), (132,0x3e41dc0ea07403901b60cc06302d813e090038010006c010), (136,0xb6048019406c010), (146,0x1e40db06a033c1820be04f827412408e), (148,0xe505b024006c010), (149,0x3c81a80cf06082f814409f04e824811c084), (153,0x7803201820b605602ac12007f037014007803601800a402000c), (154,0xc805b02bc13e09003f810006c010), (155,0x1d58e0655407802d81500a705102100e206e028012408a03001680a4014004), (166,0x6f032016c0af055829c120086037010006c010), (167,0x1c5079033415e0ab054829c144092), (168,0x1900b605782ac14e09f048010006c010)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x151854e8054615460151864b805460c2e0151855e8054613ae015182f480546009e015184ea80546002a015185118054607f20151831580546178601518050805460bfa015180ee805460b42015181d6805460b3a0151817c8054604420151855280546153e0151852e805461606015182d58054615ce0151805180546152e0151858c8054615160151858080546150a0151856980546040a0151809a8054601f201518588805460702015181bf80546159e015185638054602ee015181368054600a20151808680546052e015185a280546044e0288809ac04a4026b0111009ac1894026b0623009ac2afc026b0607009ac1814026b05e7009ac326c026b0a83009ac2bfc026b0a89009ac2c5c026b0a95009ac2a74026b0aa3009ac325c026b0aaf009ac2ae4026b062b009ac2f0c026b05fd009ac0774026b059d009ac0be4026b0221009ac2a94026b0a9f009ac2c0c026b004f009ac17a4026b0a97009ac2c64026b0a8b009ac2c04026b0a85009ac2b4c026b00a3009ac2e04026b0617009ac2b9c026b0071009ac2ebc026b0627009ac2424026b013500a8c244c02a3038100a8c0dfc02a30acf00a8c2b1c02a3026d00a8c014402a3010d00a8c046c02a3029700a8c017c02a3028900a8c164c02a305d7020e404d60c4e013582ce804d60c4a01358311804d6022201358303804d60c0a013582f3804d6193601358541804d615fe01358544804d6162e0135854a804d6153a01358551804d6192e01358094804d615ce013583fd804d615820135855f804d60c1e01358411804d6109a01358065804d60b8a01358108804d6043201358567804d60c520135860b804d613060135848b804d6131605528065c171c019700bf0065c08d404590015830c800560c0e0015855780056157a00158312800560252001584eb800560bd2001580278005613aa001582d0800560c2e0015855c80056022200158302800560bce0015864d8005615060015857f8005615120015858b80056152a0015854e8005615460015864b8005615ce001580518005605f20015811080056154a0015854f80056152e0015858c8005615160015858080056150a00158569800560c460015855f800560b46001581d9800560776001581db80056077a001581d5800560c1200158307800560c42001580a4800560b3a001584118005617d60015810280056002a00cb85638032e070a00cb81c48032e160600cb85678032e109a00cb81088032e017e00cb811a808b2002b0619000ac185c002b03bb000ac1824002b03bd000ac1884002b0205000ac181c002b0605000ac179c002b0c9b000ac2a0c002b0aff000ac2a24002b0b17000ac2a54002b0a9d000ac2a8c002b0c97000ac1894002b0623000ac2afc002b0111000ac2abc002b0ab9000ac2fac002b03b7000ac183c002b0823000ac1674002b0149000ac0ecc002b05a3000ac013c002b05e9000ac0be4002b0221000ac2a94002b0a9f000ac2a5c002b0b19000ac2a2c002b0b01000ac2a14002b0ad3000ac028c002b00a1000ac17f4002b0b81000ac0ba4002b0abd000ac04a4002b09d7000ac2b9c002b00c9000ac01c4002b0c7b000ac2a1c002b0b15000ac2a4c002b0a9b000ac2a84002b05d9000ac0054019703050065c2454019700cb009ac20cc026b084d009ac1854026b0387009ac2b3c026b0177009ac0844026b022d009ac08cc026b0235009ac08fc026b0093009ac321c026b0011009ac0584026b0581009ac17c4026b0191009ac3144026701d305c34032e0c3200cb83108032e040a00cb83078032e104600cb82ce8032e0b4600cb8065804ce017e0133811a808b2019709150065c18840197060f0065c168c01970aaf0065c0ba4019701110065c181c019706050065c179c01970c9b0065c2a0c01970aff0065c2a2401970b170065c2a5401970a9d0065c2a8c01970c970065c04a401970ae70065c1894019706230065c2afc019705c50065c0844019702190065c2b3c019706290065c260c019704b10065c153c0197054d0065c1594019704150065c0aec0197062b0065c1604026500158303800560c0a001582f3800561936001585418005615fe0015854480056162e0015854a80056153a0015855180056192e00158312800560c460015855f80056022200158557800561572001583108005617d6001582ce80056029200158307800560c320015830b80056157a001580948005615ce00158064800560bd20015842c80056002a00cb80998032e14aa00cb83158032e042200cb810c8032e147200cb85678032e0c5200cb84c18032e0aca055e8050c2abc014302e90050c1864014306070050c2af4014306250050c04a4014309d70050c17a40143004f0050c2754014305a10050c185c01430ab90050c0444014306050050c179c01430c9b0050c2a0c01430aff0050c2a2401430b170050c2a5401430a9d0050c2a8c01430c970050c2b9c014300c90050c028c014302f90050c088401430aa50050c2a7c01430a970050c2c6401430a8b0050c2c0401430a850050c2b4c014306230050c2afc014309b50050c0fdc0143012b0050c17dc014301350050c18ac01430bb30050c189c014300a10065c0eac01970a230065c1674019705a30065c0eec019703b70065c0ef4019706090065c183c019706210065c0524019702070065c211c019708590065c2fac019700cb00a8c15ec02a30c5500a8c005402a30a5500a8c084402a3021900a8c2b3c02a3062900a8c260c02a3056502af4032e104600cb82ce8032e0bb200cb85408032e146e00cb80048032e0b7e00cb80498032e058200cb8065802fa014306170050c0fdc014306190050c181c01430aaf0050c2af4014306250050c04a4014309d70050c17a40143004f0050c275401430ab90050c0444014306050050c179c01430c9b0050c2a0c01430aff0050c2a2401430b170050c2a5401430a9d0050c2a8c01430c970050c188c01430abf0050c054401430c610050c0ef4014300a100a9c2fac0c41) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb170003c2a54000f0a9d0003c2a8c000f0c970003c2abc000f0ab90003c2f0c000f05fd0003c0774000f059d0003c0be4000f02210003c2a94000f0a9f0003c2c0c000f004f0003c17a4000f0a970003c2c64000f0a8b0003c2c04000f0a850003c2b4c000f00a30003c2e04000f02e90003c1864000f0ae70003c01c4000f00c90003c2b74000f0acf0003c0e34000f026d0003c15fc000f089f0003c22fc000f08c70003c3154000f011b0003c012c000f00530003c0c14000f01070003c2b8c000f09150003c2f64000f00550003c0c9c000f05f10003c23e4000f000700aac0b4c14a1011b80868046e0236015585a28055600b6015580b9805560072010680a9c182402a7062b00a9c167402a7062500a9c0be402a7022100a9c2a9402a70a9f00a9c181c02a7060500a9c179c02a70c9b00a9c2a0c02a70aff00a9c2a2402a70b1700a9c2c0c02a7011100a9c2a5402a70a9d00a9c2a8c02a70c9700a9c04a402a70ae700a9c028c02a7004f00a9c17a402a70a9700a9c2c6402a70a8b00a9c2c0402a70a8500a9c2b4c02a7062300a9c2afc02a708dd00a9c0e0402a7037f00a9c0df402a7096700a9c2b3c02a70ac700a9c135402a7026d00a9c014402a7062700a9c043402a702a900a9c0a5c05110151830c80546155e0151855c8054603420151809480546022201518312805460c460151855f805460c0e01518302805460bce0151864d8054615060151857f8054615120151858b80546152a) (ReplayFast.packedGroup 1 0xf06170003c2414000f01290003c0444000f06250003c188c000f0abf0003c181c000f06050003c179c000f0c9b0003c2a0c000f0aff0003c2a24000f))))
def a11 : List (Nat × Nat) := [(3,0xea06402e816c0b005602ac1520a604f02400fe06c02000f806c010), (10,0xc805b02c415e0a6048010006c010), (80,0x6402d815e09f048010006c010), (101,0x2b00e206e03601a00a003c01800b4054024), (141,0x3821ac41d40d405d02780f406e03601ac0bc05402780f807602a00f806801c007), (153,0x3821abc1c00d402f815009e01f), (154,0xfe05d02d81600af0558278120071034014008003e01b00c0052010), (168,0x1900b6057829812007102000d8052010), (169,0x1fc0ba05c02d81600af05682ac14c09003881b80bc03e01b00a003e010)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5582f480156029e005581c380156070200558304801561606005583078015601f200558097804d2002b0aaf000ac2ae4002b0129000ac0444002b0607000ac1814002b05e7000ac326c002b0a83000ac2bfc002b0a89000ac2c5c002b0a95000ac2a74002b0aa3000ac325c002b0625000ac188c002b0abf000ac0154002b0bc3000a401560c2e0055831080156077a0055806480156025200558557801560bb60055802780156157a0055864180156000e00558174801560c0e005583128015613ae005582f48015613aa00558088801560c0a005582f3801561936005585418015615fe0055854480156162e0055854a80156153a0055855180156192e00558573801560ff600558311801560c56005585de801561472005581fc8015617a6005582ae801560a16005586308015612ee005582e080156029e04de800ac185c002b0621000ac0ef4002b0007000ac0284002b05fd000ac2abc002b02e9000ac1864002b0607000ac2af4002b0625000ac04a4002b09d7000ac17a4002b004f000ac2754002b0ab9000ac0774002b0015002ac16ac00ab012f002ac318400ab0615002ac0e1c00ab0385002ac259c00ab036b04cd400560baa0015806480056025200158557800560bb60015802780056157a00158310800561906001582cc800560c2e0015855c80056022200158303800560c0a001582f3800561936001585418005615fe0015854480056162e0015854a80056153a0015855180056192e001585738005600e200158312800560c460015855f80056002a005584b380156159e005582df8015612e600558285801560a1e005582eb801560ae2005582ba801560b8a0055827b801560c5200558313801560c1e0055813080156144e005584498015610b600558150809e2002b05d5000ac1884002b0129000ac0444002b0607000ac1814002b05e7000ac326c002b0a83000ac2bfc002b0a89000ac2c5c002b0a95000ac2a74002b0aa3000ac325c002b0625000ac188c002b0abf000ac2ab4002b095b000ac13a4002b0aef000ac1434002b050f000ac2dec002b0159000ac175c002b05c1000ac189c002b0243000ac2cc4050d000780508001e0bfa000783038001e155e0007855e8001e0c4a000780948001e13ae000782f48001e009e000784ea8001e0b420007830b8001e1572000780888001e0192000780518001e0bce000783028001e05f2000781108001e154a0007854f8001e152e0007858c8001e1516000785808001e150a000785698001e1936000785418001e15fe000785448001e162e0007854a8001e153a000785518001e192e000783118001e157e000785568001e0bb60007800a8001e14460007852e8001e075a000782d58001e07f2000785818001e0b3a000783158001e17860007802a8001e0c42000786418001e000e015184ad805460712015181c08054612fe0151857780546158e01518307805460a1a015185bd8054600a201518426805460bae015182b8805460c4e015183148054604860151813282e8a000f06210003c04a4000f01110003c1894000f06230003c2afc000f06070003c1814000f05e70003c326c000f0a830003c2bfc000f0a890003c2c5c000f0a950003c2a74000f0aa30003c325c000f0aaf0003c2ae4000f062b0003c2f0c000f05fd0003c0774000f059d0003c0be4000f02210003c2a94000f0a9f0003c2c0c000f004f0003c17a4000f0a970003c2c64000f0a8b0003c2c04000f0a850003c2b4c000f00a30003c2e04000f02e90003c1864000f06170003c2b9c000f00c90003c01c4000f05db0003c259c000f0acf0003c09b4000f01510003c1714000f04f70003c119c000f04630003c0e34000f000700a9c15fc02a708c700a9c182402a70c5500a9c002402a7011b00a9c012c02a7005300a9c0c1402a7010700a9c245402a70bd900a9c312402a7003900a9c17c402a7059300a9c06bc17810151806480546025201518557805460bb60151802780546157a0151831080546190601518088805460c4a0151831180546157e01518303805460c0a015182f3805461936015185418054615fe0151854480546162e0151854a80546153a0151855180546192e0151855c805460c56015185e1805460c2e015182868054616f6015185bb805460bae015182b8805460aee01518313805460c1201518144805460c520151830f80546108e0151814f8054611260a2e802ac04a400ab0111002ac189400ab0623002ac2afc00ab0607002ac181400ab05e7002ac326c00ab0a83002ac2bfc00ab0a89002ac2c5c00ab0a95002ac2a7400ab0aa3002ac325c00ab0aaf002ac2ae400ab0617002ac2af400ab09d7002ac17a400ab004f002ac275400ab0015002ac288c00ab03f9002ac18ac00ab0bc3002ac028400ab05fd002ac077400ab05ab002ac168400ab03ad002ac297400ab0ae7002ac054400ab0609002ac241400ab0153002ac183c00ab005500abc2b3c02af021100034015602a200558304801560c3200558557801561572005580d0801560b8e0055809480156022200558312801560c460055855f801560c0e00558302801560bce0055864d8015615060055857f8015615120055858b80156152a0055854e8015615460055864b801560c2e0055855e8015613ae005582f480156009e005584ea80156002a005585118015607f20055831580156178600558050801560bfa005580ee801560b42005581d6801560b3a0055817c8015604420055855280156153e0055852e801561606005582d580156152e0055858c8015615160055858080156150a00558569801560146005585c08015605d2005580388015601920055856e80156155a005584ad801560712005584bf8015613060055857780156158e005580ac8015603f2005580288015602aa005581378015604ca005580838015615c6005583148015600aa0157848b8055e13da015782a68055e09c609e480aac043402ab029700aac065c02ab028500aac064402ab024b00aac05d4020d) (ReplayFast.packedGroup 4 0x135855f804d6155a01358088804d615de013580fc804d61572013580ac804d605d2013584b3804d6089e013582e1804d60142013582fe804d603ba013582ea804d60342013585f5804d6000e013582cc804d6152e0135858c804d6151601358580804d6150a01358569804d60146013585c0804d600e201358064804d615ba013582ed804d60c12013581b8804d60af60135845c804d618aa01358028804d6026a015182cf805461226015182788054609ca015181cb805460ba2015182308054605ba015180aa8054608fa015182fb805461022015184a6805460322015184988054615c601518597805460972015180df8187a026b0625009ac0be4026b0221009ac2a94026b0a9f009ac181c026b0605009ac179c026b0c9b009ac2a0c026b0aff009ac2a24026b0b17009ac2c0c026b05c3009ac1754026b0a95009ac2a74026b0aa3009ac325c026b0623009ac2afc026b0111009ac2fac026b00c9009ac01c4026b060f009ac208c026b084d009ac03e4026b00ab009ac032c026b0155009ac1714026b05d10272401560c320055800a80156025200558303801560c0a005582f3801561936005585418015615fe0055854480156162e0055854a80156153a0055855180156192e00558312801560c460055855f80156155a005580888015615de005580fc8015612ce005582ea80156155e0055855c80156034200558003801560142005582fe8015605d20055817c8015604420055855280156153e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x135817c804d6044201358552804d6153e01358303804d60c0a013582f3804d6193601358541804d615fe01358544804d6162e0135830b804d60bd201358557804d6157a01358027804d613aa01358094804d613ae0135802a804d618c2013581f8804d61606013582d5804d60c320135800a804d6152a0135854e804d615460135864b804d60c46) (ReplayFast.packedGroup 0 0x4d60c4a))))
def a12 : List (Nat × Nat) := [(3,0x6402d815e0a6048010006c010), (10,0x6402d815e090038010006c010), (42,0x3981900b605802bc15609003f810006c010), (154,0x3981900b605802bc15009003f810006c010)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x780948001e13ae000782f48001e009e000784ea8001e0b420007830b8001e05d2000780038005600aa001583158005607f20015800a80286029e0b74800ac185c002b0055000ac18ac002b03f9000ac1894002b0aaf000ac2af4002b05e9000ac0324002b0a39000ac1864002b0ab9000ac0054014301a10050c181c014306050050c179c01430c9b0050c2a0c01430aff0050c2a2401430b170050c2a5401430a9d0050c2a8c01430c970050c188c01430abf0050c044401430beb0050c171c014300070050c04a4014309d70050c013c014309d50050c028c014302f90050c088401430aa50050c2a7c01430a970050c2c6401430a8b0050c2c0401430a850050c2b4c014305d90050c1824014300a1005cc0dac0173099b005cc05340173057f005cc3184017305a3005cc0edc0173013703074028600aa00a1830b802860c5600a181fc80286019200a182f4802860c4a00a1855780286157a00a1830380286025200a184eb8028617a600a18313802860c1200a1842380286000e00a1800a80286147200a1805c802860c3200a1810080286157200a180d0802860c0a00a182f380286193600a185418028615fe00a1854480286162e00a1854a80286153a00a1855180286192e00a1831180286157e00a180888028617d600a182cc80286009e00a1817c80286044200a1855280286153e00a1854b80286163200a1854580286160200a185428028615a600a18051802860142015382fe8054e1702015381748054e00e20153863d8054e150e0153858a8054e15260153854d8054e1542015385568054e12ce015385778054e06e2015382278054e02b2015382bd8054e11720153862a8054e191a0153823f8054e0c3e015380998054e0366015380a88054e0b9a015381238054e0ab6015380838054e0a5e015380ba8054e0c52015380c88054e04b60b6280a8c2cdc176d00b98315802e6025200b98303802e60c4a00b982eb802e6055e00b982ae802e60abe00b98314802e612ee00b982978259a00ab0619002ac2abc00ab0ab9002ac005400ab01a1002ac181c00ab0605002ac179c00ab0c9b002ac2a0c00ab0aff002ac2a2400ab0b17002ac2a5400ab0a9d002ac2a8c00ab0c97002ac189400ab0623002ac2afc00ab0111002ac2fac00ab05c7002ac001c00ab0599002ac013c00ab05e9002ac0be400ab0221002ac2a9400ab0a9f002ac2a5c00ab0b19002ac2a2c00ab0b01002ac2a1400ab0ad3002ac028c00ab00a1002ac17f400ab0b81002ac0ba400ab0617002ac2af400ab0129002ac032400ab0071002ac2ab400ab05d9002ac175400ab01dd002ac0154017305a3005cc0eec017303b7005cc18240173060f005cc081401730137005cc1ff401730a81005cc0dac01730aef005cc0564017300c3005cc2f24017302a5005cc0aac017300b900a8c18a402a3061f00a8c173402a3051f00a8c24fc02a3047f00a8c12b402a304b904cb4030e047e00c385998030e032200c381258030e02ea0106802ac2abc00ab0ab9002ac028400ab05fd002ac077400ab0619002ac005400ab01a1002ac181c00ab0605002ac179c00ab0c9b002ac2a0c00ab0aff002ac2a2400ab0b17002ac2a5400ab0a9d002ac2a8c00ab0c97002ac189400ab0623002ac2afc00ab0111002ac2fac00ab0007002ac013c00ab05e9002ac0be400ab0221002ac2a9400ab0a9f002ac2a5c00ab0b19002ac2a2c00ab0b01002ac2a1400ab0ad3002ac028c00ab0b81002ac2af400ab0129002ac275c00ab09d5002ac185c00ab0ae7002ac01540187095b0061c0d840187036b0061c25dc01870acf0061c18240187099b0061c2a04018702050061c056c018700b90061c0544018700c300a9c16ac02a7012f00a9c318402a70385030a405460b8e015184418054611160151811780546047e0190809ac174c026b0553009ac118c0aa100c382ea8030e051200c380aa8030e053200c384428064201730619005cc182401730205005cc171c01730aaf005cc176c017305d7005cc0a94017302a9005cc18a401730627005cc24240173098b015c40156155e0055855c801560142005582fe8015603ba0055830c80156002a005580d0801560c0e00558302801560bce0055864d8015615060055857f8015615120055858b80156152a0055854e8015615460055864b801560c4a0055831180156157e005580888015617d6005580038015605d20055855e801560252005584eb801560bd2005580278015613aa0055830b8015605f20055811080156154a0055854f80156155a005582ed8015612ce00558577801560b86005582278015603f20055802a802e618c200b982d5802e607e200b98581802e6026a00b981af802e6133600b980a8802e60c1e00b980a9802e609ca00b982e8802e6017200c382328030e018601718152805c602ae0171848b818a2018705d50061c0a24018701550061c0a74018700c305e44055e0bae015781528055e0552015783148055e0c4e015784c58152a02ab05d500aac171c02ab028900aac0a74045d00b982fe802e60c4a00b9817c802e6044200b98552802e6153e00b98303802e60c0a00b982f3802e6193600b98541802e615fe00b98544802e6162e00b98581802e602a600b982bf802e6089e00b98094802e613ae00b982f4802e6009e00b984ea802e6017202d480a9c171c02a705c500a9c13b402a7062900a9c0a9402a70be300a9c0a74045d00b982c6802e60c4a00b9817c802e6044200b98552802e6153e00b98303802e60c0a00b982f3802e6193600b98541802e615fe00b98544802e6162e00b98581802e6109a00b98227802e60b8600b982ea802e60b8e00b98557802e6132200b98094802e6152a00b9854e802e6154600b9864b802e60c4600b9855f802e60bd200b98272802e60ba200b984a8802e60a8200b98190802e6096200b98234802e608fe00b9830f802e6055600b98144802e6052e00b9814e802e6146200b98117802e601720bc880a8c167c02a3091300a8c2e240049) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5582cc80156000e005584ec801560c360055830b8015615720055808880156019200558051801560bce005583028015605f20055811080156154a0055854f80156152e0055858c8015615160055858080156150a00558569801561936005585418015615fe0055854480156162e0055854a80156153a0055855180156192e0055831180156157e00558556801560bb6005582ec8015612ce005585778015606e2005584c280156070e005581c4801560702005584bf8015613060055821e80156160600558563801560c1e005584268015600320055802a802e6178600b98050802e60c4200b98641802e60a1a00b985bd802e6019a00b982eb802e60ae200b982bb802e60c4e00b984da802e60c5200b9830f802e6048600b982fe802e6038a00b9810e802e6025e0c6c8050c208c0143019b0050c07ec014300f90050c086c0195005583078015610460055855780156000e005584ec801560c360055830380156157a00558312801560252005584eb801560bd2005580278015613aa0055855c80156022200558064801560c0a005582f3801561936005585418015615fe0055854480156162e0055854a80156153a0055855180156192e0055831180156157e005582ed801560c560055851c80156019a005582af801560c42005580a4801560bae005585f58015601f20055810d83112002b05a1000ac0d84002b035f000ac2dd4002b0967000ac0e241335000783038001e155e0007855e8001e0c4a) (ReplayFast.packedGroup 1 0x156073e005582ce801560c4a005582f4801560c0e005580278015602520055855780156157a005584ea8015613ae0055800a801560c12))))
def a13 : List (Nat × Nat) := [(3,0x32016c0af048010006c010), (10,0x3c81dc0e405f02bc1520a7051024811c084), (42,0x1cc0be05b02bc1560a7048010006c010), (80,0x72e38183ac158071037013c09a04501e00b4054029), (97,0x70435885c41cc0d403f81b80d006702f01500a004f023009801c00b), (154,0x4001fa0fa07a033418a0bc), (168,0x3e01cc08003c81d80dc068033816008c026), (170,0x10007f03d01c40dc06c03401780a003e), (171,0x1d80dc05e02d812008103f81c406c010)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad854a802b6153a00ad8551802b6192e00ad85e1802b60b3200ad830b802b615ce00ad8556802b60bb200ad804c802b612b600ad8577802b606e200ad80af802b6120a00ad8055802b6046a00ad811f802b6017600ad80bd8064201570aaf0055c27640157061b0055c086c0157019b0055c171c015701290055c0444015706250055c188c01570abf0055c181c015706050055c179c01570c9b0055c2a0c01570aff0055c2a2401570b170055c2a5401570a9d0055c2a8c01570c970055c2f0c01570c130055c08b4015705d70055c0a94015702a90055c03dc015705c10055c18a4015706270055c262c0a49009982cf80266159e009980b6804da00ab084d002ac167c00ab0129002ac028c00ab05e7002ac17a400ab0605002ac181c00ab0625002ac0be400ab0221002ac2a9400ab0a9f002ac2a5c00ab0b19002ac2a2c00ab0b01002ac2a1400ab0ad3002ac326c00ab0a83002ac2bfc00ab0a89002ac2c5c00ab0a95002ac2a7400ab0aa3002ac325c00ab0623002ac2afc00ab0aad002ac2abc00ab05d9002ac15ec00ab036b002ac0d7c00ab0c55002ac259c00ab0609002ac02ac0141000582cc80016155e000580038001613b20005830d800160c0e0005855e800160c4a000580948001613ae000582f480016009e000584ea800160c2e0005855c80016022200058051800160bce000583028001605f20005811080016154a0005854f80016152e0005858c8001615160005858080016150a00058569800161936000585418001615fe0005854480016162e0005854a80016153a0005855180016192e0005831180016157e00058556800160bb20005800a800160c120005802a8001618c2000582d180016076e000581de800160c1e00058310800160292000584118001617d60005810d80016000a009984ad8026603f6009981b880266045a009982bd8026604660099811a8026618aa0099804b80266003200998419802ea000b0aaf0002c001c000b09d90002c186c000b06170002c17a4000b06070002c2af4000b004f0002c2754000b06250002c04a4000b09d70002c0154000b0c610002c0edc000b060f0002c0ef4000b06210002c086c000b06050002c179c000b0c9b0002c2a0c000b0aff0002c2a24000b0b170002c2a54000b0a9d0002c2a8c000b0c970002c188c000b0abf0002c0444000b0ab90002c2fac000b00150002c1824000b08230002c0524000b05a30002c1664000b0ae70002c028c000b02f90002c0884000b0aa50002c2a7c000b0a970002c2c64000b0a8b0002c2c04000b0a850002c2b4c000b05d90002c259c000b0acf0002c25cc000b036b0002c25dc000b099b0002c2a04000b00990002c175c000b04150002c104c000b0c130002c08cc000b02350002c0014015b0c450056c30ac015b05810056c0084015b00ad00a6c0c14029b061500a6c0c64029b03ed00a6c239c065500998557802661572009980038026613b20099830d802660c4a0099831180266157e00998088802660c0e00998302802660bce0099864d8026615060099857f8026615120099858b80266152a0099854e8026615460099864b8026602520099857380266159e009980b6802660c2e009982f480266157a009980278026613aa009984eb8026618c2009981db802660c1e009981de802660c420099810d8026617d600998304802661046009982d1802660bb20099809780266026e0099804c805360552014d807b805360c4e014d84848149a01330617004cc18540133090b004cc013c013300a3004cc179c013305e9004cc181401330607004cc1894013302f9004cc088401330aa5004cc2a7c01330a97004cc2c6401330a8b004cc2c0401330a85004cc2b4c01330a81004cc266c01330aaf004cc001c013309d9004cc186c01330abd004cc275401330129004cc275c01330c61004cc0edc0133060f004cc0ef401330621004cc086c01330c9b004cc2a0c01330aff004cc2a2401330b17004cc2a5401330a9d004cc2a8c01330c97004cc188c01330abf004cc044401330ab9004cc2fac01330609004cc208c01330149004cc168c01330071004cc032401330add004cc176401330c13004cc08cc01330241004cc001401330c45004cc008401330183004cc053401330305004cc232401330455004cc04ac013303ed004cc2b8c013305fd004cc238c013301d7004cc107c013309bb004cc164c013301e5030f400160c1200058411800160c4a0005817c8001604420005855280016153e0005854b80016163200058545800160c0e000582f3800161936000584198001610b20005804c80016012e00058182800160afa000580028053e0406014f82f88053e0c4e014f824f828ca029b057f00a6c1604029b002100a6c0b54029b03190182404de109a01378056804de04da013785a0830aa025f00c90097c17a4025f06250097c18ac025f0a3902ae401560c4a005582f4801560c0e005580278015602520055855780156157a005584ea8015613ae0055800a801560c12005580038015613b20055830d80156157200558088801560c0a005582f3801561936005585418015615fe0055854480156162e0055854a80156153a0055855180156192e005585738015605f20055811080156154a0055854f801560c460055855f801560bb2005582ce80156073e0055802a804be12b6012f84b9804be06d6012f84bb804be159e012f84cd804be02da012f81bf804be070a012f8307804be1606012f8411804be109a012f810a804be0172012f85f5804be01f2012f8615804be046a012f85a0804be1826012f82e8804be04da012f82eb804be0ac2062a805cc189401730623005cc2afc01730111005cc181c01730605005cc179c01730c9b005cc2a0c01730aff005cc2a2401730b17005cc2a5401730a9d005cc2a8c01730c97005cc04a401730ae7005cc2b3c0173061b005cc183c01730215005cc03240173004f005cc2abc017305db005cc188401730c83005cc143c0173050b005cc140409f5) (ReplayFast.packedGroup 3 0x5fd0055c077401570b810055c16ac015700c90055c01c401570aad0055c1764015700ad0055c208c015706090055c2414015703610055c02ac01770aef005dc08c40177029d005dc08d40177023f005dc057c01770191005dc05ac0177017b005dc041c017700bd005dc00e40177024b005dc016c0177010b0142402b6009e00ad8051802b60bce00ad82f4802b60c0a00ad8303802b60c4a00ad817c802b6044200ad8552802b6153e00ad854b802b6163200ad8545802b6160200ad8542802b615a600ad8540802b6155e00ad84ec802b60c3600ad810d802b6109a00ad82cf802b6157200ad80cd802b6025200ad8088802b60c4600ad855f802b6193600ad8541802b615fe00ad8544802b6162e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaaf0055c2ae4015700070055c27640157061b0055c326c01570a830055c2bfc01570a890055c2c5c015706170055c0014015703f10055c2c0c015701290055c0444015706230055c2afc01570a950055c2a7401570aa30055c325c015703f90055c18ac01570bc30055c015401570a810055c086c0157084d0055c167c0157019b0055c0fdc0157) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa30055c179c015705e90055c1814015706070055c1894015702f90055c088401570aa50055c2a7c01570a970055c2c6401570a8b0055c2c0401570a850055c2b4c0157) (ReplayFast.packedGroup 0 0x55c013c0157))))))
def a14 : List (Nat × Nat) := [(2,0x5f02d815e0a7048010006c010), (42,0xb6057829c12008703881b809e04d01d80d805a010), (76,0x75639683a80fe06e036013c09a04501d80c005a024), (85,0x16c0af05382400e204001b00c005a010), (92,0x7703a81d00cf06602d81600ac04801c006c010), (151,0x2000f6077033c17c0b604801f806c010)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5580888015615de005584b3801561786005580648015600e20055817c80156155e005582ec801560b8a005582758015609ce00558307801560c52005584268015604ca00558538801560532005581508015618020055813a80156020e005580be8015602f2005580ae80642007b0621001ec04a4007b0607001ec1894007b05d7001ec142c007b050d001ec1364007b04cf001ec189c007b0967001ec0a8c007b04e70314400e6155e0039855c800e60c2e00398002800e607ee003982fe800e607f200398315800e603ba00398094800e6022200398312800e60c460039855f800e60c0e00398302800e60bce0039864d800e615060039857f800e615120039858b800e6152a0039854e800e615460039864b800e617860039817c800e6044200398552800e6153e003981f8800e61606003981d3800e60746003982d5800e6000e003984ec800e60c3600398573800e6014600398027800e60bd20039854b800e6163200398545800e6160200398542800e615a6003982e3800e60072003d8588800f61226003d802a800f60c12003d801e802ae12b600ab81b5802ae12ee00ab8567802ae133600ab8540802ae041e00ab8136802ae015600bb827f802ee013600bb82eb802ee055600bb8154802ee0c3e00bb8313802ee121200bb84c5828720137019b004dc055401370289004dc026c0177029d0039402ae0c4a00ab817c802ae044200ab8552802ae153e00ab8303802ae0c0a00ab82f3802ae193600ab8541802ae15fe00ab8544802ae162e00ab8581802ae0c4600ab855f802ae022200ab854a802ae153a00ab8551802ae192e00ab8094802ae15ce00ab8567802ae04da00ab8557802ae13b200ab830d802ae041e00ab854b802ae163200ab8588802ae033600ab82fe802ae03ba00ab85e1802ae009e00ab82f4802ae151600ab8580802ae150a00ab8569802ae014600ab85c0802ae019200ab8038802ae072e00ab81cc802ae05ae00ab82fb802ae009600ab808d802ae015600bb80aa802ee01360bba8055c23ec015708ed0055c175c015702a90055c272c0c4d003d8557800f61572003d8003800f613b2003d830d800f6000a003d82d5800f60746003d81d3800f60c2e003d81fb800f60bfa003d81fc800f60c56003d8312800f605f2003d8110800f6154a003d854f800f60c0e003d8302800f60bce003d864d800f61506003d857f800f61512003d858b800f607e2003d8581800f60072003d854b800f61632003d8588800f61226003d802a800f60c12003d80cd800f60b32003d855e800f60252003d84eb800f60146003d8027800f60bd2003d8545800f61602003d8542800f615a6003d854a800f6153a003d8551800f6192e003d8311800f6157e003d8556800f60bb2003d84b3800f606e2003d80fd800f60af6003d844f800f6116e003d8459800f618aa003d801e802ae054a00ab8155802ae0c5200ab830f802ae09de00ab81cb802ae02ae00ab825783172007b05fd001ec0144007b0129001ec181c007b0605001ec179c007b0c9b001ec2a0c007b0aff001ec2a24007b0b17001ec2a54007b0a9d001ec2a8c007b0c97001ec1894007b0623001ec2afc007b0aad001ec0444007b0aef001ec259c007b0617001ec0be4007b0221001ec2a94007b0a9f001ec2a5c007b0b19001ec2c44007b0913001ec2abc007b0ab9001ec18ac007b01dd001ec2f0c007b004f001ec17a4007b0a8b001ec2c04007b0a85001ec2b4c007b00a3001ec2e04007b0abd001ec01c4007b00c9001ec2b74007b00ab001ec1714007b0399001ec23b4007b08f9001ec02b4007b0289001ec0a44007b005b001ec017c007b003d005dc164c0177030f02f8402b60b8600ad82e8802b604de00ad8272802b608a60ae28055c0144015705c70055c0774015701550055c08bc0157026f0055c08c4015700c30055c041c01570865002d401560c0e00558302801560bce0055864d8015615060055857f801560c4a0055817c8015604420055855280156153e0055854b8015616320055858880156025200558027801560bd2005581b08015606be0055846e8015612ce005584cd80156185e005581cc8015605ae005582e28015609de005582fb801560c5200558427801560396005581528015604ca0055813a8015605420a68801cc2abc00730007001cc27640073061b001cc2ae40073019b001cc171c00730617001cc0014007303f7001cc17f4007303f9001cc18ac007301dd001cc04a400730111001cc189400730623001cc2afc00730607001cc1814007305e7001cc326c00730a83001cc2bfc00730a89001cc2c5c00730a95001cc2a7400730aa3001cc325c00730bc3001cc013c007305e9001cc0be400730221001cc2a9400730a9f001cc2a5c00730b19001cc2a2c00730b01001cc2a1400730ad3001cc028c00730b81001cc0fc400730b03001cc16ac00730599001cc032400730071001cc2ab40073084d001cc086c00730055001cc2a04007300ab001cc03e400730609001cc241400730361001cc2bbc0073015f001cc02b400730039005dc0644017700bd005dc17340177087b005dc02ec045d00bd814c802f6166a00bd811480a1a00730aaf001cc2ae400730129001cc181c00730605001cc179c00730c9b001cc2a0c00730aff001cc2a2400730b17001cc2a5400730a9d001cc2a8c00730c97001cc189400730623001cc2afc00730aad001cc044400730aef001cc057c00730617001cc2414007309d9001cc186c0073019b001cc171c0073062b001cc077400730bc3001cc2b9c007307fb001cc2b04007300c9001cc01c4007302f9001cc17640073016b001cc05e4007300b7001cc041c00730039005ec092c017b051f005ec02ec017b022f005ec0a1c017b0c6d005ec1704017b01f7005ec2c94017b0627005ec305c017b05b50293402ee0bae00bb8154802ee01ee00bb8313802ee09ba05268056c066c015b029d0056c08fc015b01910056c05ac015b01070056c092c015b02870056c08a41665) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xaff0055c2a2401570b170055c2a5401570a9d0055c2a8c01570c970055c2f0c015705e90055c0be4015702210055c2a9401570a9f0055c2a5c01570b190055c2a2c01570b010055c2a1401570ad30055c028c01570b810055c0fc401570b030055c0e9c015705ab0055c27640157061b0055c01c401570add0055c2ab4015709670055c2bbc015700550055c143c0157050d0055c02b401570b7b0055c1704015704db0055c15c4015702890055c189c015706090055c18a40157029f0055c211c01570243012a40156025200558303801560c0a005582f3801561936005585418015615fe0055854480156162e0055854a80156153a0055855180156192e00558312801560c460055855f80156155a) (ReplayFast.packedGroup 2 0x15706070055c2abc01570abd0055c1894015701290055c275c015700070055c0014015703a30055c185c015703f90055c18ac015700390055c0324015705db0055c013c015706210055c320c0157003d0055c2ae4015703f70055c17f4015701dd0055c0444015706230055c2afc015706050055c179c01570c9b0055c2a0c0157))))
def a15 : List (Nat × Nat) := [(28,0x5b02bc14e090038810006c010), (30,0x3b81a00c905b02c012008103f81c006c010), (42,0x3c41da0e605b024010007f02f013c09a03e01d80d802000e), (77,0x1d58e060fe04001fc0f407103701b00c805e027813407c029), (85,0x7302d815e0a7048010006c010)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88100c8400e60b8e00398107800e6173a0039811b800e6057e00398105808b200330625000cc181c00330129000cc18ac00330a49000cc17a4003300c9000cc28e40033012f000cc157c0033052f000cc14c400330967000cc146c1261000781fa828fa000b06170002c2abc000b0abd0002c2ae4000b01290002c0444000b00c90002c013c000b06070002c1814000b05e70002c326c000b0a830002c2bfc000b0a890002c2c5c000b0a950002c2a74000b0aa30002c325c000b06250002c188c000b0abf0002c17a4000b05a10002c2754000b09d70002c001c000b09d90002c186c000b0005000cc00640073062b001cc28e4007303f9001cc2f4c007303ab001cc288c00730627001cc1674007305a3001cc0eec007303b7001cc0ef400730609001cc183c00730621001cc052400730203001cc086c00730823001cc2fac007300cb001cc216c0073084d001cc18a400730a3f030a40066000e0019830b80066155e0019855e80066025200198027800660c0e001982f4800660c4a001982ed800660baa0019801c800660032005582eb80156054a005581558015605520055807b801560c520055830f801560c4e0055848b8015609060055848480156131600558295801560a4a0055850e801560b9a005582218015612ce0055828f80156097200558646801561302005584be8154a00330039000cc04a400330111000cc189400330623000cc2afc00330607000cc1814003305e7000cc326c00330a83000cc2bfc00330a89000cc2c5c00330a95000cc2a7400330aa3000cc325c00330aaf000cc2ae400330bc3000cc175400330005000cc001c003309d9000cc186c00330abd000cc275c003305e9000cc013c003309d5000cc168400330617000cc2b9c003302f9000cc088400330aa5000cc2a7c00330055000cc256c00330acf000cc05b40033020f000cc006400b70a23002dc297400b703ad002dc16ac00b703f7002dc2c0c00b7059d002dc17f400b7026d002dc077400b70b3b014440066155e001980038006613b20019830d80066007200198312800660c460019855f80066022200198303800660c0a001982f3800661936001985418006615fe0019854480066162e0019854a80066153a0019855180066192e001980948006615ce0019802a8006612b60019856780066041e0019855c800660336001982e38006617860019800280066157a001984eb800660bd2001980278006613aa001982d0800660c2e001980518006605f20019811080066154a0019854f80066152e0019858c8006615160019858080066150a00198569800660bb2001982d1800660766001981dd80066076e0019811580066075600198304800660c1e0019811a800660b3a0019841180066190e0019804c800660032005b830a8016e070a0ac6802ac00e400ab0129002ac044400ab0625002ac188c00ab0abf002ac181c00ab0605002ac179c00ab0c9b002ac2a0c00ab0aff002ac2a2400ab0b17002ac2a5400ab0a9d002ac2a8c00ab0c97002ac2abc00ab0ab9002ac2f0c00ab0005002ac001c00ab09d9002ac186c00ab0abd002ac275c00ab05e9002ac013c00ab09d5002ac168400ab0617002ac0be400ab0221002ac2a9400ab0a9f002ac2ab400ab05d9002ac259c00ab0055002dc0ecc00b703bb002dc0edc00b703ab002dc182400b7060f002dc167400b70387002dc028400b7084d058140156025200558303801560c0a005582f3801561936005585418015615fe0055854480156162e0055854a80156153a0055855180156192e00558312801560c460055855f80156155a005580888015615de005584b380156155e005580038015613b20055830d8015615720055801c801560336005582e38015617860055800280156157a005584eb801560bd2005580278015613aa005582d0801560c2e005580518015605f20055811080156154a0055854f80156152e0055858c8015615160055858080156150a005585698015614460055852e80156075a005581fb801561606005582ce801560712005581c0801560bfa00558563801560c1e005585c08015603ba005580b78015600320055802880156043600558590801561646005581178015610fa0190801cc04a400730111001cc189400730623001cc2afc00730607001cc1814007305e7001cc326c00730a83001cc2bfc00730a89001cc2c5c00730a95001cc2a7400730aa3001cc325c00730aaf001cc2ae400730bc3001cc001400730007001cc27640073061b001cc2af4007309d7001cc17a40073004f001cc2754007305a1001cc185c00730ae7001cc0324007300a3001cc0be400730221001cc2a9400730a9f001cc2a5c00730b19001cc2a2c00730b01001cc2a1400730ad3001cc176c00730621001cc320c007303bd001cc00f400730a23001cc2974007303ad001cc16ac007303f7001cc2c0c0073059d001cc17f400730b81001cc077400730039002ac259c00ab0055002dc0e2400b70381002dc143c00b7099b002dc2b1c00b7060f002dc112c00b7057b002dc05bc00b70019002dc014400b709bd002dc2c7c00b70589002d400e60baa003984ad800e6012200398267800e6159e003982e6800e60a1e003980b6800e604da00398143800e60b8a0b3a8002c2abc000b00070002c2764000b06070002c2af4000b06250002c04a4000b09d70002c185c000b0ab90002c0444000b06050002c179c000b0c9b0002c2a0c000b0aff0002c2a24000b0b170002c2a54000b0a9d0002c2a8c000b0c970002c2b9c000b00c90002c013c000b02f90002c0884000b0aa50002c2a7c000b06230002c2afc000b05db0002c0014007305ab001cc0fdc007303f9001cc0e8c007303f1001cc17f40073062b001cc2c0c00730bc3001cc0774007300390055c188401570c830055c00f4015700ab0056c256c015b09730056c2b3c015b00b90056c143c015b050b0056c09b4015b04f50056c1714015b05750056c0a24015b06290056c189c015b02a10056c21441815) (ReplayFast.packedGroup 4 0xab9001cc171c00730149001cc044400730a95001cc2a7400730aa3001cc325c00730623001cc2afc00730005001cc184400730b83001cc013c007300a3001cc2a5c00730b19001cc2a2c00730b01001cc2a1400730ad3001cc2f1400730ae7001cc01c4007305d9001cc00e400ab0bed002ac2b3c00ab0bd5002ac16fc00ab052f002ac158c00ab05cd002ac148400ab00b7002ac05ac00ab01d7002ac01540143022d0050c271c014305c50050c086c0143061f0050c154c0143054f0050c2c44014308fb0050c12bc1469005b83138016e0c56005b830b8016e155e005b855e8016e0aca005b800c8016e07f6005b82fe8016e0b56005b83128016e05f2005b81108016e154a005b854f8016e0c0e005b83028016e0bce005b864d8016e1506005b857f8016e1512005b858b8016e0bd2005b80648016e1472005b80948016e1492005b80038016e1606005b84ec8016e0c36005b855c8016e0b8e005b80a48016e0222005b854a8016e153a005b85518016e192e005b83118016e157e005b80028016e0c22005b85c18016e009e005b80518016e152e005b858c8016e1516005b85808016e150a005b85698016e178a005b85738016e00e2005b82ec8016e0b46005b82068016e0072005b85f68016e159e005b85ea8016e0b7e005b82978016e0ac6005b82e68016e0a42005b805b8016e127e005b80b58016e03ae005b802a8016e138e005b830f8016e090604c2802ac08dc00ab023f002ac034400ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x62b001cc185c00730aaf001cc2af400730565001cc0064007303fb001cc17f4007305ab001cc1894007302f9001cc088400730aa5001cc2a7c00730607001cc1814007305e7001cc326c00730a83001cc2bfc00730a89001cc2c5c007305e9001cc032400730a39001cc04a400730a49001cc001c00730b03001cc245c007305d3001cc186c0073) (ReplayFast.packedGroup 0 0x1cc189c0073))))
def a16 : List (Nat × Nat) := [(2,0x16c0af048010006c010), (3,0x3fc1fa0ee06f030417607e), (12,0x10007e833c17c0b604801f806c010), (28,0x7e83e01980b605802400fc07102000d8060010), (45,0x3f41f00c905b02c412007e038810006c010)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1290033c2b9c00cf0acf0033c224c00cf005f0033c041c00cf05cf0033c2abc00cf0ab90033c05b400cf05c70033c13fc00cf01490033c001400cf06110033c2e0c00cf004f0033c028c00cf05e90033c088400cf0aa50033c2a7c00cf0a970033c2c6400cf0a8b0033c2c0400cf0a850033c2b4c00cf0bc50033c185c00cf02730033c061c00cf08330033c216c00cf05810033c299c00cf0b110033c277400cf01910033c182400cf08630033c080c04a9005f80e08017e04ce027a802dc0a0c00b70aaf002dc2ae400b70625002dc188c00b70abf002dc044400b70607002dc181400b705e7002dc326c00b70a83002dc2bfc00b70a89002dc2c5c00b70a95002dc2a7400b70aa3002dc325c00b70129002dc2b9c00b70acf002dc05b400b70629002dc2af400b7062b002dc292400b70005002dc184400b70b83002dc185c00b70071002dc032400b70add002dc0be400b705e9002dc174400b70b3d002dc02c400b70615002dc0fd400b7053d002dc2f4c00b70ae3002dc189c00b701c1002dc224c04f5005585578015613b20055830d8015600420055831480156042e0055855c801560b8e005580a4801560c5600558002801560c220055809480156022200558303801560c0a005582f3801561936005585418015615fe0055854480156162e0055854a80156153a005585518015600e2005580648015615ba0055864b801560c4a0055831180156157e005585568015605f2005582ec8015612b6005585778015600aa005b83138016e055e005b84498016e057e005b81418016e00b6005f82e88017e0a72005f813d8017e03820ae2802dc016c00bf05ab002fc2abc00bf05d9002fc276400bf061b002fc008400bf0629002fc085c00bf0005002fc184400bf0ab9002fc171c00bf0149002fc181c00bf0605002fc179c00bf0c9b002fc2a0c00bf0aff002fc2a2400bf0b17002fc2a5400bf0a9d002fc2a8c00bf0c97002fc189400bf0623002fc2afc00bf0129002fc2ab400bf0111002fc256c00bf0aef002fc015400bf0627002fc0abc00bf02bf002fc097c00bf05c3002fc2f5400bf0893002fc2af400bf062b002fc292400bf05e9002fc032400bf0a39002fc2e0c00bf0617002fc156c00bf055f002fc173400bf056b002fc095400bf061f002fc20cc14e5005b85578016e0bb2005b84ec8016e0c36005b80108016e0c52005b810b8016e000a005b83088016e1572005b82e38016e0292005b83038016e0c0a005b82f38016e1936005b85418016e15fe005b85448016e162e005b854a8016e153a005b85518016e192e005b83128016e0c46005b855f8016e0252005b85568016e0222005b84ad8016e15de005b802a8016e0c4e005b81578016e057e005b812f8016e046e005b82e18016e17aa005b84498016e157a005b83158016e1492005b82f48016e0192005b851c8016e1706005b80278016e0146005b817c8016e0442005b85528016e153e005b854b8016e1632005b85458016e1602005b85428016e15a6005b85e28016e0c2e005b85fb8016e0072005b843f8016e0c2a005b812a8016e07ea005b829d8016e1066005b82af8016e14e6005b82b58187a00ab0aaf002ac276400ab061b002ac008400ab0629002ac085c00ab0ab9002ac171c00ab0149002ac189400ab0607002ac2af400ab0129002ac18ac00ab0a49002ac17a400ab00c9002ac28e400ab0111002ac181400ab05e7002ac326c00ab0a83002ac2bfc00ab0a89002ac2c5c00ab0a95002ac2a7400ab0aa3002ac325c00ab0623002ac2afc00ab0005002ac184400ab0b83002ac013c00ab00a3002ac0be400ab0221002ac2a9400ab0a9f002ac2a5c00ab0b19002ac2a2c00ab0b01002ac2a1400ab0ad3002ac2f1400ab0617002ac159c00ab0bd3002ac16ac00ab03fb002ac0fd400ab05fd002ac2c0c00ab0851002ac00e400ab00dd002ac08dc00ab022b002ac0acc00ab061f002ac126c00ab0483002ac293c00ab0997002ac294c00ab0c37002ac130c00ab05b9002ac17dc00ab05f1002ac164c00ab0819053f400e601a600398068800e6015e003980478315200430aaf0010c27640043061b0010c1894004306070010c2af4004301290010c18ac00430a490010c17a4004300c90010c28e40043004f0010c028c00430ab90010c179c004306050010c0be4004302210010c2a9400430a9f0010c2a5c00430b190010c2a2c00430b010010c2a1400430ad30010c0014004306110010c2f14004306170010c01c400430c9b0010c2a0c00430aff0010c2a2400430b170010c2a5400430a9d0010c2a8c00430aa90010c174c004309170010c1594004300070010c2c0c004300190010c16ac004303fb0010c17f4004300390010c173c004309090010c262c004309cb0010c1454004305570010c145c004309670010c27b4004305530010c2be4004309310010c2914004304ef0010c076c004304ab0010c187c0043060f0010c17dc004300eb0010c02940043084d0010c012c00430021002ac019c00ab0b91002f400e6155e0039855e800e60c2e00398315800e60aca0039800c800e60b5600398312800e605f200398110800e6154a0039854f800e60c0e00398302800e60bce0039864d800e615060039857f800e615120039858b800e60bd200398064800e6147200398094800e6149200398003800e616060039848b800e613b20039830d800e602220039854a800e6153a00398551800e6192e00398311800e6157e0039855c800e6000a00398308800e6170600398027800e601460039854b800e6163200398545800e6160200398542800e615a6003985e2800e615ce0039802d800e60072005580788015601d600558304801561622005584828015611ba005585fe8015614ee0055802a8028612ce00a185678028609ae00a180b680286041e00a181be802860b3200a184bb80286019e00a182b1802860ba20b42802ac237400ab0565002ac245c00ab05d3002ac14bc00ab04ef002ac153c00ab09dd002ac0c8c1469) (ReplayFast.packedGroup 3 0xc97002dc188c00b70abf002dc176400b702bf002dc08f400b7023f002dc097c00b70283002dc016c014300670050c189c014305670050c14540ac5008f85578023e13b2008f830d8023e0c4a008f855e8023e0bd2008f80648023e1472008f830b8023e05f2008f81108023e154a008f854f8023e152e008f858c8023e1516008f83038023e0bce008f864d8023e0b72008f80e58023e038a008f81828023e0c3e008f82b58023e0906008f81a78131200cf00c90033c181c00cf06050033c179c00cf0c9b0033c2a0c00cf0aff0033c2a2400cf0b170033c2a5400cf0a9d0033c2a8c00cf00710033c189400cf02f90033c186c00cf06290033c085c00cf06230033c2afc00cf01110033c325c00cf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x607002dc015400b70967002dc18ac00b70021002dc18a400b7008f002dc2abc00b709d9002dc186c00b70217002dc2ae400b705c7002dc052400b70abd002dc292400b705e9002dc032400b70a39002dc001400b70611002dc185c00b70605002dc179c00b70c9b002dc2a0c00b70aff002dc2a2400b70b17002dc2a5400b70a9d002dc2a8c00b7) (ReplayFast.packedGroup 0 0xb70129002dc189400b7))))
def a17 : List (Nat × Nat) := [(16,0xfd06482d812007e038810006c010), (28,0x155025c0ae037019c07c03b01800bc01c004), (42,0x1d60c905b02400fc07102000d8060010), (45,0x1920b604802000fc07102000d8060010), (47,0x17c07e02000fa07403601ac0b604d), (51,0xbe05e029c14c07e03a81980b604802000f207102e010006c010), (71,0xff06482d812007d02e810006c010)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51855f80146157200518002801460c22005185c1801460032005182af801460c52005182e88014611260051842d8014604320baa8025c182400970aaf0025c0084009706190025c2644009702e90025c2ae4009705c70025c05240097062b0025c0444009706070025c1814009705e70025c326c00970a830025c2bfc00970a890025c2c5c00970a950025c2a7400970aa30025c325c009701290025c1894009706230025c2afc009700050025c184400970b830025c013c009700a30025c17a4009702f90025c088400970aa50025c2a7c00970a970025c2c6400970a8b0025c2c0400970a850025c2b4c00970bc50025c185c009700c90025c01c40097004b0028c23cc00a308dd0028c183c00a300eb0028c014400b70bc9002dc08dc00b70241002dc015400b70999002dc108c00b7061f002dc164c00b70c77002dc06cc134d005582d58015607ea0055806980156014a0b028028c001400a306110028c03ac00a306170028c2abc00a30abd0028c2ae400a300c90028c189400a302f90028c088400a30aa50028c2a7c00a306070028c181400a305e70028c326c00a30a830028c2bfc00a30a890028c2c5c00a305e90028c188c00a305d90028c175c00a302b70028c108400a3041d0028c187c00a303fb0028c0fd400a305930028c0d3c00a309db0028c17f400a30b030028c17dc00a305f10028c20641735004b83048012e0042004b830c8012e0402004b82e78012e155e004b81748012e0b8e004b83128012e0c0e004b855e8012e0252004b83158012e1492004b82f48012e0192004b851c8012e000a004b83088012e0c2e004b80888012e0c0a004b82f38012e1936004b85418012e15fe004b85448012e162e004b854a8012e153a004b85518012e192e004b85738012e00e2004b817c8012e0442004b85528012e153e004b83118012e157e004b802a8012e12b6004b85df8012e159e004b82be8012e00a2004b82eb8012e055e004b815b8012e0c52004b830f8012e122e004b80038012e0032004b84ed8012e08fe004b82568012e083a004b85818012e0b56004b81fd8012e0be2004b84cb8012e0b26004b81a78012e0162004b82fe8012e1092004b80dc8012e0946004b82fb8012e016e004b80258016e1032005b81388016e007e005b808c8043200a306090028c181c00a301290028c001400a305c70028c008400a305cf0028c186400a302010028c015400a30bbf0028c15f400a306250028c188c00a30abf0028c044400a306050028c179c00a30c9b0028c2a0c00a30aff0028c2a2400a30b170028c2a5400a30a9d0028c2a8c00a30c970028c2b9c00a3095b0028c2b3c00a30aaf0028c0ba400a30ab90028c052400a30abd0028c18ac00a30a490028c17a400a300c90028c28e400a3004f0028c028c00a302f90028c088400a30aa50028c2a7c00a30a970028c2c6400a30a8b0028c2c0400a30a850028c2b4c00a306110028c2f1400a306170028c01c400a3005b0028c18a400a309170028c159400a300070028c006400a3041d0028c2c0c00a305ab0028c0fec00a305930028c02c400a305fd0028c019c00a302d30028c15ec00a3089f0028c315400a3038b0028c0144011f0b730047c03ac011f0b110047c13e40731006782c98019e009e006780518019e155e0067855c8019e0bce006782f48019e0c0a006783038019e0c4a0067817c8019e0442006785528019e153e0067854b8019e1632006785458019e1602006785428019e15a6006780028019e0c22006785e28019e0c2e006780648019e00e20067863d8019e150e0067858a8019e15260067854d8019e1542006781a48019e06a2006782fb8019e0c3e006780998019e0096006780d9828f200b7057d002dc186400b70201002dc2abc00b702e9002dc2ae400b705c7002dc052400b70111002dc181c00b70605002dc179c00b70c9b002dc2a0c00b70aff002dc2a2400b70b17002dc2a5400b70a9d002dc2a8c00b70c97002dc04a400b70625002dc188c00b70abf002dc001400b70611002dc2e0c00b70617002dc2af400b700c9002dc028c00b7004f002dc17a400b702f9002dc088400b70aa5002dc2a7c00b70a97002dc2c6400b70a8b002dc2c0400b70a85002dc2b4c00b7020d002dc08bc00b7023b002dc097c00b70bb1002dc17c400b70059002dc2a0400b7015b002dc059400b701b3002dc187c00b7056b04ed4015609c6005581ba8015606fa005582cc801561166036e8010c2abc00430ab90010c171c004301490010c18ac004301110010c181c004306050010c179c00430c9b0010c2a0c00430aff0010c2a2400430b170010c2a5400430a9d0010c2a8c00430c970010c04a4004306250010c188c00430abf0010c0014004306110010c2e0c004306170010c0324004300710010c0be4004302210010c2a9400430a9f0010c2a5c00430b190010c27640043061b0010c008400ab0629002ac023c00ab0055002dc168c00b700f1002dc03ac00b70609002dc2c4400b70905002dc237400b70913002dc016c00cf00a10033c02ac00cf06150033c0fd400cf0a5f0033c108c00cf061f0033c164c00cf0c770033c270400cf0a430033c07cc00cf01f50033c097400cf02810033c2f5400cf05c30033402ae112600ab810b802ae0b8e00ab8428802ae04e600ab8141802ae045e00ab85ea802ae0b8600ab80b6802ae04d200ab805882d1a014306170050c1824014309050050c0014014306070050c2abc014305db0050c189c014305670050c1374014303750050c0df4014304490050c0b24014305990050c149c0143051501b74016e0c12005b83038016e0bae005b81578016e0566005b83138016e0c3e005b826e8016e0936005b81ba8016e06fa005b82938016e0592005b82cc8016e0a2a036e802ac008400ab0629002ac18ac00ab0617002ac04a400ab0607002ac189400ab0055002dc259c00b7005b0050c175c014302af0050c0acc014306270050c187c014309090050c134c014305150050c126c0a4d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6110028c2e0c00a30abd0028c016c00a3005105e44016e0bae005b81578016e003206288028c0a0c00a3025f0028c008400a306190028c080400a305cf0028c189400a306070028c2abc00a30abd0028c04a400a3062b0028c292400a305e90028c032400a30a390028c185c00a30051002dc159400b7056b002dc18a400b7061f002dc224c00b7085b002dc06cc00b709c5002dc2edc00b705d1002dc17340ab500518010801460c3200518100801460c4a0051830380146155e0051855e80146025200518315801461492005182f48014601920051851c80146022200518302801460bce0051864d8014615060051857f8014615120051858b80146152a0051854e8014615460051864b801460c46) (ReplayFast.packedGroup 2 0xa300210028c186400a30aaf0028c2ae400a305c70028c052400a301110028c181c00a306050028c179c00a30c9b0028c2a0c00a30aff0028c2a2400a30b170028c2a5400a30a9d0028c2a8c00a30c970028c04a400a306250028c188c00a30abf0028c001400a3))))
def a18 : List (Nat × Nat) := [(16,0x6482d812007e038810006c010), (37,0x2e016c0b004801f80f207102000d8050010), (40,0x2f816c09003f01e40e204001b00c005a010), (42,0x33018dc25c0ff06082fc15c06e01800bc05a00e), (45,0x19e0be05b024010207e03c81c406c010), (85,0x1d58e060fc07202000fa07903881b80b8050027813407602f)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbbd0004c0324001305db0004c013c00130c830004c00fc0013060f0004c208c001300050004c1844001300e50004c2764001306190004c17a400130a390004c2afc00130ab90004c2e0c001300a30004c0be4001302210004c2a9400130a9f0004c2a5c00130b190004c2a2c00130b010004c2a1400130ad30004c2f1400130aad0004c1704001300090029c189c00a704df0029c211c00a7095b0029c25bc00a70acf0029c157400a705630029c02a400a705ab0029c0fd400a700550029c174400a70b030029c038c00a7011f0029c043400a7084d0029c2e9c00a700c10029c202400a70085062a400260b82000984118002601ca0009852480026152a0009854e8002615460009864b8002605f20009811080026154a0009854f8002617a600098266800260b56000981fa8002600aa00098577800261606000980708002601c60009808f80026010e0009805280026109a000980608002616fe000985d38002600120053864c8014e10120c54801fc0f14007f04f70286400860c4a0021830380086155e0021855e80086025200218315800861492002182f48008601920021851c80086022200218302800860bce0021864d8008615060021857f8008615120021858b80086152a0021854e8008615460021864b800860c460021855f80086157200218002800860c22002185c180086009e002180518008605f20021811080086154a0021854f80086152e0021858c8008615160021858080086150a0021856980086178a0021830b8008615ce002180388008615ba0021863d80086150e0021858a8008615260021854d800861542002182ed800860b8e002180a4800860042003f830c800fe05d2003f801f8014e0c4e005384848014e0ace005385e98014e0b56005381fd8014e07ea005382fe8014e1606005380478014e1622005380338014e1226005383048014e01e2005381028014e00960053811b8014e139e005381168014e0b8a0053810f8014e0c52005384c58014e1356005382a98014e0b72005382548014e095a005382e88014e0a5e005385718014e0266005385678014e02e60053802982cb2011f06250047c0be4011f02210047c2a94011f0a9f0047c181c011f06050047c179c011f0c9b0047c2a0c011f0aff0047c2a24011f0b170047c185c011f062b0047c0324011f05e90047c2abc011f0abd0047c04a4011f0a490047c00fc011f06270047c2f4c011f03f50047c2c0c011f05ab0047c159c011f00210047c0ba4011f06190047c2ae4011f05c70047c0524011f0a390047c0444011f0a950047c2a74011f0aa30047c325c011f06230047c2afc011f00050047c1844011f0b830047c013c011f00a30047c2a5c011f0b190047c2a2c011f0b010047c2a14011f0ad30047c2f14011f0aad0047c03ac011f00a50047c2134011f00550047c038c011f011f0047c023c014302370050c08b4014309df0050c07e40143082d0050c2bbc014301130050c1454014305d102b14023e0ace008f80888023e0c0e008f83028023e0bce008f864d8023e1506008f857f8023e1512008f858b8023e152a008f854e8023e1546008f864b8023e0252008f85738023e0c4a008f83118023e157e008f85578023e0bb6008f81088023e0432008f85678023e0c52008f82978023e122e008f84c5804d200cf0b110033c244c00cf03c10033c237400cf005b0033c30bc00cf09dd0033c2e1400cf045f0033c116400cf0b930033c13c400cf0b8b0033c0e2c00cf08c5023e4016e11ba005b82308016e1712005b822d8016e16f2005b823e8016e116a005b845c8294200970b9d0025c00e417d9003f830b800fe007e004b83048012e120a004a801fc0084007f0619001fc0804007f05cf001fc2abc007f02e9001fc18ac007f0005001fc1844007f0617001fc2af4007f0ab9001fc211c007f00f1001fc00fc00b7005b0033c273c00cf025f0033c014400cf05650033c15ac00cf06290033c187c00cf01b305b1401460c4a0051830380146025200518315801461492005182f48014601920051851c801460032005182ae801460c52005182e680952007f0005001fc1844007f00f1001fc1894007f0aaf001fc2af4007f05e9001fc0324007f0a39001fc0444007f0607001fc1814007f05e7001fc326c007f0a83001fc2bfc007f0a89001fc2c5c007f0a95001fc2a74007f0aa3001fc325c007f0129001fc188c007f0abf001fc2ae4007f0b83001fc013c007f00a3001fc0be4007f0221001fc2a94007f0a9f001fc2a5c007f0b19001fc2a2c007f0b01001fc2a14007f0ad3001fc2f14007f0617001fc16ac007f03f5001fc102c007f0b03001fc00fc00a30b9d0028c00e417d9003f8002800fe0c22003f8078800fe108e003f82cd800fe0402003f8557800fe1572003f82e3800fe0292003f8088800fe0c0e003f8302800fe0bce003f864d800fe1506003f857f800fe1512003f858b800fe152a003f854e800fe1546003f864b800fe0252003f8312800fe0c46003f855f800fe1706003f830b800fe157a003f8064800fe0bd2003f806d800fe046e003f8070800fe139e003f84e3800fe055e003f830f800fe0c52003f84ed800fe08fe003f8256800fe0be2003f8262800fe0022003f80dc800fe0b26003f8049800fe1072003e8025c0084009706190025c080400970aaf0025c0ba400970ab90025c171c009701490025c18ac009701110025c181c009706050025c179c00970c9b0025c2a0c00970aff0025c2a2400970b170025c2a5400970a9d0025c2a8c00970c970025c04a4009706250025c188c00970abf0025c0014009706110025c2e0c0097004f0025c028c009705e90025c0be4009702210025c2a9400970a9f0025c2a5c00970b190025c2a2c00970b010025c2a1400970ad30025c2f14009706170025c2af4009706090025c012c00a305a30028c0f0400a3060f0028c014400cf040f0033c015400cf040d0033c08dc00cf09cf0033c271c00cf02af0033c187c00cf06290033c12b414d9) (ReplayFast.packedGroup 3 0x98002800260c22000985c18002601460009817c8002604420009855280026153e0009854b80026163200098545800261602000985428002615a6000985e280026007e000983078002601ca00098411800260012005382898014e13c6005382e28014e09d2005383148014e159e0053842d8014e01520053805f8014e01c60053806a8014e00aa005380428014e0abe0053862a8014e0ba2005380bb82d02001306090004c185c001306250004c181c00130aaf0004c2af4001301290004c18ac00130a490004c0084001306210004c188c001301110004c1814001305e70004c326c00130a830004c2bfc00130a890004c2c5c00130a950004c2a7400130aa30004c325c00130ae70004c1fec0013))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x98557800260bb60009802780026157a00098010800260c4200098641800260c2e00098311800260c4a00098088800260c0e00098302800260bce0009864d8002615060009857f8002615120009858b80026152a0009854e8002615460009864b8002615ce000983fd80026177a00098315800261492000982f48002614720009855f800261572) (ReplayFast.packedGroup 0 0x260c1200098064800260252))))
def a19 : List (Nat × Nat) := [(4,0x6682d815009003f010006c010), (16,0x2d812007e038810006c010), (31,0x8003c41dc0d0066830415a070), (37,0xeac7032aa04b815c071037019007c03b01800bc01c004), (40,0x178080033c17c0b604802000fc07903400e006c010), (45,0x77037819e0cd06282e01600ad054828812408d), (51,0x3ab1cb4bf45d107903b81bc0cf06683141820ba05c02b81520a204900ec05e02c)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf855c802be034200af82e3802be001200af82ea802be022200af8303802be0c0a00af82f3802be193600af8541802be15fe00af8544802be162e00af854a802be153a00af8551802be192e00af8094802be0c4a00af8311802be157e00af8002802be0c2200af85c1802be0c2e00af82f4802be045a00af8115802be040200af8152802be055600af8313802be0c5200af830f802be131600af84f6802be122e00af84cc802be0a4a00af820e802be067600af8523802be0a6e04068056c1894015b06230056c2afc015b01110056c181c015b06050056c179c015b0c9b0056c2a0c015b0aff0056c2a24015b0b170056c2a54015b0a9d0056c2a8c015b0c970056c04a4015b0ae70056c2b3c015b0aaf0056c2ae4015b01a10056c171c015b06170056c2414015b05c50056c0024015b05d50056c0014015b06110056c2e0c015b004f0056c028c015b05e90056c0be4015b02210056c2a94015b0a9f0056c2a5c015b0b190056c2a2c015b0b010056c2a14015b0ad30056c2f14015b0abd0056c168c015b03c10056c183c015b04fd0056c02a4015b05d30056c245c015b00a50056c034c015b02950056c08dc015b022d0056c0804015b06270056c262c015b09ed0056c14b4015b0c930056c1744015b05cd0056c0624050900a5800480296000a00a58308802960c2e00a5855780296157200a582d580296026200a5820f802960bfa00a582c980296137200a5817a802960c3e00a580da80296055600a584f08029604820b5e8050c1894014306230050c2afc014301110050c181c014306050050c179c01430c9b0050c2a0c01430aff0050c2a2401430b170050c2a5401430a9d0050c2a8c01430c970050c04a401430ae70050c2b3c014309670050c2abc014309d90050c186401430ab90050c185c014300210050c0684014305c70050c176c014304590050c117c014305c50050c0024014300050050c184401430b830050c013c014300a30050c17a4014302f90050c088401430aa50050c2a7c01430a970050c2c6401430a8b0050c2c0401430a850050c2b4c01430bc50050c2af4014300c90050c1704014304d50050c25c4014306270050c0aa40143022f0050c08dc014300a10052c168c014b03c10052c183c014b00a90052c034c014b01310052c17f4014b009f0052c26d408f900a18088802860c0e00a18302802860bce00a1864d80286150600a1857f80286151200a1858b80286152a00a1854e80286154600a1864b80286025200a18312802860c4600a1855f80286155e00a1855c80286000a00a1830880286170600a182e0802860b8a00a182e38028613b200a1830c80286034200a180048028612ce00a1826a802860c4e00a1815480286045e00a1811b80286053a00a182df8028615ce00a18567802860c2e00a18482802860baa00a1802780286014600a182f48028605f200a1811080286154a00a1854f80286152e00a1858c80286151600a1858080286150a00a1856980286178a00a1803880286011e00a1858880286122600a1853b8028609f200a18210802860c5200a182d580286067600a185138028603ba05fc8047c171c011f05c50047c167c011f00eb0047c02a4011f04fd0047c034c011f09170047c16ac084100218557800860bb60021822f80086025200218303800860c4a002183108008609d2002181e58008612ce002182688142a001306170004c2abc00130abd0004c0444001306070004c1814001305e70004c326c00130a830004c2bfc00130a890004c2c5c00130a950004c2a7400130aa30004c325c001301290004c2b9c001307fb0004c03240013004f0004c1894001306230004c176c0013062b0004c2924001300210004c188400130bbd0004c320c001300090047c0f2c011f0ca50047c142c011f04db0047c1344011f02e90047c13a412cd0009806480026025200098557800260bb60009802780026157a00098010800260c4200098641800260c2e00098311800260c4a00098088800260c0e00098302800260bce0009864d8002615060009857f8002615120009858b80026152a0009854e8002615460009864b8002615ce000983fd80026177a000983158002614920009817c8002604420009855280026153e0009854b800261632000980048023e05d2008f804780286162200a181e2802860a1600a1828680286099e00a182758259a011f0aaf0047c0024011f02e90047c1824011f00c90047c04a4011f05db0047c013c011f0abd0047c0084011f06210047c320c011f06170047c188c011f06250047c0444011f06070047c1814011f05e70047c326c011f0a830047c2bfc011f0a890047c2c5c011f0a950047c2a74011f0aa30047c325c011f0ae70047c1fec011f0bbd0047c18ac011f0a490047c17a4011f0a390047c2afc011f0ab90047c0014011f06110047c2e0c011f00a30047c0be4011f02210047c2a94011f0a9f0047c2a5c011f0b190047c2a2c011f0b010047c2a14011f0ad30047c2f14011f0aad0047c0394011f08230047c023c014305130050c1704014304d90050c133c014306270050c259c01430aef0050c211c014300870050c025c014300e10050c0354014300550050c0344014300b50050c157c0143053b030a4023e0b3e008f830b8023e0c46008f83128023e0222008f83038023e0c0a008f82f38023e1936008f85418023e15fe008f85448023e162e008f854a8023e153a008f85518023e192e008f80948023e15ce008f83fd8023e0042008f85de8023e0c56008f855f8023e155e008f855c8023e000a008f83088023e1706008f80278023e0146008f82f48023e05f2008f81108023e154a008f854f8023e152e008f858c8023e1516008f85808023e150a008f85698023e178a008f855e8023e0b8a008f80298023e07ea008f802a8023e1606008f80718023e014a008f8426802fa00a705c50029c189400a706070029c04a400a7062b0029c292400a705e90029c032400a70a390029c006400a7055f0029c25ec09f5) (ReplayFast.packedGroup 4 0x50c185c014300210050c171c014309050050c166c01430aaf0050c176c014304630050c1714014309d90050c1864014301110050c181c014306050050c179c01430c9b0050c2a0c01430aff0050c2a2401430b170050c2a5401430a9d0050c2a8c01430c970050c04a4014306250050c188c01430abf0050c2ae4014300050050c184401430b830050c013c014300a30050c17a4014302f90050c088401430aa50050c2a7c01430a970050c2c6401430a8b0050c2c0401430a850050c2b4c01430bc50050c2b9c01430acf0050c0284015b00ad0057c02c4015f00af005ac023c016b0b11005ac244c016b08dd005ac13e4016b0995005ac0df4016b059d005ac1664019d00b18004802c6000a00b18308802c60c2e00b182d5802c6025a00b18210802c6121606148057c08dc015f02950057c185c015f09050057c2abc015f05db0057c118c015f05c50057c2764015f06190057c0024015f05d50057c0444015f06070057c1814015f05e70057c326c015f0a830057c2bfc015f0a890057c2c5c015f0a950057c2a74015f0aa30057c325c015f01290057c1894015f06230057c2afc015f0ab90057c0014015f06110057c2e0c015f02f90057c0884015f0aa50057c2a7c015f0a970057c2c64015f00af0058c03ac01630b110058c244c01630a770058c13e4016304210058c18a40163033b0058c0a94016302610058c17f4016301dd0144402be155e))
def a20 : List (Nat × Nat) := [(4,0x16c09003f010006c010), (16,0x4001dc0ed066830416c0a904801c006c010), (41,0x4001da0cf06602f816c0ac04801f806c010), (71,0x9704001da0ea07203041700b005701c40dc06b02000bc05a00e), (80,0x4001dc0ed075033416c0a9048010006c010), (82,0x10005e02e016c09003881b009204001f80d8060010), (88,0x10005c02d816009002000fc06c010)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa890050c2c5c01430a950050c2a7401430aa30050c01c4014300c90050c0024014300ad0050c013c014300a30050c17a4014302210050c2a9401430a9f0050c2a5c01430b190050c2a2c01430b010050c2a1401430ad30050c0014014306110050c2f14014306170050c04a4014301110050c325c014306230050c2afc01430aad0050c256c01430aef0050c0284016b0629005ac245c016b00bb005ac2f6c016b012d005ac02d4017b0615005ec14d4041100bb8155802ee02ae00bb82568187a016b0617005ac18a4016b0917005ac170c016b0aaf005ac2764016b0619005ac1894016b02f9005ac181c016b0605005ac179c016b0c9b005ac2a0c016b0aff005ac2a24016b0b17005ac2a54016b0a9d005ac2a8c016b0071005ac0324016b0ab9005ac0024016b00ad005ac0014016b0611005ac04a4016b0111005ac325c016b0623005ac2afc016b05ab005ac04b4016b0131005ac107c016b0615005ac17f4016b0593005ac0d1c016b02f5005ac14d4016b0b99005ac187c016b01b5005ac189c016b02ab005ac2894016b025d00f64028603f200a1855780286157200a180d0802860c4a00a1817c802860c0e00a18302802860bce00a1864d80286150600a1857f80286151200a1858b80286152a00a1854e80286154600a1803880286019200a1800480286015a00a1802780286014600a182f480286044200a1855280286153e00a1854b80286163200a1854580286160200a185428028615a600a18002802860c2200a185e2802860c2e00a1815280286139e00a185ed80286048200a1812f802860b5600a1809680286026200a1830a802860bfa00a1848580286011e00a1820f80286137200a182c98028605ea00a185128187a011f09070047c2424011f05f10047c2ec40c4d008785578021e13b20087830c8021e0012008780888021e0c0e008783028021e0bce0087864d8021e15060087857f8021e15120087858b8021e152a0087854e8021e15460087864b8021e0252008783128021e0c460087855f8021e1572008780028021e0c22008785c18021e009e008780518021e0bd20087817c8021e0442008785528021e153e0087854b8021e1632008785458021e1602008785428021e15a6008785e28021e155a008782e28021e0142008783048021e016a008783108021e0292008781028021e01e2008781168021e0466008780478021e12b6008782768021e09e2008785778021e0c52008783078021e07a200878043802ee054a00bb8411802ee012e00bb85fb802ee0b4e00b08047c0014011f06110047c0284011f06090047c02d4011f06210047c03c4011f01110047c181c011f06050047c179c011f0c9b0047c2a0c011f0aff0047c2a24011f0b170047c2a54011f0a9d0047c2a8c011f0c970047c04a4011f06250047c188c011f0abf0047c2abc011f0ab90047c2e0c011f01490047c1714011f09d90047c1864011f02050047c08b4011f025f0047c08dc011f02330047c013c011f00a30047c17a4011f02f90047c0884011f0aa50047c2a7c011f0a970047c2c64011f0a8b0047c2c04011f0a850047c2b4c011f0bc50047c185c011f0ae70047c2b3c011f00bb0047c13e4011f060f0047c0f44011f08230047c023c017b05a7005ec241c017b0093005ec00440be100bb8557802ee157200bb80a4802ee0c4200bb82e2802ee0c4a00bb817c802ee0c0e00bb8302802ee0bce00bb864d802ee150600bb857f802ee151200bb858b802ee152a00bb854e802ee154600bb8038802ee019200bb8004802ee015a00bb8088802ee192e00bb8094802ee0c4600bb855f802ee000a00bb8308802ee170600bb8027802ee014600bb82f4802ee044200bb8552802ee153e00bb854b802ee163200bb8545802ee160200bb8542802ee15a600bb85e2802ee0c2e00bb82ec802ee0c5200bb827e802ee054a00bb8489802ee015e00bb8052802ee120e00bb8484802ee0be200bb85d88189a016b05c5005ac0024016b0111005ac181c016b0605005ac179c016b0c9b005ac2a0c016b0aff005ac2a24016b0b17005ac2a54016b0a9d005ac2a8c016b0c97005ac04a4016b0625005ac188c016b0abf005ac2abc016b0ab9005ac0014016b0611005ac2e0c016b004f005ac028c016b05e9005ac0be4016b0221005ac2a94016b0a9f005ac2a5c016b0b19005ac2a2c016b0b01005ac2a14016b0ad3005ac2f14016b0ae7005ac13a4016b04f7005ac13cc016b0acf005ac183c016b0629005ac0394016b0823005ac02a4016b085b005ac0984016b00bf005ac038c016b0b41005ac0354016b0177005ac021418a900a1830b80286155e00a1855e80286025200a18303802860c4a00a18050802d60c4200b585be80082014306170050c2414014305c50050c2abc014309d90050c1864014306250050c0be4014306070050c1814014305e70050c326c01430a830050c2bfc01430a890050c2c5c01430a950050c2a7401430aa30050c01c4014300c90050c2ae4014300090050c02b4014301110050c325c014301290050c188c01430abf0050c0014014306110050c2e0c0143004f0050c028c014305e90050c088401430aa50050c2a7c01430a970050c2c6401430a8b0050c2c0401430a850050c2b4c01430bc50050c1764014301a10050c02d4014300a1005dc02bc0177012d005dc02940177090b030a402860b8e00a1830b80286120a00a182e280286000a00a1830880286025200a183128028605f200a1811080286154a00a1854f80286152e00a1858c802860c0e00a18302802860bce00a1864d80286150600a1857f802860b4600a1807580286162200a184898028611ba00a1827c80286172600a1827880286132a00a185c680282016b0617005ac2414016b0009005ac04a4016b0607005ac1894016b02a5005ac0aa4016b0629005ac189c016b04ed005ac262c016b0967005ac0284016b04d5005ac25d40a5900af815f802be17b600af811b802be17da00af85dd8034a015b01d50056c0764020d) (ReplayFast.packedGroup 4 0x8c0024002300870008c185c002309170008c02ec002306250008c188c00230abf0008c0444002306070008c1814002305e70008c326c00230a830008c2bfc00230a890008c2c5c00230a950008c2a7400230aa30008c325c002301290008c2b9c002300a10008c2b3c00230aaf0008c2764002306190008c0be4002300710008c032400230ab90008c02b4002300050008c184400230abd0008c013c002302210008c2a9400230a9f0008c2a5c00230b190008c17a4002305ab0008c04c4002305fd0008c027c0023012b0008c17dc00230011003bc02c400ef00a5003bc107c00ef09b9003bc084400ef0593003bc0bd400ef061f003bc2c4400ef0a25003bc0f0400ef0241003bc182400ef020504e740046001200118043800460c2e0011848b800460176001182e980046155e001184ec800460c320011855c800460342001183128004605f200118303800460c0a001182f3800461936001185418004615fe0011854480046162e0011854a80046153a001185518004600e20011806480046015a00118478800460b4e0011848380046121200118482800460a96001182f8800460c4e0011830480046095a0011810080046037200118008801de0c3e0077803b8308201430aaf0050c2764014306190050c2ae4014301a10050c021c014306250050c0be4014306070050c1814014305e70050c326c01430a830050c2bfc0143))
def a21 : List (Nat × Nat) := [(8,0x4001fa0cd05b02400e204001f80d8060010), (67,0x8003b419a0b6048010006c010), (71,0x2f00c105c82d812007d038812406c010), (80,0x2000eb06682d812007102000d8060010), (86,0x1c10d620d403f817c0a804f), (87,0x3ab1c0c15c08003f81c40dc06c03201780a004501f00c005e00e), (93,0x3f41d80cd05e02d812008103f81c406c010)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x59d0024c0cec00930ac70024c17f4009304070024c012400ef0383003bc2e3c00ef0acf003bc05dc163d001185578004613b20011830c800461572001180d0800460c4a0011817c800460c0e00118302800460bce0011864d8004615060011857f8004615120011858b80046152a0011854e800461546001180388004601920011800480046015a0011808880046192e00118094800460c460011855f80046000a0011830880046170600118027800460146001182f48004604420011855280046153e0011854b80046163200118545800461602001185428004615a6001185e2800460c2e00118573800460bb20011805080046159e00118008801de0c5200778152801de041a00778057801de057e00778096801de04be0077830a801de011e0077848580292002306250008c188c00230abf0008c0444002306070008c1814002305e70008c326c00230a830008c2bfc00230a890008c2c5c00230a950008c2a7400230aa30008c325c002301290008c2b9c002300a10008c2b3c00230aaf0008c2764002306190008c2ae4002301a10008c021c002302f90008c01c4002300c90008c0024002300ad0008c1754002300050008c184400230b830008c013c002300a30008c17a4002302210008c2a9400230a9f0008c2a5c00230b190008c2a2c00230b010008c2a1400230ad30008c2f14002306170008c1764002309170008c02ec00230011003bc2eec00ef00af003bc034c00ef0883003bc0a540511) (ReplayFast.packedGroup 3 0x4980b18012602c20049862a8012602ee01908008c021c002300090008c17540023004f0008c028c00230aaf0008c2ae4002305e70008c17a4002306050008c181c002306250008c0be4002302210008c2a9400230a9f0008c2a5c00230b190008c2a2c00230b010008c2a1400230ad30008c0014002306110008c2f14002306170008c044400230c9b0008c2a0c00230aff0008c2a2400230b170008c2a5400230a9d0008c2a8c00230c970008c04a400230ae70008c188c00230abf0008c0044009305a30024c03c4009300eb0024c182400930b110024c241400930bdd0024c2774009309130024c237400930a770024c0e64009300b10024c1084009305f70024c1604009302db0024c164c0093))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x49831180126157e00498002801260c22004985c180126009e00498051801260bd20049811080126154a0049854f80126152e0049858c8012615160049858080126150a0049856980126178a00498556801260bb200498436801260152004985778012601a6004982668012601c2004980ca801260c4e0049842380126012e0049804980126010a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4985418012615fe0049854480126162e0049854a80126153a004985518012600e20049806480126155e0049855c801260012004980568012602220049864b801260252) (ReplayFast.packedGroup 0 0x1261936))))))
def a22 : List (Nat × Nat) := [(8,0x80033416c090038810006c010), (36,0x70407903c41d20b6054028812006b034012408003e01b00c005a0290120088024010)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1636 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1636 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1636 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1636 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1636 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1636 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 20, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1636 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<404) : outRef i%2≠0 → outRef i/2<1636 ∧ newAt (outRef i/2)=i := by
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
  · by_cases he3_5 : i<320
    · by_cases he3_4 : i<256
      · have h := routePg3 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
    · by_cases he5_6 : i<384
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := routePg6 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<404 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<404 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<404 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<404 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<404 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<404 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<404 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<404 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<404 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<404 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<404 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<404 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<404 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<404 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<404 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<404 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<404 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<404 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<404 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<404 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<404 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<404 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<404 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<404 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<404 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 36, newAt (1600+i.val)<404 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1636) : newAt i<404 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_13 : i<832
  · by_cases he0_6 : i<384
    · by_cases he0_3 : i<192
      · by_cases he0_1 : i<64
        · have h := newPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · by_cases he1_2 : i<128
          · have h := newPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
          · have h := newPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
      · by_cases he3_4 : i<256
        · have h := newPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · by_cases he4_5 : i<320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
    · by_cases he6_9 : i<576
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
  · by_cases he13_19 : i<1216
    · by_cases he13_16 : i<1024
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
    · by_cases he19_22 : i<1408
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
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<6779 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<6779 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 64, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<6779 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg3 : ∀ i : Fin 64, outRef (192+i.val)%2=0 → outRef (192+i.val)/2<6779 ∧ wantedMask (192+i.val)=rootMask (outRef (192+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg4 : ∀ i : Fin 64, outRef (256+i.val)%2=0 → outRef (256+i.val)/2<6779 ∧ wantedMask (256+i.val)=rootMask (outRef (256+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg5 : ∀ i : Fin 64, outRef (320+i.val)%2=0 → outRef (320+i.val)/2<6779 ∧ wantedMask (320+i.val)=rootMask (outRef (320+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg6 : ∀ i : Fin 20, outRef (384+i.val)%2=0 → outRef (384+i.val)/2<6779 ∧ wantedMask (384+i.val)=rootMask (outRef (384+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<404) : outRef i%2=0 → outRef i/2<6779 ∧ wantedMask i=rootMask (outRef i/2) := by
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
  · by_cases he3_5 : i<320
    · by_cases he3_4 : i<256
      · have h := oldPg3 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := oldPg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
    · by_cases he5_6 : i<384
      · have h := oldPg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := oldPg6 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2.H2 := by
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
