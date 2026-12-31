import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x4901222c581202c4c88410b042b1c28709105c97910cc43221c4870109c7056cedb246c1c5e06c8db06221825b164478307a47811e001e86c1411c178c1191764117175417b05f8248091c2dd042410807702d00b282c904081d6097824b09281cf0724192061c181060009602540fa else 0x6ca9b0d26d09b527009b6262898d3a2898636049902624f552630e896d01b291e48c251e30f576d35b2816c0af716f45ef2c905e817b8b2317b04511114bd5111044933304482f304422f2cd79112cbcf2f38cbd2f19b3e6c9db0a2c642e20b95b3d6c99b090984c17098c1f53051b25) else (if page < 3 then 0x6d4db456cb5b11266099e26809a1265d1bd2675226267d24c2258898224889d2254897484489445ac89b4928738483873f44104601168459440045c459845743e10f7117c45e43f10fb46b51266c3c26a6cad07f42b012904a00c4422c0c1420908141f1b9f6e5db8c6e05b6b6d3db41 else (if page < 4 then 0x4cc536b7011c036fddbb06e79b576cc5c026fd9baf6e95b936d59b486cc125a497cf603d7cf673da9bff6fd5bc66eb9ba46e71b926e1db706d55b476cbdb134b94e9f3a78ea23a91bad6c48de047b51ee47c0d9736851c73658da44bc4ce2339d17345b8be52f90beb4438be74435bac else 0x61954c15cb55f65c757a3581560457d17745bd95a356916f45d697515cb94b652c56ce52c14b45bc56ca5be96f25bb94ad528554655155af567559e566959955b1553553954c530d4b952a94ac529d4a6410904341192a741110474aa104b4aad32f41150484aa504c4ab133041392ad))) else (if page < 8 then (if page < 6 then 0x55c156f67019be67f99fc67cd9ea67ad4c766e54c867459b2672d9b45f0902840dd02d40a505e41857d464417ac6329911651d90f5d2cf353cf8f363dc4f773dc0f763dbcf755b98e6b39d8e6c3aa4eb03aa0eaf3a9ceae5871864616561661618c858a585d6171624627d856632556a else (if page < 7 then 0x63e5a466a99ab963618de68e5ab562c98b162e986f61d99f968f97e069997e168f5a655ee5a305f017ba5ef9a7468bda1d5e15a1c69c9a1b69a17415d1974067c97435cf99ef5d09a4f67b97455cfd74469699f058ed9ec58dda1758c963968ad9e968419e456511a646711a14679a1e else 0x4d4130b4c092e84ab92734981252490522e486d1f43f18edb37acce82fb0aa5281c9a322787981d145f516745450bf4273069d9a36691a8f66a5abd6695a9066a9abe66ada936afda8b6aeda816adc001655195f69e5a6969b5aab69a9a6e69b1aaa645591d69898f363d9a4363dda44)) else (if page < 9 then 0x24fc932249c91e24448e623548c4218485e21588471fcc6ed1ba86e51b846db1b4c6c61af46b41a88674199465518b0612150c54114f853914d051c144c4f313984d813204a610003fd0fe03ec0f883d00f183b70e6438a0de43540cfc3290c44e8c66bd0774ea939d4e2d3764dc5355 else (if page < 10 then 0x4a292864a011994659192462117e4571159455514b450d0ed43ad0e843910df43610cf404900e4008ffc3fc0fe33f68fd13594d623570d583544d4634acd223450d0833e0cac32a4ca43264c8d3208c6d3188c382ed4bb32ec0ba82e7cb942e30b842dd4b4c2ce495b255c9522538948 else 0x484909014b925014b522b489452c485520c224488b3e5cf4e2234ece1cc0bdb3a1c72e2f64e851670ae41650ed8165cdf82b5c593163049512501df07641d307441c8049410d04280fc03e40f5028c0a102384ca7145c4b7118b334de53614d693464d113404c8131d4c613134a5d290)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x693964b69e1a616971a556945a4d4f6507341d18ac5df996c5e099455dfd8a7651173a6435737619990c5b116df65c16d964e56d864bd7fd5fed7f95fe16cf5b35676542545a5025213485d2c848592c74d393414cf133b4bc8c272c94b2642512f34b612c64b092be49345f3489d0b7 else (if page < 13 then 0x10e47483629430538164e593595a591164a1d90dea68a18d926e89b21698e9b25d5829679d6c508585a827650262bd49cc2754ec03eacdbd401580760396ea5b8d8085cbd5ec5e952f850c52e36959ac9603180b60298095da1765681d76769d576669cda716979708696da595b75a50 else 0x3d1190a39f139b4e29c557151c537149c507129c497121c477115c447109c417101c3f70f9c3d70f1c3b70e9c3970e1c3770d9c3570d1c3370c9c3170c1c2e70b5c2a70a5c277099c237089c217079c1d7071c1b704dc11703dc0d701dc0505d424504e937311284103a3cfa52fd8464)) else (if page < 15 then 0x2b4cad149892dd35b8d6d32dcbbe2ef475827849e0277c9e34be92f940ed03a3d08a2525a85d116205894d253524d2d34c49dd2a648751f8488122146a51ab21a06f71bd92b74b352d14aed24749192454825208457c00800b42ff4dc932e4bb12ed43cd36a4ce533a40f598b3f95942 else (if page < 16 then 0x16e0da633002a20ae027f71311a7264902c02d80060a1827416a45ae0a00e9c3ad4221169d64008b82051d3c71e2f7ceb921d15ee26f4973274177354d560e6960479004c48c1228489121c02c15e056c15d056d44510a63df4f7c3de8fb33ec8df037bcded37d4c114954aae2c34b11 else 0x2f0d4260a705bf56313b91518bc72778af9155088121b457c220ce823d1ce8021ec1e74ed1a266b1487654c02063a549bf36a845525c96091c049881d455360ac09cf271454a15808796b1cbd021b197f380098036a497f698d73069242ad3e100af3a5800716ed51f2220f881d2c428))) else (if page < 20 then (if page < 18 then 0x10c78d3340cc72af4af81cb471921e0f4a3a0d1f714bc96e1d5475236410f1410177a60097ff6004eb14de128c4e5c6f1408563c4ec40815b0129f5c8420c5930dab157d9602650880468dac05b58ec5713d3ae5e9841462d59c340cc4130abc9a84c8c46a2f10bc53eedc4e42841d5 else (if page < 19 then 0x51a951c51a58e563999274eb197765e197a561d58156253ad521d80f678984f61413ab683989854e18134eed3b8627989752159a069e81406034a2221f0e942a985613d4086e1c107293d75039088c7183a819ac102cd823d496be2af0d6c35c0d801d1cf85078411107341f23d50595 else 0x52454b55d8217156c21c04e547137617cf657992362b995856156c350758be5f39a3a053598c54b598d62fd8c4659541e506d5d252259ae54dd5d361280e654fd54364b992a494d74d65d996465f596965997175c4d9e05c4947805a52315db5584562982b68ed79e08ed49551e946e)) else (if page < 21 then 0x2aa813727289c3271040e1d293913a4c87758fc87f561972a17c055627501f307905645f1821e4081961052017245d43ba05ccec11aa4fb03e28f863e0c2190ab89d847789da27581632ab0aba08d023305942373af8ebf09101343fa4fa80a3c29936f11df3708dbf0a2014108c020b else (if page < 22 then 0x598f66406901702dcaa902986fb1bfcebb39fc20a2c245861db45c2172058115789d2158ccdb3d6172739cc1da520d74e62d0dfc4e21606653594b5f0ccc502c94723d8d6145485a84589d61f407595165409c62f8415065897c740c547764e14d45205a6f534d3d465642971c7c559 else 0x7178d5f345c18235ac35834e476a5cd8aa4079829241b459f5b890342f20ab468cc8991c1d3a021bc4291d2416b3d9055a2ee021a36a0bc9)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0x608fc07981eb01aa00b4140828d043203640968099000e07c4078805704ae00d40a680010112062c01481c500b600ec0188155026e003401e80b9000a051c12980c1051e049c038810500f604ac055826f04ea075413881e3027a0064097817d04ee038c09980c7007209f407a80690036008c0728013 else 0x2ca04e403a828301fa097406b826d04fe059c0748131032202c40698279009e052c1448225039e027407d80bf012204ec03c815b0236029c13381a700de00dc08e8b3f022601940eb8027016607240b7811102e201b413d80bb017a02d4020801f050e018c02380450372004400480210016009411b81a3) else (if page < 3 then 0x25208bc118814f0446055c10b816d041605cc0fd817503e605e40f3819d03ca089c08a826504c201fc08480df030605140d5810f005e03340b48073030a012c028815301420054007805f034a0214033804d005605ac00b8141003a0464019814901ce047c05280cb00aa093408b8049049e0494090808d else 0x233))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x2a80c1005c065030407d0280019017c0520304004025405a01280c102600c1009c0c100c0087030409d01bc09402780840124048030404d03040210098007017802e0234025028c03a024c02901600420008044013008f000c00e024409a00000460264022010c04500cc01f00fc02c else 0x30407b01a40c1030400500f403103040c10304075022c00100280c102a00c1030403601e403b01c40c103040a202200c100200c1030401c01a004f0140020030404e015c07203040c100540c10188089030409b030406a030403403040c103040670304080030402b030409603040c1) else (if page < 3 then 0x30400c03040b203040b402d805301540b802480a101d807f03040c103040c101900c102e802402700c102f002d01b808c00780a60304090030400f019807e008c0c10024074003403500580bf00680820304081022805d018c08e02140ad016c05402900c103040a9030401803040c1 else (if page < 4 then 0x3040c102d40c103040c102cc03203040c100f00c102c40af00400c103040c103040c1016401203040c101ac0c10304056030402803040c103040c1030404703040c103040c103040c102940c1018009701000c103040b003040c103040c1030407303040c100a80c1030409f029c0c1 else 0x1dc0060144070002c0130304011005007803040c101840ac03040ab030407a03040c100bc0c100740c1020c08603040c103040c103040c100f80c103040c101040c103000bd02f80c103040c102b806c02ec0c103040c1030403702e40c103040c103040c102dc0c103040c103040c1))) else (if page < 8 then (if page < 6 then 0x3040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c1006c038030406d012c0c101f0039 else (if page < 7 then 0x3040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c1 else 0x3040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c1)) else (if page < 9 then 0x3040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c1 else (if page < 10 then 0x3040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c1 else 0x3040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c1)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x3040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c1 else (if page < 13 then 0x3040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c1 else 0x3040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c1)) else (if page < 15 then 0x3040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c1 else (if page < 16 then 0x3040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c1 else 0x3040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c1))) else (if page < 20 then (if page < 18 then 0x3040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c1 else (if page < 19 then 0x3040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c1 else 0x3040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c1)) else (if page < 21 then 0x3040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c1 else (if page < 22 then 0x3040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c1 else 0x1700c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c103040c1)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x19c06e027003ee02f013801f380dc052027dc052027003ee02f014809f0810404201dc202100e80460808403a011c202100e80660808403a0198403a019008e1020808403f8404201f008c1010807c0238404201f00ec1010807c03b0807c03a0118403e01d00cc7c23b1f08cc7c2237c04201f00bc742331d088e102e808403b7403a01b006dd00e806c02b6c07601d00df601d00d802ed807c03a01bec03e01d00dfc03a01b005c642235c06e017003d701b807c02fb807c02e007ae03700c805f700c805c00fb807c032017a201100680268804401e009a201100780371008803c01b3c05e01f007cf00f803c00f7807c01e0079e01f007802e780bc02200f9e01f008803ef00f804401ff008803c00ff008803c0173405a01d006cd00e804401b6807402200db403a00d005f402200d005c9014806401324052011004c900c804401348064022009920190048016900c802400b48064012007,0xad50aa70a7a0a4c0a1f09f209c409960968093a090c08df08b108830855082707f907cc079f07890773075d072f0719070306d506a70679064b061e05f005c3059705810553052504f804ca049d04700442041403e603b9038b035d0330030202d402a60279024d022101f301c50198016b013f011100e300b50088005a002d0000) else (0x282119a084468008002080f80780380180082800c002080f80780380180082800c0040010407c03c01c0082800c004001040780380180083f80fc06e01ffe03f01d807ff80fc076037fc07603700ffe03b01b80bff810407e01f8203f01b807ff810407e03b8203f01d807e080fc0760379d847676119bb03d80ec0377607b01d80aeec07602b00ddd81ec07e03b9b847e6e1199b01d807c03801b80c804c0169b02d80ec03e01c00dc0640269b02d80ec03e01c00dc064016b703b80dc02f6e07701b809edc06e02700bdb80fc06e017b701f80dc04f6e03901b805f88104062011e2031014804788104062029820310148047880c405a011e204101880b6080c405a011e203101680a7101680a40230406202d014f102080c405f0406202f008f101880bc0530406202f014c101880bc05b880bc05a0299784765e119978447780bc056027c405e027007e202f015803e5a11d9684665a111c405a025006ed01880b4057880b405600dec05a02b005f602f01680ae52119,0xbc20bac0b960b320ace0a6a0a0609d809aa097c094f092208f408c60898086a083c0826081007e107b207830754073e072806c4066005fc05cd059e056f0540051104e204b404860458042a03fc03ce03a003720345031702e902bb028d025f0231020401ee01d801c201940167013a0124010e00f800cb009d0070004300160000)) else (if page < 3 then (0x16108fd8423b6108cd84223fc0be04f00fff02f815c03ffc0be05b00fff030817c03f840be04f00fff030817c09f840be05700fff030817c0af840be05b00fff030817c0b7f40ba04d00efd02e815403b740aa04d00efd030817403b840ba04d00ee102e815403bf40c205d02add02d813403bf40ba05b026e102e816c03bf40c205d02df902c8124033e40c205902af902c815c033840b2057024f10308144023c40a2049008e10288124023c40c2051024e10288134023c40c2051026d10268124023c40a204d024e10288134093c40a204f008e1028813c023c40a204f024e1028813c093840be051027e781bc09e04ba684468813408a00da48466c8144092045d2051024811f3812408e007ae049023801f1409a045002e2815409a045c5024811400b8a055024811728154092045aa04d02481168213ba084de8212fa084b682129a0847e8211d,0xa4d0a370a210a0b09f509c70999096b093d090f08e108b308850857082907fb07cd079f07710743071506e706b9068b065d062f060105d305a505770549051b04ed04bf049104630435040703d903ab037d034f032102f302c402ae0280026a023c020e01e001b201830154012500f600c8009a0084006e00580042002c00160000) else (if page < 4 then (0x4081fc0fa0718103f81f40f37f0bedfc2f37f0b0dfc2837f09bdfc23f7f08cdf42f37d0b0df42837d09ddf425f7d08fdf423b7d08cfd03a81b40bb0207d03d8177f81ec0b603bfa07b02d80efe81ec0d603bfe07d03d80eef2171bc8586f2149bc8506f213bbc84def212fbc84b6f2129bc847ef211dbc8466f2111f207703a81a7f81dc0ae037f207702b80dfc81dc0ce037fe07903b80dee2141b88447881b40a2031e206d0348147881bc0d2051e206f0368147f81bc09e02ffe06f03380bff81bc0ce04fe206f02780bff81c40de02ffe07103781afe81b40ca02dfa07103680b7e81c40da04de206d0328137c81a4092029e206902480a7c81c40d2029f20710348127c81a40ca029f20690338126c2141,0x89b086c083d0827081107fb07e507cf07b907a3078d07770761074b0735071f070906f306c506960668063a060c05de05c805b2059c05860570055a0544052e0518050204ec04d604c0049204640436040803da03c403ae03800352032402f602c8029a026c023e021001e201b401860158012a00fc00ce00a00072004400160000) else (0xf107482c4153d20b10548227841820a104ce08284132091c10508274133c20c1050827f8414209f048e0828413e091a104f8264123820a104f82777c13e09b04bcf826c12e08fa104f825c11f4209f04d825f6c17609f04ddd827c13a09be106c8284133b20a104c822764132095044ec8284132095a104c8254113b209904b82276414209904bec826412e095d705b827c12fae0b704c825edc13e09904be882c4122089d1048823c113a20910478236c412208f046ef833c13e08fb1057824411f9e0af048823f3c13e091047d7827c12208fed06682b411b9a0ad04882373413a091046d6827412208de906482a4113b20c904c8226c4152091044e482a4122089c904c8244113520990488226040e2061020c081e40c20418103c81c4083020790388186040fa061020c081f40e20418103e81c40c30207d03c8106040fa079030c081f40f20718103f81840830207f0388106040fe071030c081fc0f20418103f81e40c30207f03c81c6040fe07d020c081fc0fa061,0xbc00b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 8 then (if page < 6 then (0x76833418a08ddd066831411bda0dd0668317b41a20cd062f6834419a0cbdb0678334197f20e906c8327841b20d1064f483641a20c9e90648314113d20d90648317641920c7044f483641920c7d9064831c18ba20cf064831f5419a0c9062c001820be05e02e01600a0c105f02f01700b00500102000c105f02f01700b00204001820be05e02e01400408003041780b80580280081820b105081070417e0a1020e082fc1620a1ff05f82ec16f7e0bb05b827efc1760b7057ff830417e0b7ff06082fc177820bf05d82dfe817c0bc05d82c815409abe05e02ec1640aa04d00ebe817c0bc05d82c815403afa05e02ec1640aa04d00ebec17609b01dfd82fc17603bbf05d826c077f60bd05d80eef417609b01ddf82f417603bf605f02e016e0b2053025af81700b7059029812c036f605f02e016e0b205300dbd81700b7059029812c036f705b825c06fee0bf05b80defc16e09701bfb82e416e037b905b825c06f7e0b905b80dfc41620a9048f883041620a9f105882b4153620ad0548247041620ad054f883041620afc105882bc123e20b105782a7041620af054d882bc15a091c105882bc15b620af05682a7c41de0b1057f682c415a08d,0xdbf0d900d610d320d030cd40ca50c760c470c180be90bba0b8b0b5c0b2d0afe0acf0a780a2209cb0974091d08ee08bf089008610832080307d407a50776072006ca0674061e05ef05c0059105620533050404ae0458040203ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 7 then (0xf107783b4163e20ef0768347c41de0ed074c041fe0f1077ff83bc19e0afff07883bc15ffe0f1077833e020fd07883b7f41da0cd056f883b419a0adfd07883b415be20e906482a7e41e20e9054fc83c41d20c98083841b20d1e106e83641430107083741b3c20df06c8287841be0d9068f0837c1ba0d9df06d833c13ffe0df06d833ffc1c20df04ff0837c19e09fe106f836c13ffe0e106f836f841be0db067fe83841ba0cddd06d833413bfa0dd06d8337f41c20dd06df083741b60cd8083e41c20d9f906c8324133f20e106c8267841b20c904cfc83841b20c9f906c8354133b20d50648267e41b20d5064f083641aa099f907083641abc20d906a8327e41b20d704cec835c192099e106c835c133f20e106c835f841b20d7064f883841a2091f10708344193c20d10668247c41c20d1066e88334192091e1068833c123e20e1068833fc41a20cf064f0834419e0cdd10678334193dc0de068033c1940c60477703781a00cf065031809dbc0d0067832818c08e0277703781a00cf065023809ddc0de067832818c08e0277e83b41ba0cd,0xc880c590c2a0bfb0bcb0b9c0b6d0b3e0b0e0adf0ab00a810a520a2309f409c4099509650936090708d808a9087a084b081c07ed07be078f07600731070206d306a406740645061605e705b80589055a052b04fc04cd049e046f0440041103e203b303840355032602f702c80299026a023b020c01dd0187013100db0085002f0000) else (0x1ea075ef037f681b7a40d3c2061df02fee81776c0b7b2059d702bea8157440a37e03fb901cd880c6b405b52029a3011d080867c03f3a01d9b00dcc80665c02f2a01593009c7803e3401b120098083e41c20c18083f41c20c18083f41e20e18083f41f20c18083f41f20f18083fc1c20c18083fc1e20e18083fc1f20c18083fc1f20f18083fc1fa0c18083fc1fa0e18083fc1fa0f18083fc1ee0df8083fc1ee0ef8083f41ea0dd8083f41ea0edff07d836c177fa0fb06d82effc1fa0fb05dff83f41f60dbf907a83a41b30107c83d41b30107c83d41d3f20f70748366020f907b8367e41ee0f506cfc83dc1ea0e9f907b835c16ffe0f907b82dffc1f20f706bf883b41a20b1f107683a4163e20ed0748347c41de0e9058f883bc1d20d1,0x8e108cc08b708a2088d08780863084e08390824080f07fa07e507d007bb07a60791077c07670752073d0728071306fe06e906d406bf06aa069506800650062005f005c0059005600530050004d004a004700440041003e003b003800351032202f302c4029502650235020601d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 9 then (0x1c00a304f018003d9c0a304f013803d980a304f013003d900a304f012003d800a304f010003d5c0a304f00b803d580a304f00b003d500a304f00a003dfc0a304e01f8039f80a304e01f00394609c03980738014609c0300072b814609c0170073f814609803f0063f014609803e0063e014609803c00628c13007300c78028c13007000c70028c13006000c67028c13004e00c66028c13004c00c64028c13004800c60028c13004000c57028c13002e00c56028c13002c00c54028c13002800c51827813001e00c51827013001c00c7f028c0fc013fc05181f0027f00a303c004fc0146070009f0028c0c0013c80518120027800a3020004eb814602e009d6028c058013a805180a00274609e00f004e8c130018009ff028c12007e0087e028c12007c0087c028c12007800878028c12007000870028c12006000866028c12004c00864028c12004800860028c12004000857028c12002e00856028c12002c00854028c12002800851827812001e00851827012001c008518260120018008518240026010c505d82dc08a03b01bf14189c5022404103fe07ffd03efd81efe40f3ee077,0xd150cd90c9d0c610c250be90bad0b710b350af90abd0a8e0a520a1609da099e0962093308f708bb087f0843080707cb078f0753071706db069f06700641061205e305b405850556052704f804c9049a046b042f03f303b7037b033f030302c7028b024f021301d7019b015f012300f400ab0095007f00690054003f002a00150000) else (if page < 10 then (0x7c038014607803070028c0e6060f0070028c0e0060fe067028c0fc04efc067028c0f804ef8067028c0f004ef0067028c0e004ee0067028c0c004efe066028c0fc04cfc066028c0f804cf8066028c0f004cf0066028c0e004ce0066028c0c004cfe064028c0fc048fc064028c0f8048f8064028c0f0048c805181cc091e00c805181c0091c00c805181800919c0c80518138091fc0c005181f8081f80c005181f0081800a30398103c01800a30380103801800a30300103381800a30270103301800a30260103201800a30240103f815c0a303f00bbf015c0a303e00bbe015c0a303c00bab81460730177802b81460700177002b81460600176602b814604c0176402b81460480176002b81460400175d02b814603a0175b02b81460360177f02b014607e0167e02b014607c0167c02b01460780167802b01460700167002b01460600166702b014604e0166402b01460480166002b01460400165702b014602e0167f02a014607e0147e02a014607c0147c02a01460780147802a01460700147002a01460600146702a014604e0146602a014604c0146402a01460480146002a01460400145702a014602e0145602a014602c0147f028c13c07e00f7e028c13c07c00f7c028c13c07800f5182780e601ef005182780e001e,0xebf0e830e540e180ddc0da00d640d280cec0cb00c740c380bfc0bc00b840b480b0c0add0aa10a650a2909ed09b109820946090a08ce08920856081a07de07a20773073706fb06bf06830647060b05cf05930557051b04df04a30467042b03ef03b30377033b02ff02c30287024b020f01d30197015b011f00e300a7006b003c0000) else (0x1d40ba055ba055022db009f302dd7009f302bdb02bd5009f302ad702afd01e8077d0168077e810407bf407a03bf407601df204101cc101c8066080e4053e4072037e406e019e406e0298203901bf500af5012ca015ea039e402bd80dc067680a404b5403a015e806402b7009d40272c01e00bd803c0172c01a00bac01a00bf006802e3809c00f1c01e0079c01e0079c012007b802400fe009003c500680165006801740120058c027bb0db3b08d5fa60d0be00ac05401c0058028fe07e028c0fc07cfe07c028c0fc078fc07c028c0f8078fe05181f80e7f80a303e01cfe0146078039ff03c014607e0387e03c014607c0387c03c014607803878028c0e6070fe070028c0fc060fc070028c0f8060,0x86d084c082b0817080307ef07db07c707b3079f078b076a074a0729070806e806c706a60685066406440624060305ef05db05c805b405a10581056105400521050f04fd04dc04bd049c047c045e043d041c03fc03dc03bd039f037e035e0340032d031502fd02e5029c0260022401e801b9018a015b011f00e300a70078003c0000))))) else (if page < 17 then (if page < 14 then (if page < 12 then (0x6e83641abe40da06b0350125e60dbf306bed835fcc1abb60d5d706af203501980c80628213901a80c80628210089c80d40660314108044fd05e82b6f415a09dfd06082f70417a09dfd05e82eef417609dbd05d82b70417a0bbc105c8267e41720b7b905b8266e416e0a9c105c82dfd01780b80590290129ea095f505ede8257d417372095bd05cd9828eac1474e0a3a5051ea826412b3a09904ad1824e8c11746087a3042f50328157e81d40abf40ea065f207502af903a8197e81e40ebec0e7dc0e7d40e7ec0de06bda06b015e7023809f4819c04fb40ca045e606be6067e6065d6065ce065f605f02ddf02b805fb817c0af7c0ae047,0x7b3079107550740072b0716070106ec06d7068e064505fc05da05b80596057405520530050e04ec04ca04a804860464044203f903e403cf03ba03a50390037b03660351033c0327030502e302ce02b902a4028f026e024d022c020b01ea01c901b501a1018d016c014b012a010900e800d400c000ac009800840063004200210000) else (if page < 13 then (0xa002000e204101f00f0070020008df023807f03e818407602000e806afc07f03e81e80e205e01f00bf981ac0c8063821ba819c0cc065822be41e40e106d0364125fa0f207083741ac0928003f41f40f906e02effc1e40df06a027c125fe0f206f835019e0929d01e807c03c01d80a8035820be05e02e0102031fe07803bc1d40e60674001e20ec074034015f40060020008203e0180082800c0040010407803801780823c04f01f008003e01a00b67830416e04f01bd8010006102e013c09a02000ffa83a01600a905371419a0c9f406082ec16e0a404a5e01f00ec04001f00e805802800c8f017807c02000f806802d6004001840bc05c0280082000e106082f81780b804f81025c06e01f00c005e02a0134001fc0f407603081780b005001f0082c006102f01700b00500105e00f207603a01c40b0038bf02000fe07a03b017807d7004001c40d806802800c3e018008a04302100f0040f807803a41900a3e80717051eb028c13c09804bef02f814009f04d025bf01f00f506a028f841b40d90518266a414009904b0250123c20df06a028c13ff80f007503901780b005682a814806ce606b033818e086fe06482e014609903f01e40e2069f907a8357f41f20f5f3051f5828f9c147ca0a3fb06d826f6c19609bfb06d832f7c1b609bfb06f836f741b609bfb06e836f7c1ba0dbf706f835f641ae097f706c835f7c1b20d7d906a8257d41b20d5,0x10400fcf0f5e0efa0ebe0e820e390df00da60d5d0d140cbd0c740c2b0be10b8a0b260acf0a930a2f09f309d00987091808c1086a080607af073206db0684062d05d605800544051f04e3049a045e042203d9039d032002e4027402520230021b020601f101dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x1c401d71016dc401b76b07f01fbb583f00f9c50ddbc48dd7c10dbbc08db7ba8d87b00d33ac8d17ac0d13ab8d0fa28cc3a20cbfa18cbba10cb7980c73978c6f970c6b968c678e0bfb8d8bf78d0bf38c8bef7f0bab7e8ba77e0ba37d8b9f748b57740b53738b4f6a0b03698aff3089373009332608bb2588b717086b1688670d07f30c87ef0c07ebfc0f47f61e7fe83cdfc8797bd0d4f761a7ee434bd3864f910beefa169da40880045a408c0065a808c04400300113ac1f407afc04001f40f407403881b80a003c0168046000c205802680f004001d00a0046fc08003f81f40dc05e01d80defc08003f81e80ec04f01f47c16e07903a01c40dc05801f00dc06002f0155e02380f806e02000f807903b01c80c005a02b00f007002000e8068028012,0x90508ef08d908c3089e08790861084908310819080107e907d107b907a107890771075907410729071106f906e106c906b1069906810669065106390621060905f105d905c105a9059105790561054905310519050104e904d104ba04a3048c0475045e044704300419040203eb03c703a30365034002b6024601e2018b00f30000))) else (if page < 15 then (0x6a432905200934e19282900492688b60e806f01a00bd2688ba0e80346362fc82b805d8d0bee0ae0175f82e782b00597e8ba20a80145f82e782a005192028013402000d6502ff05000832617e8280041920bec140020c8814002098449907601b260125c1d806ccbc63506001032e18cc180040cbc63505d00eaea16ac144022ba05a704f007afc169825802d7f0b54128014be81280149820f607a01d80e930c1ec0769d44c107a01d26183d00e9c58dd60e407001900c1c08dda0e00306ec36083681ac05a02b6da35783581a805602a6ea36083580adb60d860d602b6b0343833809dab8d320ce0275a82bf82700396a8b0209800c5a82bf8260031cb8e060e607201980c9d00e2a0ea07301a80cdcb0e2e0e603371637683900c9c08db20da02d6ec36183680b5ba8d820da02d6d835783500a9b08d320d402a6ae34283300996a81240900450218108012008002800c004b0009204502181080120050018009600aaa09204800480213042000fa04001ebab1d041e0070eac72d07501ab9783a80d5a18cb60c802476b07c01e3b51d041e4072eae0f203971419c040e28338181c50270103880ba,0xd4b0d1a0ce90c9d0c6b0c390c070bd50ba30b710b330b020ad10aa00a7c0a4a0a1809e609b409820950091e08ed08bc089808590834080207dd0791075f071306c706950663063105ff05cd059b0569051d04d1049f046d043b040903d703a50373034102b4024101f501b601840152012d00fb00d600a4007f005c003900160000) else (if page < 16 then (0x71026c07f03380f807002f00b75638b83a81cc07103780be5807103280ec05e02d9702b80dc03701800bc05201f0075d82b810007d03a01c40dc06c03400f8076030017803ab812006e02800f807603001780b404001d008803b761abffc1dc0db068033c19a0c602770033417c0b80570278138060020007fc41820be05e02e0140040bc81d007803801900a403a0059802c011004802000d0050018009f00b705702a010007903a01c80e203b01b80bc05202200f805c02400e8f83e015c0a804001e40e407101f00ec06e02f01480880240110077f03700ec07003701800bc054026010007c03a016f804001e40ec07403400f8070037019009802d10048013c092030014808002200ebc02000fa07902f815c06ff40f407903b01c40d805801e00e2b00d805e01f00ec06002d010007c03a0160064001fc0f407602f00f804001f00d005b880ff079037c1a80be05c0298136092bc82b007803001680a804001d00d0032400a003c018008003a01a00a004401c00c8f02780fe04f01f00bc04001f00d5041f00b704c02000f206802c00e006e02000cdc01e008003881b80a004902080a6f00f804001f40f207102c01240713a03f81f407c03c01d80bc05a01f00ee782f813e09a04c82581234006002000fe04101e00dc04140060020008203c01b808003f6007002000fe06102c013c092020fc07003741b40d404e7e833415a0a304666830415a0a3048ff03e01ee0e606b7203501980c805a02b0150044012e405a02b015004401200500180095f03901680ac0540095640e405a02b01500255103901680ac05400951c0e405a02b01500258101100480140060025e40e803c01c00c80480148c81d007803801900900294103a00f007003201200523a07401e00e006402400a4301f98328095fc0f3c18c046f4074a0be05e00f8079e70e8c17c0bc01f00f3ca1cf82f817803e01e79c3a505f00fbcc1d182f807dd20de41700b201c00cba21bb82e016403801973c37305c02c8070032e906f60b20196f034f05500aa2d10c41b805cd386460a60520098049a70c9414c026d2814c026,0x181317af1756170c169b15ea1546152e14cb144e13f8139413251240116710c4102d0fbc0f650ef60e5f0de20d640ce60c5c0beb0b530ae20a7109f3099d093908d50864081b07df07a3076706f80689063f05f505ab0561051704c00469041203bb03890358030d02c202770246021501ca017f0134010300d200a0005500240000) else (0x4b80dc03e01b80c005e02a014eb02781300970434f02000fe07d03b013c07c03b010007c03a00ee205f826c0fe04001fc0f4067020805bb817c0af055029811d9809c0480234114084a804c0124070030014809804802000c8058029f40e206801d80e006e02f01680a7801bc0c005f027c13809a04c0258041c409b017c0ae04101346013005802b80e006e02000c8052c00e004001f40c205e02c008003bf808003e81b00aa03c01d808003e01da081f40ca03c01c00c805a014be04e81f808003e81e80e803e01e00ec05402100ede01f008003e81e40c205701c00def80fc04001f40e806102d80f00777807c02000fa07902c015c070037be047013808003e816c07803b01000768203c01d80c005a02000e8068017a00cc050027012208e0450220109fc0e006f83681ac0ced620f38e01840aa03b00f8077701780a004e82681191004801c40c203000f804401c00cbf03f80fe07903881b80bc03e01bd0018007102080f807803801078030010007103701b00a004101f00f0070030a0030017608002080f8076038008df823c0fe05d82dc10007f038813c076037010007fe41e20e106f03701400919e04c017809203e01d80dc04001f00e8066fc0fe04001fc0f405701f00dc03f0007f03d015c07c037010007c035780b005682a814808cae05401a007c03b01c00dc06002f01680a401d6004001840bc05c02481140410007903b01d00c205e02e0160070020f804c02000f207603a016007002000c8058029c00bb04e02000fe07603081780b805801f00ec04001d00a7002000f207603081780b005501c008003bc141e7760a804001fc0f207101d80dc05e029fe05b827810007f03e8184076037010007c03bc406082ff88033e2038015c080038818006002f00fd0018008002080f80760380187101c00ae04001f80e206001800bc03fba8d320d7fd06a82f01700b20520267761a641b40d606a5702000e206e036014007c030017809801d7c04001f40e806c02e00f2a013003801800a404c02000c805800b7e04001fc0f407103380f806f3805c022009004001e00a00300126c06f03380f8070037019005b7017809d04c82441194103c8154078038019009003b7c04001f40f407103280f38813608f015c070026010007c035c4057027006002f016807c03a011,0x1a6319ff19c3192c18ae1865181c178517161699164f15de156d14f0148c13e7137613051294121611a5113510ec10d4108a10410fd00f5f0efb0e640df30d4e0cf80c6e0bfd0b8d0b440aad0a4909cc0935087707ed07d5075806c1069e0688061705b30535051004ba047b03f1039a031d02b9024a01e6019d013900e200710000)))) else (if page < 20 then (if page < 18 then (0x3901a80c8037014809c02400a0025f02580bb04001f40e203c01d80c005a01bbe02000fa07903580f007602de2050410007d03280f006002d9601f40d603c01d80c005a024e204d80b2057020809af008003e81e40ae03801b8066f011807c02dc10007902c00e006e0250100066f811c07e02ec13808003e817007803b012808003b7c07e02000fe07d03a01b007803bbc02000fe07903a01a0070037dd869902d01580a90105181f00e0060009c602000f607a03841780b805902b814607801b80b804001fa083e81c20d605e02e015c0a304c82000fe07903b015809204101e00dc04001a8f02780fe05701f00dc04001f00d7410b803e81e80e106b02f014608003f81f00f2072024810405fc407f03e01c20d906402fc1700b70518264091fa0f107083641900b70518120083f40d906a02f81780bb05c02dc14609dfd07d83d41b20bb05b828fec1e80da06c83301900bc05d82e016e0a3ff07c83841b20bb05b828f8a0b701bc001fe0fd07083681760b705181f80f90007f83f41f00f107083641900bb05b828c0fc07c0304001fe0fa07083681a80be05b828c0fdbc0c105d82dc14609f04c8220031820be05c02c013e09d02079037c1a80b8050026c13209404957e049022810c084aa808a0430210009b00b8050026412c0948003e41c20de06683141820990304001820be05802741333c09c02f017007c03c010007c03a01a0070033fc1e40e106f8350125fc0c004001fc0ec06e02f010407c03c01c00c23809c03e813407802d01000740290007e83e81e80cd06282f3821abc1c00d402f815009e01fb003800fa07103081600a002000ef141620a10277050797141f40be05d82a812b7804001f40f207603400e3821acf201500980448218109e20cf05f02bc1540a604fc7813c06102780f804001f00b0046000fd07a03c41b80ad8003841bc0d506803178810007883041700ad02071015c07601800bc05202000f80580232e01f00dc06002f01500a401dc408003c41a00ac054010405e02d01480838810007c83c81e20e10548290122070e204001e20d005802b00e4070026810405e02d011008003a012a803f81a009e03e01d80e006e03001780b4053b80d803c01d80dc06002f01680a78804101ff02358f1018a045e2047807c02000f806401c00b,0x1a4219d3194818e41880181c17d2176e16d6163115c0155c151d14d31414131412a311d5113d10cd10500ffa0f700f1a0ef70e790dc70d490cd90c830c130bd40b950b4c0adb0a9109fa09b1091a08a9085207ec077b074b073306e90692067a063105db056a052004d6047f0401039d0312029401c8013100c2009f008700640000) else (if page < 19 then (0x3401400910470230111a00b0050024411c08cb0050024411c08c0444001e20ec07403401610007883b81d00d00584001f20f4074036017190098048022410c0848003fc1ec0ee06f02fa000ff07d03b81bc0be8003fc1f40f606f02fb7817c0a004f825811d7c0a004f826812c08ede05f028013e09a0476402a01200890430212e01600a90530290111d00b805802a414c0a4f807803a41cc0e40647803a41cc0e406402a3e01d20e6072032015150098048022410c084fc07803b41d40e40667e03b41d40e406602b3b01780ad0550290119d80bc05802b41540a4cc056027011a08a04256027012008d0450213f01e00ed0750390159e00ed07503901980acd80608274132088fd07d03e41b80c18003f41f40ec06e440120050016808002200e004756381828ee702480457f05d827010007d02a80ec04001dbf02000fe07a030815c07c037e060f2011c7013806102d80ec04001d00a5f810007f03b01840b603e01dc001f40f405501d808003e01d8e02700fa06101d808003e01d00cfe02000fa07a036015407803801900900337c07e02000fe07d03d01d009a03be203841820b002047007601f00e80640191804c01600700310148094040019bc02000f2071033816006fd00d8068032418c0c49c04001fc0f207203081600a003e01d80dc04402000f8074024011bf03f810007f03d019c07c037017df81fc08003f81d80da06b01f00eee7024e5807103580f00760300168093c41dc0be05d82bc15a0a60177f02dc10007f035810407c03b01b80c005f7e04001fc0fa06701f00ec06e02fc005d827010007d02a810407602000e806af808003e81cc0b803c9600f0076030016809002200b8f00f806e02000f80680220078f027807c02000f805801a00b9d04b00f403e01e00ec06002d012002efc0fe04001fc0fa07603700f80774105d82000fa07102080ec05a015,0x1582153914f014a7145d141313c91380133612ec12a21259121011c7117e113510ec10a3105a10110fc80f7f0f360eed0ea40e5b0e120dc90d800d440d080ccb0c670c420c1d0bac0b480b230abf0a5b09f8098708fd088c084f08050794073d06f4061c05ab053a052204be045b03d1036002d6028c022801c4016000e200710000) else (0x4600b003801000640280088c016007002000c80580299e0c9058028013209104747007802000e806802800c8e017007802000e80680291c02e00f004001d00a003220050018008002200c0045b82bc1520a40488222b815009003881040630007d83841b60d80504001fa0fa07a03b01770007c83d81e80c905c4001fa0f406e033415b0007e83e81e80dc05df082f813e09a04b023b701780a004e82681299c0ae048023c114086f007783a81cc0ce0574001c20de06e03401410007083781b80d80684600b002000c80580110107e03e01e00e00606e02f014009d04a0232020fe07c03c01c00c0fe07783a81cc0ce0577f03c01de0ea07302ba000fd07a03b01b80bcce057027811e08a04357027812008f045021bc01620ae05602a0121d00b80548298148088ec06e034019a0ca0627602c015a0aa0520233c01800b105602a0121e00c005882b81580a8a301980ac04e023801b701a00cd0650310119d80dc068033419408c8003e41ec0f407402e2000f907b03d01b00b8be02000fa07a0360173e81bc0dc06d8328135fe0fa07b03b81bc0befd07d03d01d80dc05e4001fe0fa07b03b817d0007e83e81e80ec05e4001fa0fa07a0370179f00e006c83581a8098f806c83581a80c804c7c03801b20d606a0323801b20d606a0320131700a004c82581280889401a00600290130022f008003c81d80d0058e006e83681a80cc04e6f02f813e09a04b023af81600af055029811ddc0be05802bc1540a68003c41dc0ec0740343f81c00df06d035813d2c03600c005a02a0067403601a00c906302236017009904b0250111a00b0050024411c088,0x12b71260120911b3115c110510ae1057100e0fc50f7b0f310ee70e9d0e530e0a0dc10d780d2f0ce50c9b0c510c070bbe0b740b2b0ae20a980a4f0a0609bd0974092b08e208990850080607bd0774072a06e00696064d060405bb0571052704dd0494044b040203b90370032602dc0293024a020101b8016e012500db009200490000))) else (if page < 21 then (0x15007903b01d00d005801c00c005202601260014008203e01e00e00600200088030011f808003e81e80e806102e01600a003c0107002000f207403401840bc05802800e00410007903b01d00c205e02c01400700208002080f80780380168074034014008d841f808003e81e80b803c01000740350007f83e81dc0d406782f816e09203f5040fe07d03d01e40c203e01e00dff810007f03e81d80c203b00f8076000f2070835019e0cd06082641256004001c40c205e026808003bbc0da051828013e09c04b023a000e106f034019a0a30500266f008003c81d00ae03800bc600c205701b8080032014b002000c205c02b81400412e03700f806002f013002e3805c01e008003a014005c700f605b01e008003a0148003b41c20d806683141411c03e818404001d00a0032000e106082f81760990204001fa0f4078837019a0bc8c016007001900b00500114803401600a00490220022bc07e030017c0b40560275400e00510270130090010a401a00b005002481180117804001e40ec07402c00e2b007802c81580a804800c5f810007f03d01d80dc03ebe02000fa07a03a01b00797c04001f40f407402e00f2f807d03d01d00d805c01e4700b803c00e806802800c9701b807c030017809801d6004001840bc0580280082c008003081780b805802858010006102f01700b0020b002000c205c02c01400412803400e005202601200225006801c00c00520260124b00d803c01800b40540249601b007802d01500900192c01e00c005a02a01200325006801c00c00520240044b00d803c01800b404800cbc01e40ec07403401600717804001e40e806802c00e29806c02e014009a04a0064400a00200088038018008c002040fc07c03801800817e04001fc0ec06e02f00fa3c05e01f008003e0160074780bc03e010007c03400eb801c40dc06c03401400617004001c40dc06c0340142e008003881b80d80680185c010007103701b00a00308f00f804001f00d005801d1002800c004001100700223805c01e008003a01a0064400a0030010004401c00c,0x1799170f168515fb157114f4147713f9137b130a129a122911c5116210fe10a710500ff90fa20f4b0ef40e9d0e460def0d980d410cea0c930c3c0be50b8e0b370ae00a890a3209db0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (if page < 22 then (0x4a006e03001680a404c008be02000fa07403881ac077820be05d82a41400910206082f81780ad04c82440812c01e00c005a02a00e80165004901c00c005202601247007802000e80680220058e02700b804100e80680331e027810406e01f00d0066f008003c81d80e804901c5e00fe07d03c812407003788012406002000880380197903b01b80d0067023009afa07402e01600aa04400a4740f405e02e016c09401a8f81d80bc05802b811802d4103b01780b0057023005a8207402e01600aa04400a4700b803b010007c03a014b001fc0e206102c013c0411c03e816c07602000e8052f808003e81d00c204d016df80fe07d03b017808203b8003841a00c5051827c133fc0f805f02e016e0a301b47004a02000e803c017b00c1050026412c088fa070836c19e0cd04d4001e20ee074034015b7c04001f40f405c019fe83e81e20e106681f3c417c0af051827c123fa0f4078838419a0bbff07e83b81bc0c105df102000c105e02e0141c403f81f40e202f016c7005a02000e806800b700ad0548298122088be01fc0fa07103280ef341780ad05502a4123a00c1054826412208ce203fc1f40f9077037a000f1077033415a091f106682f015a0aa048f102000c105c02440810007e83e81f20cd05dc001fe0fd07a03341774005d820008203b0105e00fa07903081240531802c010403a0190047f83f41e80e106d82f2000e106d833c19a0a08003041760af05481030413e09904b02501110007e83e81d80b9df04f027013608ac104e826412c088fe07e03ec1d40dada04f027013608ad404e026012a0848003fc1fa0f406e02ee5c11e05b82b80dc03701800bc04001f00d003af011805b826010007903401600700370100066000fe05c02080e006e0300100074034014,0x143f13e81391133b12e5128e123711e01189113210db1084102d0fd60f7f0f280ed10e7a0e230dcc0d750d1e0cc70c700c190bc30b790b300ae70a9d0a530a0a09c10978092f08e5089b0851080807be0775072c06e20698064f060505bb0571052704dd0493044a040003b6036d033002f402b8027c0240020401ba0122008a0000) else (0x3811b0c2f80ff07d837c19e0bb057028c10007d03d01d00ac03c0177102f817808003fc1e00ae05182000fa07901771028210007e02b814607f03c810405d7e0b9e0f105c02c414c0a400c8044013c506a82b814602eba00ae04800b8044010d600ce057013805dc509d01e807c03c01d80dc0350007f03e41e80e106b02d81335f81240238e013407803b010007403200be2047808202000f806803200ee203040831804c016008201d00c805be41920b80548298132096ff07e830417c0b70580102500a803400dc05e02d014ca00e206701b80c00520248003fc1e20ec074038419f7c07e02000fa07a02a80763009802c00dc03e01d00cff03f01f00c005182181031c03e815407602000f8077880ae01780b403e01d008c700fa05501e008003a01a9400dc06002f01680a40117c04001f40f206c03580ee3804d01e008003a01a00a7c83241520a605202200511c02e00f003e01d00a0032800c004001040760370184b00fa07101d80bc05a029,0xb820aa70a0f0991091108d40888084907e50781075c06f806940671061a05c4056e051704c00469041203bb0365030e02b70260020901b2015b010500ae00570000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1440 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<7262 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank) i else 0x40000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000008800000080008000080040080000000124100000004000001000400000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7263 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7263 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7263 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7263 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7263 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7263 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7263 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7263 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7263 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7263 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7263 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7263 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7263 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7263 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7263 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7263 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7263 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7263 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<7263 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<7263 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<7263 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<7263 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 32, refAt (1408+i.val)<7263 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1440) : refAt i<7263 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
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
    · by_cases he17_20 : i<1280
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
      · by_cases he20_21 : i<1344
        · have h := seedPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<7263, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1440) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7263, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1440
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4510071c0f8c01c701d70071c221c01c701130071c2cdc01c703e70071c188c01c704c10071c1c2401c7093f0071c221401c706e70071c1b8401c706d90071c1ddc01c706c70071c0f7401c705b50071c24f401c706c50071c1dd401c706d70071c1b7c01c706e50071c1bbc01c705b10071c16bc01c705b30071c230c01c706bb0071c170401c705bd0071c02e401c700b70071c02ac01c704bf0071c107c01c707730071c08c401c705e90071c179c01c705dd0071c131401c704670071c1d6c01c705430071c038401c700e300a4c0394029304b300a4c1d5c029304c700a4c0ab4029302ab00a4c0f440293024f00a4c10040293038d00a4c1d04029304c300a4c0524049b05a30418408c608a2023182e0808c60b7e023182dd808c60b5e023184a8808c615520231841c808c607f6023181b5808c60976023181e4808c60462024d82628093608ce024d8544809360a86024d80b1809360b9e024d84fa8093607fe024d80f08204a046f0887011bc2cdc046f040f011bc0f9c046f0623011bc1304046f0709011bc24fc046f0885011bc1b9c046f06e1011bc1b64046f0777011bc1b1c046f05b1011bc16d4046f05af011bc16cc046f08c3011bc1aec046f03dd011bc24f4046f05c1011bc16fc046f05bd011bc0b84046f04b3011bc0ab4046f024b011bc0934046f0757011bc17f4046f00e3011bc12d4046f0237017dc123405f700ab017dc1dcc05f700e9017dc2b3c05f703a5017dc1774057d02e181f180b86110e02e1859b80b86081e02e1831180b86098202e1838480b86127e02e1844280b860dce02e1837080b860db202e183bb80b860d8e02e182d880b860b6a02e182d780b860b6602e1846180b860d7602e181ee80b86127a02e1830e80b860b7e02e1807380b8601c202e183ab80b86096a02e1811b80b86091a02e1805c80b86016e02e1805580b86097e02e1820f80b860ee602e1811d80b8604de02e182ee80b86155202e184fd817ba046f03e3011bc188c046f04c1011bc1c24046f093f011bc2214046f06e7011bc1b84046f06d9011bc1ddc046f06c7011bc0f74046f05b5011bc24f4046f061d011bc16fc046f05bd011bc16ec046f05af011bc258c046f0961011bc08bc046f0225011bc17bc046f0b35011bc02c4046f0773011bc1774046f0951011bc08dc107100e98443803a607ce00e98311803a6098200e98384803a6127e00e98442803a60dce00e98370803a60db200e983bb803a60d8e00e982d8803a60b6a00e982d7803a60b6600e98461803a60d7600e982e0803a60b7a00e98468803a6055a00e98155803a6049600e981c6803a60eae00e980748131a03af03e700ebc188c03af04c100ebc1c2403af093f00ebc221403af06e700ebc1b8403af06d900ebc1ddc03af06c700ebc16c403af05b500ebc16bc03af05b300ebc230c03af06bb00ebc170403af05bd00ebc0f9403af056100ebc155403af055f00ebc130c03af04b300ebc114403af02ad00ebc0aac03af024b00ebc0e3403af075700ebc03a4098d00bd825b802f60c4600bd8260802f60e1200bd849f802f6110a00bd8373802f60dc200bd836c802f60eee00bd8363802f607ba00bd82da802f6127a00bd82de802f60b7600bd807b802f60cc600bd81f2802f60ac200bd82ae802f60abe00bd81f1802f6098600bd83b7802f608a200bd84b1802f612c200bd8112802f606ce00bd859a802f6017a04be808bc1704022f05bf008bc0af40969011382078044e081a0113808b8044e022601d7825d8075e0cae04b880a9c187402a705af00a9c103c02a705ef00a9c0bec02a70b1b00a9c25e402a7070700a9c0b540e090065837d801960ab600658262801960b460065810a80196039600658576801960972006585228019607de006584528019607f2006580f48019616760065826380196167a006583118019609820065838480196127e00658442801960622006585998019602060065844380196080600658373801960dc20065836c801960eee00658363801960b62006582da801960b5e006582d98019611860065835d8019607ba0065830f801960c56006580a98019610c2006583ee8019611e60065853180196097a0065822880196063a006584c2801961242006581138019615a20065859a801960eae006580328075e003e0a1280a9c0fbc02a704c500a9c168c02a706ff00a9c159402a7070100a9c1bf402a706fb00a9c0f7402a705b500a9c24f402a706c500a9c1dd402a706d700a9c1b7c02a706e500a9c147402a7062300a9c130402a7070900a9c24fc02a7073d00a9c052c02a704bd00a9c0c7402a7092100a9c104402a7034100a9c22dc02a7034d00a9c0b8402a7072900a9c12ec02a7015300ebc075c14790341831180d060c3a034182da80d060b5e0341844c80d0613b2034182fe80d06068205ea80a5c14740297073d00a5c168c0297056500a5c1bbc0297014b02cac217c0b2b074102cac17cc0e510311810a80c4603960311826380c4603d20311859e80c4602160311838080c460dfa0311816780c460df6031182ad80c460b460311837f80c460aca0311831180c4609820311838480c46127e0311844280c460dce0311837080c460db2031183bb80c4607ba031182da80c46127a0311836280c460eea0311836b80c460dbe0311837280c460fe60311828e80c460c420311830f80c460c3a031181b980c46167e0311845280c46148a0311857680c4607f20311825c80c460622059584bb816561316059585638165607c6059581fd816560ee60595858581656147e0595847c816560e26059582028165603ae059583958165614e205958396816560be2059582f9816560b2a08f58394823d611ea073c859fc1c04167f06fd059fc0b3c167f05a3059fc1bfc167f0565059fc1bec167f03dd059fc16d4167f093d059fc1b14167f0775059fc1b5c167f06df059fc1b94167f051d059fc188c167f04c1059fc1c24167f093f059fc1004167f01b3059fc269c167f0971059fc1014167d) (ReplayFast.packedGroup 4 0x5b30071c230c01c706bb0071c0f7401c7093d0071c187401c705c10071c16fc01c705bd0071c16ec01c702370071c114401c700e30072c1dbc01cb09630072c258401cb03c70072c08bc01cb03f90072c12e401cb05ef0072c25cc01cb00e500a4c2ac40293077300a4c02cc029304bf00a4c0d9c029304c300a4c0534029301490118c039c046307c30118c0384046307570118c131c046304b50118c0b04046302bf0118c0984046303a10118c2a240463063502e7403960b7600e582de8039607c600e584b08039612c600e5811780396097200e581fc80396078e00e580eb8039607ce00e5831180396098200e5838480396127e00e58442803960dce00e58370803960db200e583bb8039607ba00e582da80396127a00e58072808c60ee602318059808c6097e023181b3808c60986023180a6808c6029202318070808c6096a023182f0808c60bbe02318262808c608ce023182d1808c6153a023180dd82872029305c100a4c16f4029304b300a4c0ab4029302ab00a4c0f440293040100a4c275c029301bb04ca403960c3a00e582d780396110e00e5820780396166e00e582f78039607ce00e5831180396098200e5838480396127e00e58442803960dce00e583708039607ba00e582da80396127a00e58362803960eea00e582e0803960b7e00e582de803960b7600e5811a803960bba00e584df803960eb600e581b68039601c200e58072805260c7a0149825980526098e014981c680aaa01c7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb370071c103c01c703e70071c188c01c704c10071c1c2401c7093f0071c221401c706e70071c1b8401c706d90071c1ddc01c706c70071c16c401c705b50071c16bc01c7) (ReplayFast.packedGroup 0 0x5ec12dc017b00bd0071c075c01c700f50071c0f8c01c708870071c1c1401c7))))
def a0 : List (Nat × Nat) := [(50,0x71028210007e035815c0a303c81d808202e), (94,0x14006002e015c0a304000f005c020), (116,0xf905c02dc15c0a304c810407e02e), (137,0x1c5057028c0aa02e), (139,0x3e81780ae051826807402e), (165,0x3811abc2f80fc06b02000fa07903081640ac03b), (169,0xe284001fe0f107403841ba0d406803201460a1), (235,0x15c0a302080fc07202e), (1439,0x1c40be04001fe0ee06782b814608003e81e40ee02e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51007dc05f401f709f3007dc19a40c9d00e7837e8039e071e01488034c12f400d306250034c131400d304670034c057400d3056b0034c0f7400d306230034c130400d307090034c24fc00d308850034c1b9c00d306e10034c1b6400d307770034c1b1c00d30b350034c189c00d305cb0034c16d400d300fb0034c01a401cf05fd0073c078c01cf00e700bcc1bf402f3038f00a44039e07ba00e783118039e098200e783848039e127e00e784428039e0dce00e783708039e0db200e783bb8039e0d8e00e7859a8039e078e00e781ed8039e0c4a00e782628039e0c4e00e783608039e0d7a00e782da8039e127a00e783628039e0eea00e7836b8039e0dbe00e783728039e087200e782d98039e0b6200e782d78039e081a00e780898039e01ea00e7832b8039e0e4600e7825c8039e12ca00e783948039e028200e780b38039e01ce017981f1805e611560179814c805e600460179825f805e6140a0179810b805e602f208348073c189401cf04c50073c172c01cf05bd0073c16ec01cf09610073c0e6401cf03670073c0b6c01cf04bf0073c155401cf00e70117c086c045f067f0117c0604106901e382338078e07b601e381ec8078e0c4601e382608078e0e1201e3849f8078e110a01e383738078e0dc201e3836c8078e0eee01e383638078e0d8201e3835e8078e07ba01e382da8078e127a01e383628078e0eea01e3836b8078e0dbe01e383728078e115201e3821c8078e0b7e01e382dd8078e0b6601e382d88078e0b5e01e381f38078e104a01e381698078e05a201e380898078e01ea01e383818078e0e4601e380118078e115e01e383948078e008a01e3845c8078e079201e380098078e10720772807dc16f401f705b1007dc16bc01f706fb007dc009c01f70119007dc195c01f702d1007dc0e4401f7065904b2401a60bee0069825e801a602ba006981ed801a607b2006981ee801a60b6a0069849e801a60d8a006983ba801a60dae0069836f801a60dca00698311801a6098200698384801a6127e00698377801a600d200fb808a803ee01f601e383a08078e022601e3837e8078e0dfe01e380a48078e071a01e382638053604020826807dc00ec01f5011582e0804560b7e011580798045601da0115826380456096a011581d280afa01f7016b007dc057401f700fb008ac1bf4022b06ff008ac0524022b0043008ac0e34022b0651008ac131c022b005b008ac078c0cf900fb80b5803ee0c4600fb8260803ee0e1200fb849f803ee110a00fb8373803ee0dc200fb836c803ee0eee00fb8363803ee0d8200fb835e803ee087200fb82da803ee0b6600fb82d8803ee0b5e00fb807a803ee0cae00fb825c803ee028e001a8034c12f400d303db0034c188c00d304c10034c1c2400d3093f0034c221400d306e70034c1b8400d306d90034c1ddc00d306c70034c1b0400d306bd0034c0f7400d305b50034c24f400d306c50034c1dd400d306d70034c1b7c00d306e50034c1bbc00d308a90034c10e400d305b30034c16c400d305af0034c0f9c00d308250034c0b4c00d301130034c03d400d306570034c1c0c00d307410034c12e400d308af0034c00ec00d30147000d4019e0c4a006782628019e0c4e006782e68019e0b96006782ec8019e0c46006782608019e0e120067849f8019e110a006783738019e0dc20067836c8019e0eee006783638019e0d820067835e8019e07ba006782da8019e127a006783628019e0eea0067836b8019e0dbe006783728019e0dde0067821c8019e0c3a006782d98019e0b62006782d78019e07de0067819d8019e067a006781948019e0736006781ce8019e07260067825e8019e0972006782fe8019e0232006780a48019e081e006780898019e01ea006782f78019e0e820067801d8019e02d6006780348019e07ce00678033803ee022a00fb8233803ee0ad600fb80ae803ee003600fb820f803ee04f200fb8318803ee0f7200fb8246803ee0ee600fb82ab803ee01f6014d8434805360c8e014d810d80536025a0702807dc060401f7017f007dc284c01f70023007dc1c0c01f7021b007dc02ac01f5001b80a08006e0c8e001b80bf8006e0ca2001b85098006e0082001b800d81c6a022b05cb008ac019c022b04b9008ac1734022b05d9008ac188c022b04c1008ac1c24022b093f008ac2214022b06e7008ac1b84022b06d9008ac1ddc022b06c7008ac0f74022b05bd008ac16ec022b05b1008ac16bc022b0277008ac2a3c022b0347008ac0f1c022b09e1008ac274c022b03d5008ac0f24022b0233008ac1944022b0b35008ac2594022b0057008ac0504022b0961008ac0f8c13e5006780338045600c60115820f8045608ce0115811980456068e08088034c12f400d3014d0034c01a40229014d807a80536097a014d81f7805360bb2014d8311805360982014d838480536127e014d8442805360dce014d8370805360db2014d83bb805360d8e014d8360805360d7a014d821c8053607ba014d82de805360b76014d82da805360b66014d82d8805360b5e014d80a6808be08ce022f82b5808be02ba022f8117808de04f20237812e808de166a023784e1808de028202378246808de0c8e023780c0808de02f202378118808de0e060237816d808de0046023781f181f7a046305570118c039c0463021b0118c02dc01f5022f82b5808be05be022f816c808be07c6022f82aa808be01ce022f810d808be01f6022f80c0821a2029b05d900a6c09dc029b08bb00a6c0d1c029b02d900a6c0f8c029b09e100a6c1554029b00e700a6c159c029b021b00a6c03ec029b03d500a6c040c0ca1014982e0805260b7a0149837e80526104a02ae808cc1704023305bd008cc0aa40965011581ed804560e0e0115859b804560bb201158311804560b6a011585358045605b20115825e804560bc6011580318119a004f05c10013c16f4004f02ad02594008e00460027801381c6a01eb040f007ac103401eb0115007ac046401eb04b9007ac195c097500e5829d803960a52071a8071c150c13f1) (ReplayFast.packedGroup 3 0x5783728015e0dde0057821c8015e0c3a005782de8015e0b66005782d88015e0b5e005782078015e02260057807a8015e0bde005783a08015e16460057801d8015e091a0057807d8015e07ce005781698015e0e06005780118015e113a0057802b8286201f7003b007dc0f6401f70115007dc03ec02f30a5f00bcc060402f3017f00bcc08c402f3089d0381403ee07b200fb8334803ee043600fb84f9803ee0e0600fb802b8227200a304670028c12f400a303db0028c0f7400a305b50028c24f400a306c50028c1dd400a306d70028c1b7c00a306e50028c188c00a304c10028c1c2400a3093f0028c17f400a301e30028c039c00a301130028c1c8c00a307290028c059c00a300450028c280c00a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x51838480146127e00518442801460dce00518370801460db2005183bb801460d8e0051813c80146166a0051831280146098a00518233801460ad60051825e8014602ba005180348014609760051809e80146002a005180288015e0bee005781ed8015e07b2005783608015e0d7a005782da8015e127a005783628015e0eea0057836b8015e0dbe) (ReplayFast.packedGroup 1 0x1460bb2005182e5801460c4e005182e68014600ce0051845f8014604f60051813b801461306005181e38014607ba00518311801460982))))
def a1 : List (Nat × Nat) := [(13,0xb00092045021810806102f01700b004901f008003e01d00b0048022004), (17,0xb00092045021810804f00f804801e004), (19,0x2f81700ae051825806c02e), (40,0x7141f20f506082b814609904b00dc05c01f), (51,0x1f20f506c830415c0a304c825805c01f), (113,0x47007802000e806803200c), (114,0xb00092045021810801b009003c012004), (115,0x7101f20d706082e0146096), (122,0x1c5057028c05c005), (138,0xdb05f02f015c0a301f80dc05c01f), (140,0x3d81700ae051825806c02e), (164,0x3880f606082e0146096), (166,0x3f816e09e03f81f40c203b01b808003e01d)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb83078264a016b03fb005ac2524016b0839005ac0b54016b08ab005ac1c1c016b0023005ac2804016b0127005ac06ac016b0a1b005ac04a4141d004582ec8011600820045826280116077e004580288011612ea004584d88011601ea004582078011600ce004582338011600d20045825e8011600c6004582e0801160b76004582f2801160b9e004581e7801161032004583118011609820045838480116127e00458442801160dce00458370801160db2004583bb801160d8e00458360801160d7a004581ee801160b6a0045849e8011608720045830f801160c3a004582df801160b7a004582d9801160b62004582d7801160972004582f78011611620045820280116008a00b58528802d6139600b584f3802d6097e00b584ae802d605fe00b5817c802d60ee600b5809f802d6155e00b582b4802d6166a00b58009802d6016a00cb80658033604ae00cd84b180336115600cd816880336004600cd83e88033607aa00cd802180336058204b48065c032c1595004581ee801160b6a0045849e801160d8a004583ba801160dae0045836f801160dca00458089801160e460045807a80116081e00458031801160c4600458260801160e120045849f80116110a00458373801160dc20045836c801160eee00458363801160d820045835e801160872004582d9801160b62004582d78011607e60045817e80116068a004583dd801160bfa00458394801160ee6004581c580116071e004580b380116008a00cd82b480336098e00cd82598033613ee00cd80798033600b600cd857180336142200cd8328803360a7a00cd801c81c6a019703c70065c12e4019703f90065c1794019700670065c119c019705d90065c188c019704c10065c1c240197093f0065c2214019706e70065c1b84019706d90065c1ddc019706c70065c0f74019705b50065c24f40197061f0065c187401970a510065c272c019709e70065c12fc0197095d0065c0fec019707730065c04fc019702250065c09f401970b350065c0b5c019700130065c02d4019702230065c27cc019701ab0320401a60bca006982dd801a60bb2006982e0801a61032006981df801a60c3a006982d7801a604f60069819d801a615960069855d801a612ea00698207801a605da006982f7801a614ae006981a48272a008300510020c019c008304670020c1764008303d90020c188c008304c10020c1c240083093f0020c2214008306e70020c1b84008306d90020c1ddc008306c70020c1b04008306bd0020c10e40083061d0020c16d4008305b30020c16c4008305af0020c010400d304bd0034c09ec00d303c50034c0cec00d308bf0034c2b2c00d309b10034c25d400d305c90034c16e400d304010034c2aec00d3040f0034c03d400d302ed0034c17bc00d308bd0034c29ac00d3060b0034c22dc00d30a910034c2ccc00d307070034c17f400d30b2f0034c131c00d300230034c018400d300e90034c080c00d309ed0034c21ec022d006782ec8019e0b82006782dd8019e0bc6006782db8173a008303f70020c0144008305d90020c0f64008303dd0020c16d40083093d0020c1b14008307750020c1b5c008306df0020c1b94008306230020c1304008307090020c24fc008306ef0020c0f5c0083015d0020c018c008300410033c0edc00cf00670034c010c00d300690065c2cdc019701130065c0334019704b30065c03b4019700cb0069c26c401a709e90069c0fbc01a703290069c12e401a707410069c05ac01a7003b0069c194401a7017f0069c191c01a708690069c04b401a7021b03814032e0a9200cb80768032e008600cb80318032e080200cb81c58032e0e8200cb80b58032e007600cb83288032e00b600cb80698032e15b600cb82a58032a019b05c10066c16f4019b08d10066c0b2405590069837e801a6071a01488033c170400cf05bf0033c16cc00cf04b50033c176c00cf02c70033c0afc00cf02c10033c0e941515004180318010602ba004182b58010607ae004182038010600a200418201801060bb2004181ec801060c4600418260801060e120041849f80106110a00418373801060dc20041836c801060eee00418363801060d820041835e8010607ba004182da80106127a00418362801060eea0041836b801060dbe00418372801060dde0041821c801060b82004182df801060b76004182d9801060b62004182d780106098e004180b880106040200418033801060dfe0041825a80106166e004180898010601ea004182ed801060b9e00418034801060bee004183a08010601be00418202801060c36004181608010607ce00418162801060966004180da8010600760041841d80106107a004180208033603e200cd80f98033603f600cd838d80336142600cd851e80336158a00cd8297803360a9a00cc806fc0f3c01bf04b5006fc176c01bf06ff006fc0f6401bf05bf006fc229c01bf0117006fc0f9c01bf02c5006fc0f5401bf04b3006fc27dc01bf005b0470401a60c42006982e0801a60b7e006982d9801a615160069854680af200cf04c70033c080400cf01710033c018c00cf015d0033c15ac00cf03d70033c101c00cf05d90033c0f4c00cf04c10033c10e400cf00430033c03c400cf00570033c074c00cf04010033c24c400cf0a730033c046400cf01490033c193c00cf0a310033c20ec00cf040d0033c2cc400cf01210033c290c00cf00df0033c079c00cf085b03d7401460bb2005183118014609820051838480146127e00518442801460dce005183708014607ba005182da80146127a00518362801460eea005182e6801460c4a005182628014600ce0051845f8014604f60051813b80146097a005182338014600a200698259801a6004e0069808c801a6058a00698164801a60802006983ad801a6098e00578100829b200a305cd0028c176400a300670028c22fc00a302770028c119c00a3027b0028c12f400a303db0028c189400a304c50028c0f6400a30051002bc1bf400af06ff002bc052400af038d002bc0534098d) (ReplayFast.packedGroup 3 0x20b005ac20ec016b013f005ac1924016b0401008c4011601ea004582078011600a2004580338011608ce0045802080116098a0045803480116097a00458031801160bca004582dd801160bb2004582e0801161032004581df801160c4600458260801160e120045849f80116110a00458373801160dc20045836c801160eee00458363801160d820045835e801160872004581ee801160c420045830e801160b7e004582de801160b6a004582d9801160b62004582d78011612ea004581fc80116008a00b5832b802d6164600b58176802d606ca00b5825d802d6091a00b58565802d6097e00b580ad802d604f200b5809d802d6166a00b5843a802d6002a00b5805d802d6016a00cb84d28032e1396))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6230022c1304008b07090022c24fc008b08850022c1b9c008b06e10022c1bbc008b061d0022c16bc008b040f0022c044c008b0045005ac0fbc016b033d005ac0ca4016b04b9005ac17bc016b05fd005ac1d04016b08b1005ac0e8c016b0345005ac0e7c016b016b005ac1014016b075b005ac2944016b04c7005ac010c016b00f1005ac12fc016b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4bd0022c018c008b05e50022c16ec008b05d90022c1704008b08190022c0efc008b03dd0022c16d4008b093d0022c1b14008b07750022c1b5c008b06df0022c1b94008b) (ReplayFast.packedGroup 0 0x8b00510022c019c008b04670022c0104008b04c50022c01a4008b))))))
def a2 : List (Nat × Nat) := [(32,0xf906082b814609904b01f405c01f), (34,0x1c507c830415c0a304c825805c01f), (43,0x7f01fc0fa07603080ec03e01d), (51,0xf4060828c13a099)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1218311804860bfa012182df80486022e01218161804860c1e012182028048604e20121813380486074a0121830b804860c26012181d18048607e2012181e88048607b6012181f7804860dfe0121837d8048607ba0121849e804860b7a012180788048601d6012180908051e0a06014782808051e08b60147821f8051e09fa014782348051e084e014782ac8051e024e014783848051e0102014780688051e03be014780f78051e127e014783ff8051e0e8a014783f98051e0dca0147836f8051e0dae014783678051e028e014f827d8053e112e014f814c8053e1672014f82548053e161a049680a3c07fc028f0ab300a3c2bf4028f019900a3c19ec028f0b1900a3c1ed4028f05830520404860dfe0121837d8048601d6012182e0804860e02012182ed804860dfa012182e8804860b760121806f804860b5e01218544804860b9e012181ff8048607de01218411804860c420121830f804860232012182b1804860242014780bd8051e0252014782318051e0a2e014782ac8051e0a86014783d28051e028e014f84e68053e0a12014f856c8053e09ee014f81818053e05c6030480a3c2c9c028f082500a3c1c04028f05db00a3c1bf4028f05d100a3c0b6c028f089700a3c0a64028f04af00a3c151c0939012980ef804a60dfe012982b1804a6164e01298412804a60e02012982ed804a60dfa012982e8804a605b601298411804a60df6012980ae804a6147a01298100804a6042e01298285804a608ca0129844b804a60532012982ac804a60a8601298258804a6093e012982a381e92024303ef0090c1bec024301270090c118c0243012102324049e0ab2012782a1827f2024306ff0090c158c024306fb0090c03ac02430b270090c2094024307010090c176c024306fd0090c1744024302db0090c0f8c024305bb0090c037c024303ef0090c0f74024305b50090c24f4024306c50090c1b34024306d50090c1b740243051b0090c18840243061f0090c16f40243015d0090c080402430a7b0090c28f4024303e90090c07ec024301eb0090c0794024309110090c24e402430a310090c05b4024301210093c0494024f06ef0093c1d04024f06e50093c1ce4024f06df0093c0c1c024f03050093c1b5c024f02e90093c0ff4024f09cd0093c1b3c024f09c30093c225c024f076f0093c1dcc024f0083043f404960c4601258310804960c3e0125830e80496127e01258384804960b1a012582c8804960e2207308090c0784024303e90090c1bfc024305630090c1bec024305450090c27d402430ae50090c0f24024301250090c220c024309b70090c115c0243055904fe404660b62011982da804660b5e011982d980466118601198311804660b7a011982dd8046608920119820b8046608da0119839b8046608d601198237804660aca01198360804660e120119836380466127e01198367804660dde01198442804660dae01198373804660dbe01198370804660dca0119836c804660da20119807d8046613ae011981e380466000e011984e181dc201f70201007dc077c01f701ef007dc28f401f70939007dc055c0e8100f181ed803c60b7600f1806f803c60e0200f182ed803c60dfa00f182e8803c6104a00f1837f803c60df600f18311803c60b8200f182df803c60b6a00f182d8803c607fe00f1807d803c60c4a00f181c9803c6098a00f180a4803c60aca00f18129803c60c1200f1807880466022e011982fe8046610fa011980ef8046605860119813a8046604da0119820280466074a0119825e8046608ce011982638046602ba01198100828f201f703ff007dc16ec01f700df007dc1c0401f705db007dc1bf401f705d1007dc209401f7061f007dc170401f705bf007dc16c401f704c3007dc18d401f708d7007dc0b0c01f70117007dc052401f70115007dc0ecc01f5011781298045e0c1201178132821f2022b060703db403ee164e00fb8412803ee0e0200fb82ed803ee0dfa00fb82e8803ee05b600fb81f1803ee07ba00fb8311803ee098200fb8384803ee127e00fb8442803ee0dce00fb8370803ee0db200fb83bb803ee0d8e00fb8553803ee166a00fb837f803ee0b7600fb806f803ee11b200fb8233803ee0ac600fb82e0803ee0b7e00fb8161803ee07aa00fb837d803ee0ab600fb81ed803ee0d8200fb835e803ee087200fb81f7803ee0b6200fb82da803ee0b5e00fb82d9803ee118600fb835d803ee0b7a00fb83ea803ee157a00fb84b6803ee080200fb8303803ee0bfa00fb8308803ee04c600fb84a1803ee0eae00fb81bf803ee022a00fb825f803ee0c8a00fb80de803ee037e00fb80dc803ee15e600fb8484803ee0e3600fb800c803ee001e00fb8440803ee109a00fb8228803ee04f604bc8079c0ffc01e703ef0079c102c01e7039b0079c130c01e706350079c156c01e70a450079c0ecc01e701af0263403c607de00f182d8803c607a200f18129803c60c1200f18228803c610fa00f182ac803c613fa00f18136803c60a8604668074c16cc01d305b10074c09b401d308c70074c213c01d309670074c090c13bd00df83808037e0dfa00df83008037e0c0606548069c190c01a70a150069c166c01a7019d0069c1c4c0e5900cd82da803360c4600cd8336803360c4200cd830e8033606e600cd84b78033612e200cd84c580336158e00cd83038033612aa00cd81cf817f20197022704a3402ee0e4600bb8377802ee106a00bb851a802ee029e00bb80a3802ee0e5200bb82fb81d02016b0723005ac1bbc016b0173005ac05d4016b0729005ac17dc0e8100698321801a603e20069802f801a60fae0069801c801a60e360069800c8284200a305bf0028c16ec00a3029304a8401160bb200458311801160b6a004582d9801160c22004582fe801161516004583038011604ee004582db822fa008305d90020c188c008305c10020c16fc008305bb0020c16d4008300410022c1314008b05e50022c2064008b00450028c1c0400a308250028c039c00a305fd0028c0e8c00a309450028c18440585) (ReplayFast.packedGroup 4 0x23303db008cc16ec023300df008cc0fbc02330701008cc176c023306fd008cc174402330825008cc2c9c02330823008cc1bfc023306fb008cc188c023305c1008cc16fc023305bd008cc16d4023305b1008cc16bc023303d1008cc094c02330609008cc045c023305fd008cc21f4023302c3008cc0e8c023303a5008cc09d40233026d008cc099c02330271008cc1014023309a1008cc2a24023305cf008cc0ffc0233039b008cc0b6c02330121008cc0a4402330287008cc0a2c02330877008cc0ff4023301190094c118c0253046d0094c12bc0253049d0094c1564025305630094c150c025301270094c151c0f49011982dd8046601be011984d0804660b8201198380804660bb60119837e804660ba2011982d7804661512011982e7804660736011981ff804661336011981798046607de0119837f804660df6011982b280466028e011980a7804660252011982378046601de01188094c1bec0253012900934053e08ca014f820a8053e08ba014f82278053e0402014f80a281a2a028f082300a3c1bec028f045b00a3c11a4028f04a900a3c125c028f055900a3c150c028f012700a3c151c0f490121859380486104a01218380804860bb60121837e804860ba201218129804860c12012182dd8048601be012182d88048610fa0121813a804861342012182e0804860b5e01218136804861512012182e78048607360121816d8048607c6012181ff80486133601218179804860b6a))
def a3 : List (Nat × Nat) := [(32,0x7c830415c0a304c825805c01f), (34,0xf706e83501820a304f026c132096), (40,0x1d80c105e02b41520a3), (52,0xb00092045021810808003f81e80ec05e01f00dc03e01d00d0048022004), (90,0x1c08d5e0d403f817c0a801f), (93,0x70235785801a808003e81840bc054028012408a020), (101,0x1b00c90608274132091), (102,0x4001fe0f107403641a80d0067833017c0a3), (105,0x1d58e2e17e075039810007f03b017809e03e), (111,0x1c406c83541820a4), (116,0xde06e03381820be05e02e015c0a304f8274134040), (120,0xe203d41b20c1057028c14202e), (121,0x2f010107a83641a80c1057028c06e02e), (125,0x6da35784641ac0d403f81f40f407403080f8078037), (138,0xfe07c03dc1cc0d9), (139,0xd9050826c12e086), (140,0x3880d9060828c142097), (146,0x1c0c146066), (147,0x4600b00370100074032016), (163,0x1c407002b01500a304e02600e806002c00f0040016)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13183f7811fa01ab042b006ac144c01ab04ff006ac141c01ab0145006ac057401ab08ad006ac07ac102500bf82ab802fe0ab6049a8046c02fc011900318113800c60b5e003181eb800c60b66003181f0800c6129a0031837e800c60df6003182da800c60b620031834c800c6006200d583b480356018a00d583aa803560d2600d58348803560a5a00d5829180356002600d58008803560826071c805fc1c04017f06ff005fc1bec017f00ed005fc0354017f0485005fc121c017f07db0240402360b82008d837e802360ba2008d8411802360d3a008d83c7802360e92008d83b1802360d6a008d8358802360d5a008d835380236104a008d8380802360bb6008d837f802360b7e008d83cd802360f22008d83c48023601b2008d83cc802360d1a008d8352802360e96008d8355802360ec2008d835981aba006305af0018c0f5c006305b30018c0f840063094d0018c1d94006305bd0018c16ec006307830018c1e14006307670018c151c006306950018c106c006300130348400be0b6a002f8311800be0b76002f806f800be0dfa002f82e8800be0292002f8303800be0bfa002f8200800be164e002f8412800be0e02002f82ed800be0dfe002f82b1800be07de002f837d800be0c3e002f82e0800be0b7e002f82de800be0b9a002f81ff800be0726002f831a800be133a002f808a800be0746002f8116800be0766002f8590800be0586002f84cc800be152a002f8553800be07c6002f81ea800be0faa002f8022800be0c32002f81ed800be12de002f84a1800be07fa002f81bf800be07f6002f8126800be0062002f82a0800be0186002f805f800be018a002f801780236050e008d81bb80236046e008d8046804c608360131824b804c608e20131824d804c609320131824a804c6043a013180a2804c602de0a768046c151c011b00990046c02340263042b0098c062414fd008d8009802361442008d8046804c6038601318322804c609fe0131827a804c6090a0131800f8213201330429004cc1204013304fb004cc13cc01330013004cc007c01330131004cc28840133008d0500400be07f6002f81ed800be07c6002f82dd800be01be002f831a800be07fe002f837f800be0ac6002f81f7800be1046002f837d800be07ba002f8078800be138a002f81f0800be0502002f83dd800be049e002f80e2800be005e00998274802660852009982408026609f60099800a80266027a0099800e8026614020099804c81fe2038b04eb00e2c10ac038b04ff00e2c1214038b001500e2c056c038b001d00e2c280c038b009d03fc400be0c8a002f80c4800be037a002f80e8800be0382002f80e2800be0fd6002f8515800be132e002f8507800be146e002f852e800be0a9e002f8294800be005e025785848095e0fd209f88127c106c049f04970127c11c4049f049b0127c1264049f021d0127c0514049f001d040a40936164e024d837e809360ba2024d8553809360e02024d837d809360c42024d830f809360b7a024d82dd809360b66024d82d880936152e024d84e180936138e024d84ee8093605de024d8173809360cba03068018c0fec006308250018c1bf4006305bb0018c037c006306350018c2c9c00630b210018c0dfc006303db0018c0f8c006305d10018c0ecc00630aa70018c0ffc006303ef0018c1bec006300310126c0a04049b07bb0126c0a1c049b00f10126c0934049f041b0127c124c049f04970127c126c049f04990127c04f4049f015b0127c0874049f055b0127c1914049f01cf0517409360dfe024d837d8093601d6024d8411809360aae024d803b80936019e024d80e380936049a024f83228093e0852024f844a81202049b042b0126c22540909003181fe800c607c60031837f800c60ac600318380800c60df6003184e2800c606ee0031811b800c60182003182ad800c6049a00318322800c6037e003180e1800c6049e003182a3800c600620257806c828a2049f06ff0127c1bec049f041b0127c125c049f04710127c1254049f00ed044e409360dfe024d837d809360852024d82408093609f6024d8279809360026024d80768093602de07d88060c1bfc018306fb0060c10ac018304ff0060c13d4018304850060c004c0183016f0060c03b40fb100318113800c60a8e0031837d800c60aae0031837f800c60ac600318411800c60dfa003182da800c60b66003182d8800c60b5e003180c4800c60c8a0031853f800c603a2003180e0800c60386003180e4800c60f4e003183f5800c601820031803c800c6141e00318511800c614420031829f800c6120a0031801881c72046f04ab011bc12a4046f041d011bc122c046f04ad011bc11cc046f04a7011bc0514046f0557011bc0874046f016f053b408ce0de602318119808c60be602318118808de0ae6023783928088a046702310119c15b4046702170119c1bb40e410231810b808c610360231839f8088a045f022f0118c1c24046305750118c15e40463056f0118c23a4042d022f82fd808be0bf2022f810b808be0bea08168113c08bc044f058f0113c089c046306c30118c1b24046306d10118c1b64046306e10118c1b9c0463085303844089e044e02318361808c60d9202318368808c60db202318370808c60dce0231849f82212045f02270117c1b0c045f06c90117c1b44045f06d90117c1b84045f06e70117c04941109022783618089e0d92022783688089e0db2022783708089e0dce02278113808be033a07588113c214c044f093704424088e0dd60217828d8082e0dba01fb836a807ce0d9a01e78362807960d7e01e5835d8079603ca01e7848c82cb203cb0919049e4078e03c601e58362807960d9a01e5836a807960dba01e5828d807960af601e582b8807960aee08e880f1c0f3403c70521049e406ae0b6601ab82d7806ae0b6a01ab82d88230a033b06cb00bcc1b4c02eb06db00b9c1b8c02db06e900abc04a41145014f8378804a6105608a88090c181c024305c10090c16ec024305af0090c2a24024309a10090c0e4c0b9d) (ReplayFast.packedGroup 3 0x8250018c1704006305bf0018c176c006302c30018c0f5400630b270018c1bf4006305d10018c0b74006303e30018c2aec0063040b0018c1fb4006305bb0018c1954006303cf0018c0524006304010018c1bfc006305630018c035400630a450018c06f4006301d10018c27e4006309f70018c07ac006303c90018c254c0063008d0018c00c4046f04ab011bc12a4046f041d011bc04f4091501eb81f1807ae164e01eb8412807ae0dfa01eb82e8807ae07ae01eb837f807ae0df601eb81ee807ae0c4201eb830e807ae129601eb84ab807ae050e01eb8098807ae02ba01eb8287807ae088a01eb8243807ae093a01eb8262807ae0a1201eb8216807ae003a01eb83f382252027b0145009ec06240c81))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3183f6800c60b760031832a800c6079e003180a4800c608020031837f800c60ac60031801880236011a00d58280803560b4604fe8046c023401ab042b006ac144c01ab0507006ac051401ab015d006ac22b401ab017d04fb402360b46008d828480236085a008d824e802360312008d809e8023603a209948018c1bec006300bf0018c1c040063) (ReplayFast.packedGroup 1 0x318380800c6104a003182e0800c60b7e003182ed800c60586003181ea800c6164e0031837e800c60ba20031816e800c607c60031855d800c60816))))
def a4 : List (Nat × Nat) := [(23,0x1c407a83801b20c1051826412c01d), (24,0x3880fc07d03e01e80e006082a01460a004f0258120088036016004001d), (76,0x1e00e0067028c13c09003801b0078030016809004001d), (95,0xf8054028c072037), (96,0x7101f00e006702b014609e04801e00d8030016808003a016), (144,0xf707003641a80bc05c028c138098), (148,0x705), (152,0x1c00cd05f02e015c0a304f02700c0040), (158,0x17004001e40e206c03080c0052011), (167,0x6dd), (171,0x6b3), (182,0x68b), (185,0x661), (186,0x639), (188,0x5fd), (206,0x5d5), (213,0xafc0a3), (226,0xf8070033015c0a304f02400f006e01e00dc06002f014808003a01a), (241,0xdd8013), (242,0x5ce), (243,0x5f6), (249,0x632), (253,0x65a), (261,0x684), (267,0x698), (273,0x6c0), (275,0x5ab), (279,0xeae6ec), (280,0x6ea), (281,0x712), (294,0x1c408003c01de0de06c83281920c1054828c13c088)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51009dc04ec028b042f00a2c1454028b044700a2c1444028b048900a2c127c028b001d00a2c1f94140d013b837f804ee0df6013b8075804ee0332013b8022804ee02e2013b8328804ee02fe013b80f8804ee146a013b8425804ee028a042a8022c1c04008b06ff0022c1bec008b04850022c20a408e10021837f800860df600218075800860c3e0021831080086139a002182d9800860b62002184e38008607c6002181eb8008607de002182de800860b76002182d780086138a002184a6800861386002181778008605ce002181858008601e6002180cc80086008a0021820c8008608e60021823e80086028a0021801081fd201e703d70079c10bc01e704890079c20040961009181f1802460dfa009182e880246050e0091814580242013b03d7004ec1bfc013b06fb004ec0f74013b0439004ec1304013b04c7004ec107c013b04c3004ec11d4013b00ef004ec0514123d0091837d80246017e009180f5802460dfe009182b1802461046009181ee802460122009d8217802760a2a009d8223802760a22009d8244802760c52009d825880276093e009d80a28027601da009d850e802760a8e009d853c80276037a009d80df802760386009d83f58027602d6009d8428802761212009d848581eca012305af0048c0f5c012305b30048c2534012306fb0048c02fc012301eb0048c1bfc012305630048c208c012303dd0048c03bc012300450048c10cc012304850048c120c012304190048c11cc012304710048c0624012301af0048c0514012305470048c004c012308eb0048c1f8401230a790048c1e9c012307d30048c1fac012300790048c05a4012305450048c02140f65004580b8801160ca2004580bf8011614d20045851a8011607d2004580a280116136a04248018c1bf4006305d10018c1c04006305db0018c2aec0063039b0018c16ec006300df0018c18d4006303b30018c0ffc006308250018c2c9c006302dd0018c0f8c0063040b0018c0fbc006306ff0018c1bec00630af90018c2bec0063028f0018c00c4008b04c70022c11d4008b00f30022c03bc008b00630022c05c4008b01bf0328400c60dfe0031837e800c60df600318075800c60062004580cc80116008a00918238802460936009182458024600c6009180b88024601060091834181942008b01990022c1bec008b00bf0022c1c04008b06ff0022c01dc008b08290022c1214008b04ad0022c018c008b008303f1400c6017e0031828a800c60c5200318258800c6093e0031850e800c603820b1e8017c0f4c005f05bb0017c037c005f0b270017c2094005f06fd0017c1744005f07010017c176c005f06ff0017c1bec005f06230017c187c005f05c10017c16fc005f05b50017c0524005f04010017c181c005f05fd0017c00bc006306550018c0f3c006302590018c096c00630abb0018c0b74006307ed0018c102c006303950018c0f8c0063099d0018c0454006304090018c0ecc006303a50018c0eac006303ad0018c0b0c006308c90018c0f54006300450018c1864006300310048c2be401230afb0048c0a3c012300bf0048c069c01230091004ec1214013b0473004ec121c013b0481004ec11c4013b0475004ec062410e10091837d80246017e0091830e802460c42009184a5802460dfe009182b18024610460091803180246013a00918048804ee0932013b8284804ee0a0e013b8255804ee02ba013b82d1804ee0a8e013b83d0827da013b04c5004ec1234013b04c3004ec1284013b015d004ec168c013b0547004ec1e8413ed009180318024607c60091837f802460ac6009181f7802460dfa0091837d8024602760091818b802461382009184da8024605ca009181e4802460486009181858024613f20091802d802460122009d804e80696034a024f80cd8093e00520a8480d2c13dc034b049500d2c2c04094d013b8031804ee0dfe013b82b1804ee07ae013b837e804ee0df6013b82d9804ee0b5e013b811b804ee13ee013b809d8069600b601a5804e8069602fa01a5851780696034a024f81f48093e150a024f81e58215a046f015b011bc057409d9013b84fb804ee02fa013b80de804ee145e013b84ca804ee027604ea80d3c11fc034f04fb00d3c20740979003182da800c60c46003182dd800c601be0031837e800c60ba2003180a4800c60c0e003182fe800c60e0200318412800c60b82003182df800c60bb60031830f800c61576003181ca800c6022a003181d2800c605860031830c800c607aa003181d6800c60756003181d9800c60812003184ce800c6164e0031816e800c607c600318205800c60fda0031832a800c6079e003181f8800c608020031837f800c60ac6003181f7800c60c420031830e800c60b7a003182d9800c60b62003180f5800c6006201a784e18069e051601a781498069e07f201a781778069e05ce01a781758069e138e01a784a58069e061601a784e08069e034e0237823f808de09f60237840e812f2034f01a7011bc0574046f09f7011bc05f4046f01bd011bc2654046f0485011bc13d4046f065b02754069e085a01a78344813b2006301eb0018c1c04006308250018c1704006305bf0018c176c006302c30018c0f54006306fd0018c174400630abb0018c102c00630b270018c1fb4006302dd0018c16ec006306550018c0f3c006301490018c1004006306ff0018c158c006303d70018c1bec006303dd0018c02fc0063003100d3c0644034f01a7011bc143c046f0445011bc1424046f0513011bc121c046f042d011bc1274046f0189011bc03b4046f0145011bc2654046f01bd011bc06fc046f01cf011bc27e4046f0af3011bc2144046f0909011bc28d4046f000f011bc05ac0f6501a780ae8069e13ee01a780be8069e037a01a785178069e034e02378283808de0b460a4480d3c0514034f01a7011bc22940855019182808064609f6019180c980646032202378254808de09ce02378143804c203d700d500f5c11fc03d7005f02134035600c600d5803981062011b05010046c168c09fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2181e88008607de0021837f800860df600218010800c6090200318285800c60a0e00318031800c601da003180b8800c60ab6003180d7800c60ca2003180df82912004305b50010c188c004305bb0010c037c0043002f0010c1824004305fd0010c1c04004308250010c1704004305bf0010c176c004306fd0010c1744004301190010c2aec004302510010c173c0043039b0010c18d4004303a30010c0b0c004306190010c2314004303d50010c0ea4004303a70010c0ecc0043099d0010c0ffc004303f10010c102c00430b270010c1fb4004302dd0010c09540043024b0010c0f44004303ef0010c1bfc004306fb0010c0f74004300310010c07ac004300910010c0274004300eb0010c00840277) (ReplayFast.packedGroup 2 0x860e0200218412800860b82002182df800860bb6002182da800860c46002182dd8008601be00218017800860c12002182fe800860dfa002182e88008602320021855d8008604a2002182e78008607360021831a800860746002181618008607aa002181d98008607fe0021820580086164e002183f6800860496))))
def a5 : List (Nat × Nat) := [(16,0xe203801b20c105182640c201d), (23,0xe203801b20c1051826412c01d), (34,0x3880f8054028c13c08003f81c405e01e), (70,0x1f80f8070028c0ea060), (106,0x14609e048018404201d), (121,0x7101fc0ae056028c13c09003f00c005e01d), (200,0xfc07803801820be05c02c414609e04e01b40c0040), (211,0x3880f007002b814609e04001f80c0030), (245,0x1c00a304f024004201d), (283,0x1f80cc05181840ba01d)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70100d2c1704034b05bd00d2c092c034b02cd0157404ce042e0133837d804ce0aaa0133837f804ce01c201338205804ce07e2013381fb804ce0ac601338380804ce0dfa01338311804ce0c3a013382d7804ce07b201338021804ce00c2013383e0804ce020201338081804ce0396013380fa804ce026601a58286806960e1a01a5828a806960e1601a5847080696028a01a5847480696161e01a582a2806960a2601a584fb80696161201a584fc80696078201a582be8069609d601a581e4806960a0e01a582f680696108601a584db8069605ea04f480a2c18ec028b062100a2c187c028b061d00a2c1bd4028b072b00a2c1624028b058b0397404ce0dfe01338021804ce07b201338205804ce0dfa013382ea804ce0ac60133837d804ce0c460133830e804ce0b7a013382dd804ce026601458288805160df201458272805160e160145831d805160276014581fc80516031a014580c380516093e01458285805161386014584b080516051a014581128051607c60145814b8051601e604c6809dc085c02770a1d009dc2654027705a5009dc169c027701b3009dc1cac11d1013381ec804ce081601338470804ce035e01338522804ce132a013382a9804ce0b3a013382d1804ce0d0201338473804ce030e043c8048c079c012301e50048c102c012303390048c0cbc0123061f0048c0454012306fd0048c1754012300210048c1c04012306ff0048c1bec012306230048c1874012305c10048c16f4012305bb0048c16cc012305b10048c16bc012304d30048c18fc012304d70048c1324012307090048c24fc012308850048c1b9c012306e10048c1d7c012306cf0048c0244026702af0099c0b2c026702cd0099c0ac4026707750099c11dc026705cf0099c096c026700f10099c0f040267095f0099c1344026709c30099c20a40edd00f180f9803c60eba00f1836f803c60dca00f18311803c609a600f18384803c6127e00f1837f803c60df600f18077803c6035e00f182ad803c609aa00f18575803c603a600f180fc803c603da00f1858c803c6016a06428048c07cc012300210048c1d74012306df0048c1b94012306230048c134c012307090048c24fc012306ff0048c1bec012300ef0048c06bc0123055b0048c1bf4012305d50048c1c04012305c10048c16ec0123024b0048c0944012304770048c173c012305e10048c135401230aeb0048c074c012301f90048c07b401230b190048c02d40c8500218380800860dfa0021830f800860b82002182de800860b76002182e880086104a002185938008601be0021801080246012200f18529803c6064a00f1819d803c6077600f18017803c60f6e00f1832a803c604a202ae8048c2c9c012300210048c24a4012303f70048c16ec012300df0048c2094012306fd0048c1744012307010048c176c012306ff0048c158c012303d70048c0fbc012306fb0048c0f74012306230048c187c012305c10048c16fc012305b50048c16bc01230a890048c173c012303ff0048c00bc01230aa70048c2aec0123064d0048c0f6c012301190048c0d74012303610048c0524012304010048c181c012303930048c17f4012301150048c18d4012304090048c0e940123096f0048c101c012302c30048c250c0123037f0048c0f54012300910078c120401e3045d0078c110401e305070078c10a401e300ed0078c156401e305430078c2c5c01e300330078c014c01e300590078c20c401e30a070078c2bcc01e309090078c285c01e3001903d4402460e0200918412802460b82009182df802460bb6009182da802460c46009182dd8024601be0091837e802460ba200918010802460b5e009181eb802461512009182e780246005e0091855d802460232009180a4802460c0e009182fe802460c3e009181c980246022a009181d2802460586009181ea8024606ba009184b7802460812009181f8802460c6a009182008024607b600918593802460c9a009185538024607fe009184948024607c6009181fb802460dfe009182b18024607de0091837d8024600620091807680246012200f1804e803c6085600f18230803c6162e00f18019803c600b200f18503803c60cbe00f1800e803c609ea00f181bb803c2013b055b032240246044e009182da802460b66009182d8802460b5e009180de802460376009180df8024603720091858b80246082a0091822f8024608620091839a8024615e600918484802460e360091800c80246001e0091850880246140e009185008024613f2009182c2802460266009182a2802460f620a4a8018c12140063044b0018c10640063055b0018c150c006306450018c06f4006300e30018c2c24006303c90018c004c0063047b0018c1eec08e5002f81e1800be067e06348010c16ec004300df0010c2094004306fd0010c1744004307010010c176c004303d70010c1704004305bd0010c16bc004300210017c2a24005f01210017c173c005f02af0017c0464005f06090017c2aec005f039b04d0400860b760021806f80086164e00218412800860dfa002182e8800860e02002182ed8008607de00218411800860dfe0021837d800860c46002182e0800860b7e002182da80086005e002181e880086023200218304800860496002181288008615760021816e800860fda002182fe800860b9e002182058008607c6002181f88008607fe002181cd800860c6a002181d1800860766002181618008607aa00218010800c609fa0031821f800c609fe0031823f800c609f600318281800c60e12003182ad800c6035e00318076800c6127e00318322800c60e8a003180e3800c6019e003180188024603d60091814780246104204bc8018c085c006307f30018c1b94006306df0018c1b5c006306cf0018c1b1c006306c10018c1af4006301bf0018c06f4006306ff0018c1bec006300ed0018c158c006308230018c16d4006305b30018c16c4006305af0018c238400630a070018c23a40063052f0018c1514006307a70018c27e4006305250018c2b340e35) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1f18244807c608f201f18363807c60d9e01f1836b807c60dbe01f18372807c60fe601f180a2807c6011201f182e7807c604a201f1812d807c6055e01f18165807c6057201f1823a807c6037201f18581807c6035a01f180e5807c615d608de80dcc16f4037305bb00dcc0f8c037300a300dcc258c08e100898311802260906008980d5802260d76008983ab802260d8e00898367802260dae0089836f802260dca008983f980226028a00898385802260df6008982aa802260dfe00898070802260ac600898380802260bc2008982ee802260dee008982398022615d6008982d18022603a6008980e5802260392008980f68022611da0089807b80226103e008980448218a034b06fd00d2c1754034b) (ReplayFast.packedGroup 2 0x9183198024606720091819280246065e0091830f80246022a009180d2802460dfa009182ea802460042009181f7802460e020091837f802460df6009180d5802460d76009182e0802460b7a009182dd802460816009181af8024606c600918048807c60aaa01f18099807c60eae01f18242807c60906))))
def a6 : List (Nat × Nat) := [(16,0x1c406c830414601d), (23,0x4041ea0e106c83501820a3), (24,0x7e83e014609e04c02400ec0740388160078037010007803a01a), (68,0xe2030017a0a304f02000fe079024810403c01d), (72,0x38810107f03e01e80e106c828c13201d), (78,0x5e00f207603a01c40b0037), (120,0xe203f01a80c005182000fe079024810003e01d), (153,0x1c408083f81f00e106e036c1a80d0064030014609902c010403e01d), (157,0xe2c17807202000f206802d0160070037), (162,0x1d00dda0a3), (210,0x1c407b028c13e099), (220,0x5c028c13c08802080c405e01e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ef013dc170404f705bb013dc0f5404f700db013dc010c04f70279013dc09ec050303a10140c0ad4050304870140c173c0503024b0140c09640c6d024f83808093e0dfa024f80488093e059e024f82ea8093e0042024f837f8093e0ac6024f81eb8093e07de024f81f98093e0bfe024f85178093e1462024f80958093e07ea024f812780a0604fa0281856d80a0604f609f6813ec170404fb05bb013ec154c04fb03cf013ec291404fb05cf013ec100404fb05e1013ec26ac04fb096d013ec0de413a9027b837f809ee0ac6027b8380809ee0dfa027b82e0809ee0b7e027b81ea809ee01b6027b8161809ee0bc2027b82ee809ee04f2027b8243809ee04ee027b80d2809ee13ea027b8200809ee0aa60a44813cc168c147902778243809de09ee02778257809de0496027783e2809de0026042c8127c0e84049f03a503de402460dfa009182ea802460042009181eb8024607de00918380802460dfe0091837d8024607ba0091830f802460b82009182de802460b760091808a80246034a009180488093e049e027782f0809de0b9e027781e7809de04a20277812d809de055e027781f3809de05960277815c809de04ca027781f9809de04ea0277823b809de08fe02778219809de090a02778241809de09120277823a809de0aaa0277803a809de041e027780d7809de037202778550809de105e02778540809de1226027780e5809de03ea027780b4809de02ca0277806d809de148a0277848e809de0b4a027782d381ed204eb06ff013ac158c04eb03d7013ac1c0404eb06fb013ac16cc04eb05b1013ac16bc04eb0043013ac09c404eb04cf013ac18fc04eb04d7013ac018c04eb0171013ac06bc04eb02070417409c60aaa02718030809c613ee02718080809c601ee02718136809c60a2a027181108140a04db020f0136c082409fd026584d1809961352026581b882742049f06ff0127c158c049f03d70127c1bec049f05b10127c2c54049f02650127c03b4049f01f10127c093c04db00610136c1f0404db01010136c07a404db01f50136c216c04db05010136c144c04db05170136c06bc1265026582d880996162a0265837f809960ac60265837d8099608ee0265823f80996090a0265824480996090e026580708099600ea026583e18099603a60a6e8127c085c049f05b10127c2c54049f06ff0127c158c049f06fb0127c188c049f01f10127c1554049f00610127c1f04049f01010127c040c049f01cb0127c093c04cb05150132c144404cb05030132c1be404cb05170132c218404cb08510132c1c2c04cb014504744093e042e024f837f8093e0df6024f80768093e0086024f837e8093e0c46024f84708093e049e026580a68099610a202658287809960dee02658474809960e1601448127c13fc049f008d0127c06bc148901f1837f807c60dfa01f1837d807c6099e01f1826b807c609aa01f1803180532012300210048c1c04012305b30048c16c4012305af0048c0cbc012303390048c18cc0123009100f8c07c4049f02610127c2c54049f024f0132c18fc04cb04d70132c03c40991026181a180986074609e48127c07c4049f00610127c1bec049f05550127c1bfc049f00ed0127c010c049f00910127c18cc049f025f0127c0ce4049f061f0127c0454049f01a50127c1bf4049f05d50127c0084049f05630127c0f5c049f03ef0127c1c04049f061d0127c1704049f05bd0127c16ec049f07c10127c040c049f010d0127c072c049f024f0130c173c04c305e10130c0ac404c305dd0130c0abc04c303d10130c095404c3065f0130c281c04c303cb0130c099404c302570130c098404db03e30136c258c04db095b0136c09b404e304d90138c13dc04e30aeb027c409b607c6026d8310809b60c3a026d82d9809b60b5e026d854c809b612aa026d84a7809b612f6026d84f7809b604ce026d8189825e204cf04290133c02c4095502658310809960c3e0265830e809960b7e026582de809960b76026582d9809960b5e026584c78099610ee02658141809960cce026584af809961532026584e180996129e026584de80996062a097e8130c018404c306ff0130c1bec04c300ed0130c010c04c301030130c281c04c303cb0130c197c04c3010d0130c0fc404c303d70130c16cc04c305af0130c095c04c302610132c131c04cb00f30132c13e404cb03150132c2a6410ad026180e580986021602618081809860df6026182aa809860dfe02618076809860dfa026181ee80986035e026184708098616760261848980986148a026183ff809860b3a026182d1809860b4a026182d380986088a07b4812bc158c04af0515012bc130c04af0513012bc1f1c0959024f837f8093e0ac6024f80f88093e00c2024f837d8093e0042024f83e08093e0206024f807f8093e0202024f80768093e0086024f80488093e0c66024f81f88093e0672024f81928093e0c3e024f808a8093e034a024f837e8093e0baa024f81f78093e0e02024f82e08093e0b7a024f82e48093e079e024f81288093e15b6024f85848093e055e024f81f98093e0596024f815b8093e0572024f846e8093e1346024f81278095e0a2a025782758095e15920257827a8095e0f9e08e48127c085c049f01cb0127c0404049f00610127c1bec049f05550127c1bfc049f00ed0127c010c049f06fd0127c1754049f05630127c188c049f02430127c1444049f06f90127c145c049f070b0127c2174049f0b130127c051411d1024380818090e035e024384708238a03e3033900f8c0c9403e3061f00f8c045403e301a500f8c1bf403e305d500f8c008403e3070100f8c1bfc03e306fb00f8c06ac03e306bb00f8c170403e305bd00f8c16ec03e3047700f8c1d5c03e3048500f8c120c03e3048900f8c11e403e3020900f8c155403e306c700f8c022403e306cf00f8c173c03e306d700f8c094403e3025b00f8c1b7c03e302af00f8c1b9403e302cb00f8c0ae403e307f300f8c11d403e3014500f8c06e403e30b0300f8c06b403e301cb00f8c2bac11bd) (ReplayFast.packedGroup 3 0x28b81d580a2e050e028b80b580a2e02de028b83a080a2e0e72028b838f80a2e061a028b83f880a2e05ca09b68143c11c4050f0189024040a0e042e0283831180a0e0dee0283824380a0e0e16028380b580a0e028a08e88140c085c050307010140c1bfc050306230140c1704050305bb0140c0e84050303a50140c0ad40503050f0140c1bdc050305cf0140c1c2c050306030140c0514050307270390409ee0e02027b837e809ee0122027b8167809ee0baa027b8010809ee0dfe027b82b1809ee07de027b82e0809ee0b76027b8517809ee1462027b8095809ee07ea027b813d80a0613ee028181e780a0604fa0281815a8173a04f70701013dc1bf404f702cf013dc175404f706ff013dc158c04f7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x28b838080a2e059e028b81f780a2e0c46028b82e080a2e0b7e028b82de80a2e0b76028b82da80a2e0b9e028b816180a2e0c06028b812880a2e04b6028b815780a2e0802028b830380a2e148a028b84ca80a2e0bfa028b84ce80a2e0b3a028b81fc80a2e0c32028b813180a2e0e12028b84e180a2e127e028b837780a2e0506028b854380a2e075e) (ReplayFast.packedGroup 0 0xa2e042e028b810580a2e0dfa028b82ea80a2e0502))))
def a7 : List (Nat × Nat) := [(72,0xe203f81f00f406c828c13201d), (248,0x3880fe07e03801800a304f010003e01d), (289,0x14107d03841ac0bc05c02b814609e04c82000fe079024810407c03c01b808003e01a), (295,0x38817c0bc05802380f807a03801ba0d9051826410007903080e004001d), (299,0x9d03f81f80f805702b014607801f00ec03e01d), (304,0x2000fd07a03841b60bb), (306,0xfe07e83e81f00f407003701800bc), (307,0x3c01580a304801c0082031), (310,0x1f00e005182040fe041), (312,0x1fc0f8070030014605c02080f807803700f8074034014), (314,0xe203f81f00e0060028c0b805801f007c03a014), (315,0x7e02f816e0ac051826813207c027007803a00d), (316,0x5f010007d03d01e40b803c), (317,0x38817c0bc05802380f807a03801b20a304c82000f206102e00e004001d), (318,0x17807f83e81f00f407003781800be05d82e014608003c8160070015), (320,0x3880ff07d83d01b20b805181f00b4054), (321,0xfc05182780f8072030817c0b4054), (323,0x3c01500a304f01e40d201e), (325,0x1c40bc03fc1f00f407003701b20bc051826411808003e01e40c205f02d0150098038)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x263031b400f6042e003d837d800f60aaa003d8048800f60dfe003d82b1800f607ae003d81f7800f60e02003d80d5800f60d76003d8311800f6007a004d827e8013609fe004d838480136127e004d83a2801360fe6004d8372801360dbe004d836b801360d9e004d836380136009a00d782808035e011a00d7810a8035e154200d780808035e039600d780f48035e148a00d7842e8035e10b600d782008035e11d200d780d28035e162607568026c188c009b04fd0026c1c24009b093f0026c1d14009b07f30026c1b94009b06df0026c1b5c009b06cf0026c1b1c009b07010026c1bf4009b02cf0026c1754009b00210026c1bfc009b05630026c0fbc009b06fb0026c06ac009b06bb0026c1704009b05bf0026c16f4009b05bb0026c16d4009b05e10026c2064009b03a10026c173c009b02c30026c0944009b025b0026c0abc009b04010026c181c009b05fd0026c1844009b02630026c2a1c009b07570026c102c009b03af0026c1f04009b04fb0026c072c009b09950026c0fe4009b01890026c270c092d003d8380800f60dfa003d8048800f6059e003d82ea800f607ae003d82e0800f60b7e003d82dd800f6007a004d8205801360436004d8110801360a26004d82f0801361032004d81d08013613ca004d8551801360586004d83088264a007b0217001ec0794007b0701001ec1bf4007b0091001ec0b3c007b05d5001ec0084007b06ff001ec158c007b03d7001ec0fbc007b0623001ec1704007b05bb001ec2a84007b0101001ec0604007b01e9001ec0134007b050d001ec1c34007b070b001ec0514007b07f3001ec1b94007b06df001ec1b5c007b06cf001ec035c007b003d008fc144c023f015d008fc21a4023f090f008fc216c023f0a2f008fc27dc023f0a03008fc23a4023f012b008fc0f3c023f016b008fc1ce4023f05cf008fc1214023f02b3008fc1774023f024b008fc1dcc023f07c5008fc004c0855003d810b800f603ca003d8311800f60a1a003d8386800f60e16003d80a2800f60fe6003d8372800f60dbe003d836b800f60d9e003d8363800f60d82003d835e800f60886003d8080800f60e02003d837e800f60122003d8167800f60baa003d837f800f60ac6003d81eb800f607de003d80d5800f60d76003d82e0800f60b7e003d82de800f60b76003d82da800f60bc2003d840c800f60742003d82e7800f60586003d81e7800f604a2003d849a800f613ee003d84fc800f61612003d8157800f602b2003d81e4800f609d6003d8200800f60c0e003d8474800f60f76003d82fe800f60ee6003d8131800f604fa003d83ab800f602d6003c806bc1c0401af06fd006bc024401af02cf006bc175401af06ff006bc158c01af05c1006bc16fc01af03d5006bc036c01af0043006bc121401af024b006bc035c023f0513008fc1784023f03a101614035e07de00d782e08035e0b7600d780ae8035e10d200d7851e8035e07ea00d782a98035e0c6e00d784fa8035e04de00d7812c8035e085600d782e78035e002600d782ee812b2009b07010026c1bfc009b0aa10026c07a4009b01cb0026c0604009b01070026c0404009b06fb0026c1554009b06fd0026c0244009b02cf0026c1754009b05630026c0fbc009b06230026c1874009b05c10026c16fc009b05bd0026c16ec009b027b0026c0544009b015d0026c0564009b02810026c047c009b03d50026c035c009b004d00adc010c02b702c300adc178402b705dd00adc143c02b706f700adc121c02b704af00adc1c2c02b701a500adc18ec02b7040100adc04ec02b70a4500adc0fe402b7055100adc289402b703e300adc02ac02b70961024e4047e0dfa011f82ea8047e0122011f837d8047e0aaa011f83808047e0dfe011f85508047e0202011f80c08047e0396011f80f48047e04f6011f80a88047e02ba011f80ac8047e0502011f81278047e0206011f80708047e059e011f82b18047e07de011f83118047e0b82011f82df8047e0b7a011f82dd8047e0b6a011f80ad8047e146a011f81f48047e023e028b82f080a2e1032028b854380a2e0b9e028b816180a2e075e028b81e780a2e04a2028b812c80a2e04b6028b84fc80a2e055e028b81e480a2e0802028b830380a2e132a028b82fe80a2e07f2028b813180a2e1386028b814380a2e1422028b81e580a2e005a028b84bf80a2e0836028b80c4810a2023f0217008fc1bf4023f05d5008fc0a04023f0701008fc1bfc023f0aa1008fc072c023f0101008fc1bec023f0555008fc0b3c023f0563008fc0fbc023f0623008fc1874023f05c1008fc16fc023f05bb008fc16d4023f050f008fc1bdc023f0445008fc1c2c023f063b008fc0514023f013b008fc1fcc023f08e9008fc1b94023f03ed008fc06cc023f06df008fc2914023f06d7008fc154c023f06cf008fc27e4023f06c7008fc1b04023f06bd008fc00f4023f011f0145c00ec051704870145c09f4051704af0145c1774051705cf0145c0b0c051706030145c098c0bf9027d82da809f60b66027d82d8809f60b5e027d855b809f60022071a808fc0fb4023f0701008fc1bfc023f0aa1008fc040c023f06fb008fc1554023f00e1008fc1bf4023f02cf008fc158c023f03ef008fc188c023f05c1008fc16fc023f05b5008fc1944023f0adf008fc121c023f011f013ec092c04fb04e3013ec0ccc04fb05fd013ec19bc04fb0263013ec0b0c04fb0637013ec177404fb026f013ec12bc04fb0a750216400f60216003d837d800f60aaa003d837f800f601c2003d8411800f6007a027d8067809f60a660ade80adc1bf402b705d500adc024402b706fb00adc155402b7070100adc1bfc02b70aa100adc040402b7018100adc072c02b701e900adc09ec02b7015100adc057402b7015900adc0a0402b7015b013ec093c04fb00e1013ec0b3c04fb0021013ec158c04fb03ef013ec0fd404fb027d0145c27e4051703c90145c0a2c051b02b30146c1784051b05dd0146c143c051b02830146c12bc051b024b0146c18dc051b0a750146c09bc0859) (ReplayFast.packedGroup 3 0x5e1006bc177401af048f006bc25a401af04d5006bc128c01af0a9f006bc063401af0239006bc070401af0b1f03ba400f603ce003d8380800f60dfa003d8048800f6059e003d82ea800f60dfe003d837d800f60c46003d82e0800f60b76003d8070800f60aaa003d801e8035e07b600d780308035e00ea00d780388035e08fe00d7827e8035e09fe00d782138035e049600d780d28035e0e1200d783038035e127e00d783a28035e0fe600d783728035e0dbe00d7836b8035e009a00d781998035e0c0600d7826d8035e0b9e00d783188035e056600d782ee8035e092e00d784b48035e095200d780c68035e015600d781e58035e047200d7841b81dd2009b06230026c16d4009b066f0026c17f4009b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x21006bc188c01af04d3006bc1c2401af093f006bc221401af06e7006bc1b8401af075f006bc1c0401af06fd006bc0b3c01af05d5006bc1bfc01af06fb006bc170401af05bb006bc0f6c01af0063006bc01cc01af0477006bc108401af024b006bc069401af0607006bc013401af0333006bc180c01af04c9006bc173c01af0631006bc0acc01af) (ReplayFast.packedGroup 0 0x6bc079c01af))))
def a8 : List (Nat × Nat) := [(30,0x1c407c03d01c00d9051826408201d), (38,0xff06b035017c0bb051828013e096), (107,0x7101fe0f406c828c132079030810004201d), (318,0xb0011c05180b404001d00d004801a006)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1982d8800660b5e001980218006601da0019802f800661212001985878006615e60019838d800660e820019800c8047600760a06802ac187c00ab061d002ac16f400ab05bb002ac270c00ab0963002ac09fc12bd003982d7800e60b66003982d8800e600420039831f800e60e0200398048800e6007a00398319800e600fe0039826a800e60b46003983a4800e60d7200398311800e609a600398384800e6127e00398442800e60dce00398370800e60ebe00398367800e60df6003982ad800e6067200398264800e6074a003981a6800e6064a00398197800e60dfa00398167800e60baa003981f7800e60c3e0039830e800e60b82003982df800e60b7a003982dd800e60b9e00398161800e6079e00398128800e604b6003981ea800e604c600398308800e60c3200398157800e608020039806b800e6143e0039801c801561386005584b18015604fe095e801cc07cc007301e5001cc079c00730823001cc1bfc00730563001cc16bc007305b3001cc16c40073063f001cc1354007305a3001cc1bec0073055b001cc1e9c007301c7001cc06fc007301bd001cc06ac007306bb001cc188c007304d3001cc1c240073093f001cc2214007306e7001cc1b840073075f001cc1b3c007306c7001cc1d5c007300ed001cc1b04007306bd001cc1bbc0073075d001cc1b7c007306e5001cc10ec00730701001cc1bf4007302cf001cc187c0073061d001cc1704007305bd001cc16d40073048f001cc256c007307eb001cc151c00730773001cc04740073005f001cc10840073011f001cc1dd400730077001cc1e04007300cf001cc1a6c00730055001cc00ec0073003900adc1e3402b7077b00adc1d0402b7071b00adc1e5c02b7016100adc1a8402b70b0500adc1e1c02b7053903cf4047e0c42011f830e8047e0b7e011f82de8047e0b76011f81448047e131a011f841c8047e12a2011f81ba8047e046a0956808ec1bfc023b06fb008ec03b4023b0563008ec16d4023b05b3008ec16c4023b05af008ec2c3c023b09f9008ec1d04023b0803008ec00ec023b0079008ec241c0e3500d780f28035e0b7a00d782dd8035e07f200d780c68035e1386076e803fc17841535003d8380800f60dfa003d8048800f6059e003d82ea800f60042003d80d5800f60d76003d8311800f60b82003d82df800f60b66003d82d8800f60b5e003d801e801fe099e007f8269801fe0c7e007f8384801fe127e007f8442801fe0dce007f8370801fe0ebe007f8367801fe0d8e007f806b801fe023e007f83ab801fe02b6007f803f80476023a016f826a805be0bc2016f81d080b0a023b01f3008ec0084023b075d008ec1b7c023b06e5008ec1fcc023b0623008ec134c023b0709008ec24fc023b06ef008ec1bec023b05af008ec16cc023b05b1008ec18fc023b055b008ec1bf4023b05d5008ec0fbc023b06ff008ec1884023b061f008ec1874023b05c1008ec16f4023b05bb008ec084c023b05a3008ec2174023b0a45008ec2874023b0401008ec06c4023b03f9008ec0abc023b0609008ec0954023b09c3008ec123c023b0a9f008ec0614023b04c9008ec1cac023b0333008ec1cb4023b0741008ec1c4c023b01d50498401fe03e6007f837f801fe0086007f8010801fe0c46007f8269801fe0e12007f849f801fe110a007f8373801fe0dc2007f83af801fe0d9e007f8363801fe0d82007f835e801fe0eba007f836f801fe0dca007f821d801fe099e007f82b1801fe07de007f8380801fe07ba007f82e0801fe0b76007f80de801fe10a2007f813d801fe0b9e007f82f0801fe0bba007f826a801fe0946007f80ae801fe1406007f813e801fe0426007f837d801fe0072007f837f801fe0ac6007f8021801fe037a007f80ae801fe1406007f8009801fe0b46007f8428801fe03da007f80e3801fe039e007f8076801fe0ab6007f81eb801fe1046007f8434801fe11f6007f842d801fe15aa007f8409801fe145e007f80b5801fe02de007f80c9801fe032a007f83d6801fe0f6a007f8524801fe00fe011d8405804760362011d80c180476023a0ae6813dc1c0404f706fd013dc0b3c04f703d7013dc1bfc04f705c1013dc16fc04f705c9013dc0f3c04f70603013dc0b0c04f70935013dc1c8c04f703a503944056e03e6015b837f8056e0df6015b80d58056e0d76015b80108056e0c46015b82698056e0e12015b849f8056e110a015b83738056e0dc2015b83af8056e0d9e015b83638056e023e015b83ab8056e01da015b80218056e01ae015b83778056e0eba015b836f8056e0dca015b82ad8056e0e02015b837e8056e059e015b82ea8056e07ae015b81f78056e0b82015b82de8056e0b76015b82d98056e0566015b85458056e0b9e015b82f98056e0bee015b83088056e079e015b81288056e04b6015b81578056e0802015b80ad809ee09aa027b8543809ee0816027b81d7809ee09a2027b8127809ee132a027b80de809ee037e027b8428809ee0e82027b80b5809ee007606508127c0794049f05bd0127c16ec049f03f90127c0624049f09c303b74056e0426015b80ae8056e0b46015b856d8056e037a0a44808fc1bf4023f05d5008fc1c04023f06ff008fc188c023f05c1008fc16ec023f05b5008fc0694023f0607008fc047c02b702b300adc098c02b705cf00adc180c0bf9011f80d28047e0c0e011f82008047e0dfa011f81258047e01ae011f837d8047e0ab6011f83808047e059e011f82ea8047e0042011f837f8047e0ac6011f81f78047e0c46011f82e08047e0b7e011f82da8047e023e015b82fe8056e009a015b81d28056e04de015b81618056e0842015b82f08056e0bba015b826a8056e0946015b81098056e02ba015b82d18056e0026015b85228056e037a015b80f68056e1406015b806d809e2023f03ef008fc1704023f05bb008fc0ccc023f0603008fc1324023f05cf008fc1784023f04d5008fc084c023f015d008fc168c023f0aed008fc20cc023f01cf008fc0fd4023f0a2f008fc18dc023f0141008fc09bc0841) (ReplayFast.packedGroup 3 0x7982a3801e60dfe007982b1801e610460079837d801e60c420079830f801e60c3a007982da801e60b66007982d8801e60b5e00798021801e601da0079801d801e6019e0079803c8021600f60085838d80216010a011d8008804760cd6011d85138047603aa011d80ca804760e26011d839681caa00bf01f3002fc008400bf0623002fc134c00bf0709002fc24fc00bf0885002fc1b9c00bf06e1002fc1d7c00bf06cf002fc1b1c00bf06c1002fc1af400bf06ef002fc1d7400bf06df002fc1b9400bf043b002fc1c0400bf06fd002fc0b3c00bf05d5002fc015400bf0255002fc089400bf0421002fc006400bf004d023b40066037e001980de800660dfe001982b1800660df6001982da800660b66))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f82d98017e0b62005f831f8017e0b46005f83608017e0d7a005f83ae8017e0dbe005f83728017e0fe6005f83778017e0df6005f82ad8017e0876005f837f8017e0ac6005f84118017e0386005f80e38017e0392005f802f801e6091e007983f5801e60a8e0079803c804760f4e011d82a281d02010b07010042c1bf4010b02cf0042c092c0099) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5f80d58017e0d76005f80108017e0c46005f82698017e0e12005f849f8017e110a005f83738017e0dc2005f83af8017e0d9e005f83638017e010a005f83ab8017e0b5e) (ReplayFast.packedGroup 0 0x17e03e6))))))
def a9 : List (Nat × Nat) := [(12,0x6da357960038817906b035014607d00f8074024011), (28,0x1c407c03d01b20bc051826408001d), (30,0xe203e01e80e006c828c13201d), (42,0x1f00c805c02a4146088), (47,0xe205e41fe0f806c83581a80c8051828013207d03b010005a01d), (63,0x1fe0fd07a03841b60bb), (66,0xe203fc1ac0d4051828013e099), (107,0x17e01700a304401e40d2049), (143,0x7f83f017c0bc05782b4146091), (295,0x17e01700a304401e40e2069)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x103011fc0404047f06fb011fc00e4047f0555011fc1bfc047f00e1011fc0244047f003d011fc0cbc047f0325011fc097c047f0085011fc1c04047f0633011fc0e94047f03f1011fc187c047f05b1011fc0ce4047f0679011fc0d34047f06fd011fc0b3c047f05d5011fc158c047f03ef011fc188c047f05c1011fc16fc047f05bd011fc16ec047f05cf011fc0b0c047f03cf011fc0944047f025b011fc0f54047f0619011fc0abc047f0055011fc1004047f01cf011fc1434047f070d011fc1214047f049b011fc1c2c047f0061011fc0514047f0b0f011fc2c24047f08e9011fc13ac047f003b011fc200c047f065f011fc01dc047f04f5011fc130c047f0377011fc0c3c0611018b81f78062e0dfa018b82ea8062e0502018b80e58062e035a018b80828062e0202018b837d8062e0aaa018b837f8062e01c2018b83808062e059e018b80108062e0ac6018b82e08062e0b7a018b80c5808fe00aa023f8115808fe04aa023f8157808fe0802023f80e4808fe039e023f8242808fe0a0e023f8215808fe0086023f810c808fe12020a7480c5c1c04031706fd00c5c0b3c031705bf00c5c16f4031709bd00c5c26ec0317027f00c5c08fc0317049b00c5c141c031704ad00c5c21dc0317018b0144c0864051301930144c0ff414150281830e80a060c3e028184af80a0603960281808380a06020a0281808080a060df6028182aa80a060dfe028182b180a0610460281838080a060b7a028182dd80a0612c2028180c280a0604fe0281822180a060a1a0281827080a060a260281824280a0609360281828380a06095a0281802180a0600c2028180c580a060a8e0281810c80a0612020281843280a06156e0281842c80a0614560281847b823fa04ff0217013fc07ec04ff06fb013fc155404ff0701013fc1bf404ff02cf013fc1bfc04ff0563013fc188c04ff0225013fc167c04ff0401013fc031c04ff01b1013fc06cc04ff0709013fc25b404ff0125013fc102c04ff06ef013fc09ec04ff05a3013fc287404ff0287013fc010c04ff0061013fc2c3c04ff08e9013fc1d0404ff0145013fc1b9404ff0715013fc1f240e1d027b8271809ee093a027b8257809ee0a8e0af48112c073c044b04e30112c1424044b021f0112c061c132901d582438075609da01d5803082c22039f021500e7c168c148901c9825780726095a01c9810a807260b460a4480c2c1884030b061d00c2c16fc030b05bb00c2c1774030500798310801e60c3e0079830e801e60b7e007982de801e60b76007981f1801e600f2018584c68061606ea018584af8061612c2018580598061602de018582ee8060a016700ab0059c02cc0931016f8245805be017204aa803cc0f8c00f305bf003cc16ec00f305b3003cc16bc00f3016f003cc01e4030b015b00c2c1774030b083900c2c2544030b036d043a405be07c6016f8310805be0c3e016f830e805be0b7e016f82de805be0b76016f84af805be12c2016f80b7806160bba018383168060e07f6095080b7c047402df048d00b7c02ac0941011d8050804760146011d805481462014f04c50053c0284095d007981d2801e6069a007982e0801e60b7e007982d9801e60b62007982d7801e607720079818f801e612de00798532801e613b6007981b9801e60c22007984e4801e60586007984be801e60bba094e802fc1bec00bf0039002fc155400bf06ff002fc038400bf0091002fc00f400bf032f002fc0c9400bf025f002fc021400bf0701002fc18cc00bf007f002fc0e9400bf034d002fc0ce400bf06fd002fc0b3c00bf05d5002fc008400bf0563002fc017c00f30487003cc018400f307c1003cc212400f300f9003cc102c00f30509003cc25bc00f30375003cc131400f300a3003cc029c00f3049d003cc10b400f30225002a4017e0072005f80488017e007a005f81978017e064a005f812f8017e010a005f83808017e0c66005f81d28017e069a005f819c8017e0dfa005f81678017e0baa005f80108017e0dfe005f82b18017e0df6005f830f8017e0c3a005f82e08017e0b7a005f82dd8017e00be007981f1801e6023a0079803c805be00aa016f8112805be12c2016f812d805be12be016f82e7805be0772016f82ee805be12de016f81ba8056e02b6016f8058805be0142041e80adc107402b700a702504047600be011d8380804760dfa011d8167804760dfe011d82b1804760df6011d805c804760146011d805580476023a015b80308056e0f82015b82058056e042a015b84b78056e0a0e015b81ba8130a023b05bd008ec1204023b0475008ec11cc023b0375048a401e608e20079824d801e600c20079810a81f0200bf06fb002fc155400bf06ff002fc038400bf0563002fc03e400bf0b03002fc018400bf02150242400e60e0200398048800e6007a00398319800e600fe003981d2800e6069a0039812f800e6067200398192800e6065e0039837e800e6059e003982ea800e60042003981f7800e60df600398311800e60b66003982d8800e60b5e00398269800e60c7e00398264800e60e12003982ad800e6127e00398442800e60dce00398370800e60ebe00398367800e609aa003982d1800e60072005f82e48017e0bba005f82518017e00be00798153801e604aa007984b6801e613560079806b801e600aa00798205801e60772007981fe801e6091e0079850e801e609a2007980e8801e60326007980578282a00bf01e5002fc079c00bf01ab002fc1aec00bf0021002fc188c00bf04d3002fc1c2400bf093f002fc221400bf06e7002fc1b8400bf075f002fc1b3c00bf06c7002fc021400bf0757002fc16bc00bf05b3002fc16c400bf063f002fc168c00bf06fb002fc156c00bf04c9002fc1c0400bf06fd002fc0b3c00bf05d5002fc0f5c00bf03ef002fc170400bf05bd002fc16ec00bf02af002fc100400bf005f003cc291400f3009d003cc287c00f3040b003cc134400f303f9003cc063400f3096f003cc1dbc00f30375003cc18c400f30961003cc1dd400f30421003cc0f8c1001) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5d5001cc0f5c007303ef001cc1c04007306ff001cc1bec00730091001cc0b3c0073003d001cc0cbc00730325001cc0ce40073025f001cc18cc0073034d001cc0e940073007f001cc021400730039002fc155400bf005f00c5c040c0317010900c5c072c0317007900c5c062c04ff03b9013fc25bc04ff096d013fc0ff404ff0373013fc0dd404ff0401013fc08fc04ff01cf013fc121404ff04f5013fc130c04ff0043013fc018404ff00290542408fe0dfe023f837e808fe0df6023f8243808fe09ee023f8262808fe0086023f8030808fe00520a8480c5c017c031701cb00c5c1bec0317003900c5c15540317070100c5c02440317003d00c5c18cc0317007f00c5c0fc40317033900c5c0fbc0317062300c5c18740317018b011fc144c047f06f7011fc138c047f050f011fc1424047f070b011fc087c047f0187011fc18ec0275018b83808062e07ae018b837e8062e0baa018b80488062e059e018b801e8062e0672018b812f8062e0c66018b803f8062e065e018b81928062e010a018b801c8062e00f2018b802f8062e03d2018b80e58062e0202018b837d8062e0aaa018b81d28062e07e2018b81a68062e0dfe018b82b18062e07de018b81ee8062e047e018b82ee8062e0316027f823c809fe09c2027f826f809fe087a027f826e809fe094a027f8021809fe00c2027f8112809fe042a027f8491809fe11f6027f8587809fe0366027f847c81ed2047f0217011fc017c047f01cb011fc042c047f) (ReplayFast.packedGroup 0 0x1cc1bf40073))))
def a10 : List (Nat × Nat) := [(28,0x7101f00f406c828c13201d), (60,0x7f83f01f00e106d832017c0bb05c028c14009e04e0264082031), (83,0x3f015c0ac05181f0082031), (89,0x1e00a8051810406202d), (142,0x1e00ac054010406202f), (173,0x15c0ac0518240082031), (183,0x3c01580a8051810406202c), (193,0xfc07803a81c80bc05802b41540a4), (194,0x1f80f005d82c015a0a3), (228,0x2f00fc07c02b014607602c010407002c), (231,0x5e00fa07903b0160082038), (234,0x4701f80cc05182780f804101e0074034014), (274,0x2f00fc078032014607903b0160082038), (287,0x1c409704781f80ce057028c13c07c037010406001d), (317,0x2500fc06402b01500a303e00e0060026)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a500cbc0e34032f009100cbc140c032f028100cbc074c032f07c300cbc07a4032f01f500cbc2acc032f090300cbc203c032f074700cbc065c04a7071303964068e046201a3802f8068e007201a3819d8068e025601a3827d8068e043201a383118068e09fa01a383848068e0df601a382aa8068e0dfe01a380708068e0b6a01a381948068e066a01a382fe8068e004201a382b18068e07de01a383808068e0dfa01a383108068e0c3e01a3830e8068e0346025382008094e054e025381528094e071a025380488094e0a06025381408094e03a6025383e18094e03d2025380fa8094e1566025384d78094e101e025383a38094e12360253838981cb20347005f00d1c00e40347033b00d1c04ac034704fb00d1c08640347033500d1c0ca4034706fd00d1c17540347002100d1c1bfc0347056300d1c0fbc0347070100d1c1bec034705c100d1c16f4034705bb00d1c06940347009100d1c11fc034702cf00d1c0184034707c100d1c0abc0347010100d1c094403470adb00d1c173c0347090100d1c17740951012b802f804ae0072012b819a804ae0652012b819e804ae0676012b837e804ae0baa012b81f7804ae0e02012b837f804ae0b82012b82de804ae0b76012b803a804ae02ba012b810d804ae1542012b8080804ae0302012b8434804ae145e012b80d1804ae071a012b8167804ae034a012b8157804ae04a6012b8128804ae0b9e012b8159804ae0256028b856d80a2e0902028b809f811e2025702170095c07ec025705c10095c16f4025706fd0095c0abc025703d10095c188c0257015d0095c1bfc025705630095c086c025707010095c01d402570aa10095c07a40257090d0095c1c240257093f0095c1bbc0257012b0145c101c051701010145c0f5c051708ef0145c042c051706fb0145c1554051700e10145c16d4051705fd0145c0fc40517061f0145c16c4051706790145c208c051705bf0145c16ec0517053f0145c154c051705450145c28f4051700d90145c036c0517076d0145c1df4051707890145c1e44051707950145c0a2c051b05830146c23a4051b07410146c0514051b06e50146c1c54051b013f038740a2e0df6028b82aa80a2e0dfe028b807080a2e1046028b806780a2e0e9e028b835b80a2e0d6a028b835880a2e0d5a028b83ce80a2e0b2e028b829980a2e0b02028b83d5826e204df015d0137c2b6c04df0a550137c11cc04df0013020c4068e042e01a383118068e02ba01a3837f8068e0ac601a3810d8068e0e0201a3803a8068e154201a380f48068e121a01a383848068e030201a384348068e07ea01a385178068e03ea01a382038068e0df601a380708068e0b6a01a382fe8068e07e201a3837e8068e012201a381258068e059a01a380d28068e04c601a3831b8068e080201a381378068e04ba01a380e98068e120601a380b48068e163201a384d78068e11d201a380d180a2e0e2a0144812ec139404bb014102174017e0df6005f82aa8017e0dfe005f80708017e0b6a005f83118017e0072005f81948017e066a005f82fe8017e067a005f819d8017e0042005f82b18017e07de005f83808017e0dfa005f802f8097604fe025d8048809760496025d816680976034a025d8131809760802025d81cb80976072a025d8140809761542025d80c08097603d2025d80fa8097604ba028b80ae80a2e10d2028b851780a2e07ea028b81f480a2e0c6e028b813780a2e0512028b827280a2e0282042e8144c074c051309030144c26bc051303fd0144c0fec1315025d810b809760676025d813f809760e02025d837f809760ac6025d8010809760b6a025d8311809760652025d819a809760bfa025d837d8097601c2025d82aa8097607de025d8048809760dfa025d812580976059a025d80d2809760802025d8140809761542025d80fa8097603d2025d808580976072e025d813180976080e025d81f8809760baa025d82df809760b7a025d82dd8097609fa025d8281809760e12025d80e98097615a6025d834280976127e025d858c8097607ea025d8278809760e8a025d831b80976113e025d84748097604ba0289825e80a2610da028984e180a2600ee04968140c098c050305c10140c16fc050303db0140c01d4050300710140c25a4050306370140c140c050304270140c0904050302390140c0fd4050306130140c13c4050304bd0140c0b0c050301a10140c1774050308b50140c028409510091804880a0600c20281803a811fa0123027f0048c101c012305b50048c188c012305fd0048c0fc4012307010048c1bfc012301ab0048c1aec01230aa10048c0604012301e90048c02440503047f0140c1224050307570140c120c050308690140c074c050301690140c1b1c050307090140c2c64050306cf0140c24fc050306d70140c1bbc050306df0140c1d040dc9027f810d809fe040605028048c085c012300610048c1bfc012300430048c1bec012300e10048c158c012306230048c0404012301030048c07a401230b130048c024404ff018b013fc057404ff021b013fc19f404ff016b013fc243404ff06f9013fc23a404ff070b00a24062e042e018b83118062e09fa018b82818062e0e12018b84708062e127e018b83a2823a2012301f50048c0604012301030048c0184012306ff0048c010c012306fb0048c0384012306fd0048c19440123003d0048c032401230ad302814017e0df6005f82aa8017e0dfe005f80708017e0b6a005f83118017e0072005f81948017e066a005f82fe8017e0676005f837e8017e0baa005f80108017e0ac6005f81f78017e0e02005f82e08017e0b7a005f82dd8017e0b66005f82d88017e071a005f81678017e074a005f81da8017e034a005f81578017e12da005f84d38017e1366005f81e88017e04a6005f812a8017e04a2005f81fa8017e06aa005f81ba8017e0706005f81c08017e0b9e005f84e48017e1302005f82ee8017e03d6005f80ad8017e01f2005f80818017e0302005f801e8017e08fe005f802181942007b015d001ec086c1461) (ReplayFast.packedGroup 3 0x5f819d8017e0dfa005f82ea8017e0042005f82b18017e07de005f83808017e0b82005f82de8017e0b76005f802f804ae02560197827e8065e09f6019783848065e04320197849f8065e0e8a019780d18065e07e6019780b18065e02c2019782738065e11d2019780cb8094e034a025380488094e08fe025381678094e074a025380218094e00c2025383e08094e0076025381578094e0206025381288094e0ca20253832f8094e0b9e025381fa8094e09e2025381598094e05ea09ac80cbc08c4032f021900cbc188c032f04fd00cbc1c24032f06fb00cbc1554032f06ff00cbc0384032f05b500cbc17f4032f056300cbc1c04032f06fd00cbc1884032f061f00cbc1874032f040100cbc0a9c032f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5630095c208c025707010095c1f04025701010095c040c02570adb0095c27e402570b090095c062c025703f30095c0f24025704e70095c15fc025709e50095c1eec025707a30095c0ef4025704a90095c022c02570821027d4017e042e005f837d8017e0dfe005f80708017e0b6a005f83118017e0072005f81948017e066a005f82fe8017e07e2) (ReplayFast.packedGroup 1 0x25704bd0095c11fc025700610095c1bfc025700430095c1bec025705550095c03840257))))
def a11 : List (Nat × Nat) := [(30,0xb001f40c205e02c010404001d), (47,0xe203d01b20a304c81f408201d), (72,0x7101fc0e006b035014609e03e816008201d), (149,0x1c407f03f41f40f907a03801800ae051827810006002d010403a014), (197,0x11e07f038014609e03001680a803e01b808003e01a), (302,0x3f81900a304801f80c2051), (311,0x4701580a304f02400fa06101d808003a014), (319,0x1fc0e005182040fa041), (320,0xfe070036c1800be05d828c13e09604001d808203e01e00e004201d), (324,0x2fc17c08003f81e20e806802000fe07d03b017007c03b)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6fb0088c092c022302cd0088c0694022302630088c10040223038d0088c017c022304d70088c13540223015d0088c0804022301d30088c0364022307410088c16ac0223093b0088c29ec022306850088c0504022304cd0088c1f14084100d981008036602d200d9849c8036603ee08688058c1bfc016306fd0058c1bec016300ed0058c03bc016304770058c135c0163038d00d24017e0b82005f82df8017e0bc2005f81d180b0a005b05b50016c188c005b00390016c0ca4005b03350016c17f4005b03f10016c0cf4005b06fd0016c1754005b00210016c1bfc005b05630016c0fbc005b07010016c1bec005b05c10016c16f4005b05bb0016c0384005b05550016c065c005b00750016c02c4005b01a50016c017c005b05e10016c0e8c005b05cf0016c0f3c005b02510016c0964005b025b0016c0abc005b02cb0016c0b3c005b028b0016c0404005b01030016c0604005b028d0016c083c005b00d90016c010c005b0adb0016c05c4005b09f90016c0fcc005b0a110016c28d4005b03c90016c2794005b03cb0016c0fa4005b002d0088c25fc022303bd0088c108c0223013f0214403660df600d9837e80366052600d98062803660b6a00d98311803660bfa00d981f8803660dfe00d980708036600ea00d9808080366020600d9814680366041e00d9808480366020e00d9838080366074600d980d5803660d7600d98310803660c3e00d9830e803660eae00d982418036608f200d9823a803660d8e00d9838480366037200d9836780366127e00d98489803660dae00d98377803660e2600d9836f803660dca00d983f980366022200d9806c8067e01b6019f83258067e0522019f80cf80a5e0e5a072a8088c1fcc022301f50088c187c0223061d0088c2474022309390088c1cb4022307410088c1cac022301590088c16b402230111056e40a4e0b6a0293831180a4e0bfa029381f880a4e0df60293837f80a4e01c20293803a80a4e02020293808180a4e051a0293810780a4e03ea0293808580a4e020e0293838080a4e0746029382aa80a4e0dfa029380d580a4e0d760293831080a4e0c3e0293830e80a4e051e029383ab80a4e09060293823c80a4e08ea0293836380a4e0e12029380dc80a4e0ffe0293836780a4e127e0293848980a4e0dae0293837780a4e0e260293836f80a4e0e5a0293837280a4e0fe60293839580a4e05220293806d80a4e1272029383a080a4e02b2029382d680a4e02220adc8148c06ac052306bb0148c1d5c052306c70148c1b3c052306d70148c1b7c052306e50148c1fcc052301450148c188c052304830148c1c24052306ff0148c158c052307010148c27e405230b090148c0f240523047b0148c1eec05230aa50148c11cc052303bd0148c1fec0e29028f802180a3e02e206508146c085c051b06ff0146c1bec051b06230146c1444051b06f90146c1224051b070b0146c010c051b08510146c0514051b08e90146c05ac051b003b032840a2e0b7a028b82dd80a2e01ee028b807c80a2e041e028b81f180a2e098e028b84b180a2e0146049e802fc02c400bf01a5002fc065c00bf0075002fc017c051706fb0145c1554051706ff0145c0384051705b50145c188c051700390145c0ca4051703350145c17f4051703f10145c1bf4051705d50145c0084051705630145c1c04051705c10145c16f4051705bb0145c068c051705170145c0b3c051703a50145c0abc051703d10145c0944051705cf0145c1774051702530145c03dc051700f90145c21240517040b0145c029c051705090145c0dd4134d025382438094e0086025382878094e0202025380818094e10a202538141819420347007500d1c1bec034706ff00d1c03840347070100d1c083c03470aa100d1c040403470103010c402c6032e00b1803a802c600be00b1837d802c60dfe00b18070802c60b6a00b18311802c6007200b18194802c6066a00b182fe802c607e200b1819e802c6067600b1837e802c60baa00b181f7802c60e0200b182e0802c60b7600b18153802c6054a00b181c6802c6034600b182e7802c6056600b182f0802c60bba00b1828b802c609c600b18257802c6041e00b18550802c6020200b1807e802c6020600b180c0802c60f7e00b1827b802c6043200b181ec802c606ae00b183e2802c604ee00b184c8802c6085a00b181e5802c601620ae8810cc085c04330623010cc143c043306f7010cc1c2c04330145010cc1bfc043306fb010cc121c04330043010cc2144043308e104744068e007201a3837e8068e071a01a381ca8068e0df601a381528068e054e01a382008068e032e01a3803a8068e00be01a3837f8068e01c201a382da8068e0c4601a381948068e066a01a382fe8068e067601a380108068e0ac601a381f78068e0e0201a3812c8068e034602198202808660576021981d1808660c260219828b808660c6e0219810780866090e021983e08086602e2021980fa8190a0347021700d1c0f3c034705c900d1c01d4034706fb00d1c1bfc034700e100d1c0fc40347056300d1c0f5c0347070100d1c188c034705c100d1c16fc034702c300d1c0f540347026300d1c1844034709e500d1c145c034706f700d1c143c0347048700d1c083c0347070b00d1c05c4034707c100d1c05140347082f00d1c040c0347015900d1c238411d10197802f8065e0b6a019783118065e0072019781948065e066a019782fe8065e07e20197819d8065e0dfa019782ea8065e0042019783808065e0df6019782e08065e0b7e019782dd8065e0a02019782f08065e0746019782e78065e04a2019780cb8068e054a01a381ca8068e058601a3830882792032f05c100cbc16ec032f06fd00cbc1754032f070100cbc1784032f05cf00cbc0f3c032f043f00cbc13f4032f03dd00cbc16f4032f01a500cbc0abc032f047f00cbc0b2c032f02cf00cbc0184032f04bd00cbc140c032f012b00cbc102c032f020d00cbc27ac032f09b300cbc2a94032f04fb00cbc0e1c032f038500cbc139c032f036b00cbc22340951) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x75d002dc1b7c00b706e5002dc10ec00b704cf002dc16d400b705fd002dc158c00b70701002dc1bec00b705c1002dc16ec00b70409002dc05c400b701f1002dc178400b703a3002dc173c00b703cf002dc04d400b70741002dc238400b7003b002dc06d400b7005b008dc2b8402370653008dc27dc02370b09008dc046c0283027d00a0c0fcc028304cb00a0c128c0283036f04d4404d60e020135837f804d602b201358428804d602fa01358518804d60c8e01358205804d6026a014185528132a022301f30088c02c4022306230088c134c022307090088c24fc022306ef0088c1d74022306df0088c1b94022304cf0088c16d4022305fd0088c1bfc022305630088c0f5c022307010088c1bf40223) (ReplayFast.packedGroup 2 0x11b83288046e02fe011b85188046e0c8e011b82058046e025a011b84b68046e06aa04cc802dc07cc00b706ff002dc11dc00b70043002dc188c00b704d3002dc1c2400b7093f002dc221400b706e7002dc1b8400b7075f002dc1b3c00b706c7002dc1b0400b706bd002dc1bbc00b7))))
def a12 : List (Nat × Nat) := [(22,0x7101e80d9051826408201d), (45,0x1c407c83d01c00d606a03001700a304f01fc0b004902000f804001d), (47,0x1fa0db05f02ec14609a), (88,0x7101f20c0051826408003f), (108,0x3800fe07d03d01840b005701f00dc04001d), (136,0x3880f907003581a80c0051827c132058024810004001d), (141,0x1fe0fa07b036c1800be05181840bc05c02c012408003e010007c034016), (209,0x3880fc05182780fe07c030816808201d), (268,0x1c408f04701f80a304f01fc0f806102d00f804001d), (297,0xa083f014609e03e01840b403e01d808003a016), (326,0xe204782380fe05182780fc06102d00f804001d), (327,0x11e03f818407c03b010007c03a016)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7382d9801ce0b6200738267801ce06760073831f801ce0ab600738380801ce0dfa00738300801ce0c6a0073846b801ce0c66007381a1801ce067200738264801ce04be007381ff801ce0b9a007382ea801ce07de0073837f801ce01da00738039801ee0596007b8151801ee056e007b825b801ee1332007b81e3801ee00f600a5826880296078200a584a18029606d600a5825180296162200a5821080296063e00a583188029613b600a5824780296069600a580c680296013e00a584458133200f701f3003dc135c00f701af003dc1d7400f706df003dc1b9400f70623003dc134c00f70709003dc24fc00f70187003dc066400f7009d003dc07e400f701cd003dc212c00f703f5003dc05dc00f700b5003dc26b400f704cd003dc0bd400f704cb003dc04dc00f7010f0526401ce03e60073837d801ce0b5e007382d9801ce0b620073819d801ce0c7e0073826b801ce035e0073830f801ce022a007382ad801ce0e020073837e801ce0c020073831a801ce11ae00738319801ce06860073819c801ce099200738192801ce0cf20073812f801ce0c4600738269801ce0e120073849f801ce110a00738373801ce0dc2007383af801ce0d9e007383ae801ce0dbe00738372801ce0fe6007381ff801ce0b96007382ea801ce07de00738411801ce0dfe00738310801ce0c3a007382e0801ce0b7e007382de801ce058600738157801ce0c2a0073830c801ce07a20073812a801ce00aa0073806b801ce091e0073850f801ce03f2007380e8801ce038e00738067801ce00ee0073803d801ce096e00738052801ce0816007381b1801ce0782007381d3801ce09a200738088801ce00e6011b848d8046e0e26011b83968046e0e56011b82c98046e031e011b82f68046e138204ca8088c04bc022301430088c1334022304210088c08f4060d00a582df802960b7a00a584a18029613b600a581fd8029607d200a580398029609a200a581be802960712098c8039c16fc00e705bd0039c081400e70a0d0039c190400e703fd0039c0f8c1319006383808018e0dfa006383008018e099e0063819d8018e0c6a0063846b8018e0c66006381a18018e080e006382d78018e0b66006382d88018e0c7e0063819c8018e09920063812f8018e07fe006382e68018e0baa006381f78018e0df60063830f8018e0c3a006382df8018e0b7a006382048018e059e006381a68018e0762006384b78018e13b6006384668018e1286006384b68018e07fa006381f48018e09a2006384af8018e07f6006382008018e054e006380c38018e013a006384cc8018e03a2006385078018e07c60063832c8018e091e006384b28018e014a006381238018e131e04b6801cc00b400730601001cc172c007306fd001cc175400730021001cc1c0400730623001cc1704007305bf001cc16f4007305b5001cc0fdc007300390031c0ca400c703930031c0e6c00c706250031c17f400c701a50031c11dc00c701f10031c0b3c00c703a50031c0b0c00c707d504b6400e603e60039801c8018e07ee006383118018e0042006382698018e0e120063849f8018e0dde006383ae8018e0dbe006383728018e005a006383008018e07fe006381f78018e0dfe0063837d8018e0c3e006382d98018e0b62006382d78018e0c7e006382ad8018e00c60073808a801ce09ae007380d2801ce01de007380d7801ce040e0073823b801ce148a00738021801ce02e2007380fc801ce00b600738416801ce1266007382fb801ce0e5207228031c07cc00c706fb0031c16bc00c705b30031c16c400c700210031c18fc00c7055b0031c1c0400c706fd0031c00b400c706010031c18d400c708d70031c00e400c703f70031c188c00c704d30031c1c2400c7093f0031c221400c706e70031c1b8400c7075f0031c1b3c00c706ef0031c1d7400c706df0031c1b9400c703ff0031c172c00c705d50031c1bfc00c705630031c0f5c00c703ef0031c170400c705bf0031c16f400c705b50031c0b3c00c702c30031c0f5400c707d50031c013400c704770031c2a2c00c705f70031c184400c7099d0031c08b400c7004f0031c016c00c70a450031c287400c704010031c093c00c7096d0031c0ebc09a1005b837f8016e0df6005b80768016e037a005b80df8016e10a2005b83a08016e02d6005b801d81942009f07010027c1bf4009f02cf0027c1bfc009f06fb0027c16f4009f040b0027c0874009f09430027c25bc009f04d10027c0fec009f037f0027c0ff4009f037b0027c0dac009f03750027c1964009f04a30027c12dc009f048f0027c027c1111004d8380801360c46004d82da80136034a004d8131801360c0e05fc801cc00b400730601001cc008400730701001cc1bf40073061f001cc0f6c00730063001cc11dc0073024b001cc0b34007301a5001cc181c00730393001cc01340229002d8010800b607de002d8380800b60dfe002d837e800b60df6002d8311800b60b6a002d801c800b60676002d819e800b60652002d819a800b60bfa002d80168013e099e004f82648013e00b6004f81ed8013e00c6004f8027801ce00e60111823b8044608420111812580446059a011181318044612d20111831b80446009a011183e28044600be0111811c8044607ea0111826b80446099a0111826a80446096e0111809680446034201118100804461466011180fb81a1a00b701f3002dc008400b70039002dc00b400b700b1002dc188c00b704d3002dc1c2400b7093f002dc1bbc00b7075d002dc1b7c00b706e5002dc0cf400b704c9002dc0cec00b704cf002dc16d400b70329002dc0cd400b705fd002dc1bf400b705d5002dc1bfc00b70563002dc0fbc00b70701002dc170400b705bd002dc16ec00b70111002dc11dc00b70043002dc016c023704d7008dc0e34023702cf008dc0e94023702af008dc0f4402370251008dc173c023705e1008dc1774023704d5008dc128c0237015d008dc046c026b03f5009ac05ac026b096d009ac1d04026b040b009ac0ed4026b0867009ac064c09a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7384c7801ce063e04be8031c187c00c701150031c069400c706fb0031c155400c706ff0031c038400c706fd0031c175400c707010031c170400c705bf0031c16f400c705bb0031c121400c704890031c11e400c702090031c06bc00c70aed0031c072c00c708450031c2c0c00c704190031c0f8c00c700630039c0abc00e702550039c015400e704710039c02ac00e700b90039c11cc00e704810039c0dac12a1006383808018e0dfa0063837d8018e0596006381518018e08ea006383188018e01460470801cc00b400730021001cc187c007300390031c133c00c7033b0031c018c00e701150039c01cc00f701a5023b401ce004200738016801ce007200738031801ce09ae0073837d801ce0b5e) (ReplayFast.packedGroup 2 0x7b82aa801ee0a0e007b8285801ee09ba007b80c6801ee041208ea8039c16fc00e705bb0039c0f8c00e700ab0039c028c00e700b90039c01cc00f703cb003dc281c00f70103003dc03dc00f7040b003dc276c00f7031f003dc091400f7083900b7401ce0b7e007382de801ce1302))))
def a13 : List (Nat × Nat) := [(22,0x3880f406c828c13201d), (28,0x3880d9051826408001d), (38,0x7101b20d4051827c136099), (39,0x3880ff07e83e81ea0de06e030014608103c818408003c), (45,0x1b68d5e1c40bc83581a8061010007c03a01a), (49,0x7101fc0fd07c03641900c005e028c14009904a01d008201e), (57,0xe106f03701800be05e02a01460a0048822008203e01e00e0062029010007c034016), (61,0x5e01fc0f80780320146074038010406e029)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x738263801ce044200738330801ce020200738081801ce051a007380b381942003b0061000ec1bec003b0555000ec1bfc003b0563000ec007400e705150039c140c00e704c70039c088400e70a450039c072c0cc1001d810b8007600c2001d837d800760aaa001d837f8007601c2001d82b1800760c46001d8136800760f82001d8080800760396001d80fa80076148a001d82868007609fe001d83868007610a2001d8499800760e16001d80a2823a2001706fb0005c00e4001705550005c1bfc001700e10005c00b4001706010005c0ffc001705cd0005c172c001706fd0005c1754001700210005c158c001703ef0005c1c04001705c10005c16fc001705bd0005c16c4001705af0005c0fdc001703250005c0ce40017025f0005c18cc0017033b0005c0fc4001706350005c101c001703430005c235c0017000b000ec1024003b02cf000ec0d34003b0085000ec0ec4003b02c3000ec276c003b08cd000ec250c003b096d000ec25bc003b03d5000ec0fa4003b03fb000ec1004003b02a7000ec0ff4003b0999000ec007400e703770039c01ec00e700610039c02ac00e704f30039c007c00e703df0039c259400e702470039c0924131d001f80f28007e0c46001f82828007e0e12001f838a8007e028a001f83f98007e0dca001f836f8007e0dae001f83678007e078e001f81f48007e00e6001f83b78007e07c6001f81248007e050a001f807c8007e0852001f82558007e01fa001f800f82502015702170055c0184015705550055c188c015708490055c0404015701030055c072c0157009d0055c14340157070d0055c13d40157070b0055c197c015701450055c00ec015708e90055c151401570b090055c27e4015704eb0055c0dbc0157031b0055c12b4015700130215401ee090a007b823c801ee0902007b804e801ee043e007b80c3801ee03a20a0c800ec0ff4003b061d000ec187c003b095f000ec0fa4003b06fb000ec1554003b06ff000ec0384003b0563000ec1884003b05bd000ec16c4003b05af000ec2774003b0315000ec2594003b03df000ec1964003b03e3000ec007400f70485003dc120400f7021f0423400760df6001d82aa800760dfe001d80708007607fe001d82b18007607ae001d837e8007600c2001d803d800760206001d8084800760396001d801480076013a001d8261800760856001d800e82a12005306fd0014c1bec005304bf0014c10a40053001d05424002e0e02000b837e8002e005a000b83008002e0676000b831a8002e11ae000b83198002e0686000b812f8002e0672000b837d8002e0072000b82aa8002e0dfe000b80708002e07fe000b82e68002e0b96000b80108002e0ac6000b81eb8002e0c3e000b808a8002e034a000b80318002e00c2000b8005800a6059600298014802ae01ee00ab8424802ae01f200ab803d802ae081600ab80558043e0146010f84a18043e097e010f81b5812820053002d0014c1734005306fd0014c17540053025f0014c1bec0053000b0014c0a8c005309990014c0ce40053033b0014c2374005306ff0014c1c04005302b70014c0b2c005300390014c0084005305cb0014c0ffc005306010014c18d4005300630014c0184005300430014c187c005301150014c0694005308d70014c18cc005303430014c0c94005300e10014c158c005303ef0014c18840053061d0014c16f4005305b30014c16c4005305af0014c06b4005300290087c26b4021f010f0099c0fa4026703630099c250c026703fb0099c0bdc026706770099c0c4c026703150099c257c026709650099c1964026703e30099c04cc026b0515009ac141c026b04c3009ac0834026b01990504404ce035a01338099804d60a160135810f804d6030e06408099c08240485002980e5800a602060029837d800a60aaa0029837f800a601c20029837e800a607ea002981a5800a6142200298328800a6019200298097800a615da00298104800a609f2002980148131a025f04f50097c00a40985011b81f18046e080e011b82d98046e0b5e011b85618046e06d6011b84a78046e12fa015a803dc0d0c00f70407003dc16cc00f705b1003dc16bc00f700f7003dc212400f700f9003dc102c00f703e3003dc250c00f70073003dc2b0c00f7036b003dc253c00f7015b003dc029400f7031f003dc0d2c00f709c904be401ce0c3e0073830e801ce0b7a007384af801ce0cb204988005c00e4001700210005c00b4001705cb0005c1734001703ff0005c0ce40017025f0005c0cec001706010005c18d4001700630005c0184001706ff0005c010c0017061f0005c0454001707010005c1bf4001708d70005c18cc001703430005c0c94001705b10005c19e4001706fb0005c1554001700e10005c1754001705630005c0fbc001705c10005c16fc001705bd0005c0b0c001702af0005c1854001706190005c0f44001702550005c01540017010f0005c002c00e7049f0039c126c00e701af0039c082400e707c10039c072c1489000b80308002e0aaa000b82df8002e0b7a000b80398002e0016007b80e5801ee037e007b807c801ee140e007b81f1801ee016e007b8051801ee0796007b84c78107a001703e90005c0184001704070005c15540017011b0005c04b40017021f0005c08240017007b0005c13940017042f0005c2b0c0017000b0097c02dc025f04ef0097c005414f9012d8105804b6080e012d82aa804b60c46012d8286804b60e1a012d8270804b60a2a012d8215804b60e16012d8106804b60016012d805b804b6028a012d803d804b614fa012d83f9804b61586012d800a81c7a023703e9008dc1554023707c1008dc040c023701ad008dc281c0237065f008dc0f2c02370111008dc1384023704f5008dc0c4c02370303008dc01ec023703fd03e540446143a0111852280446031a011180d78139200e705550039c01cc022300f90088c040c022301cb0088c197c022303150088c13e4022304f50088c1364022302090088c063411d5010f80998276a014b03c10052c0c7c13b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5b50039c0b3c00e703a50039c0b0c00e707d504b6400760016001d837d800760072001d82aa80076005a001d83008007607fe001d837e800760baa001d8010800760dfe001d82b18007607de001d8380800760b82001d82de80076133a001d81f6800760c0e001d830480076034a001d8157800760596001d816780076003a0073823f801ce090a00738244801ce08f20073823a801ce00ea00738110801ce035e00738576801ce03960660800ec1bec003b06ff000ec0384003b0563000ec1bf4003b0061000ec007400e700c90039c01cc00f7026d003dc06bc00f707c1003dc13fc00f701030147401ce00c20073837f801ce00860073837d801ce0aaa00738070801ce0ac60073828a801ce0a06) (ReplayFast.packedGroup 2 0x7b8005801ee0072007b8016801ee0c02007b82e5801ee0dfa007b82ea801ee07de007b8311801ee0b6a007b8194801ee0726007b81cd801ee0c4a007b82fe801ee034a007b81f8801ee00e6007b8048801ee0a02007b80d18145a00e707010039c1bf400e706230039c170400e705bf0039c16f400e7))))
def a14 : List (Nat × Nat) := [(5,0x3880e106c828c13201d), (14,0x7101f00d9064028c13201d), (15,0x1f00f507803441900c0057828c112070027810407c03c01c00a004001f), (20,0x1c409704781e00ae05182400e006e018008003e01a), (57,0x1c408003fc1ec0db06a02f01700a3), (61,0x3880f906c828c13201d), (82,0x3f41e20e106f0370140091), (136,0x5e01fc0c805182000f207402c00e006e029), (141,0xfd07d03c41da0e106802b81460a004e0238082031), (150,0x17807f03f41f40f807083201800a304802040f0074028010407c03c01b80a404001d), (151,0x3e019c0ae05181e003e00f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18367800060d8e000183b7800060d82000183ab800060d7a000183998000610de000184ff800061506000180938000607aa0001800080426000601098003804260312010982a0804261612010984fc8042604fa01098460804260e320109838a804260e3e0109855481dca00730701001cc1bec007303ef001cc002c0073055b001cc03fc0073002d001cc154c0073059d001cc168c007305a7001cc1bfc007303d7001cc040400730935001cc0414007305e1001cc188c00730709001cc24fc007303ff001cc100c00730021001cc1704007305bb001cc2684007305f3001cc17fc00730603001cc1ca4007305cf001cc085c007306fb001cc156c007300ff001cc154c0073059d001cc168c007305a7001cc1bfc007303d7001cc040400730935001cc041400730623001cc1c24007303ff001cc07d4007301cb001cc038400730403001cc1c04007306fd001cc06ac007306bb001cc170c0073029f001cc0a74007305d3001cc00e4021309950084c02ac021302650084c1014021302bb0084c0424021f04650087c1be4021f086b0087c1c2c021f01450474404260c860109849c8042607ea0109839e8042610de0109828e804260eae01098372804260d8e0109836f804260dae06ce8055c1c0401570a870055c0ebc01550105810b804160c4601058231804160dee01058435804160e16010580a2823a20157093f0055c2214015706e70055c1b84015706d90055c1b44015700ff0055c0404015706fb0055c156c015704030055c1bfc015705630055c1c04015705c10055c16fc015709d50055c0e84015709a90055c0b0c015703d50055c2c24015709f90055c01ec015701890055c1134015704350055c1dc4015704930055c27fc015701270055c1b040157036f0055c14ac015706bd0055c09f40915007b810b801ee08ba007b838a801ee10d6007b80a2823a2007305a3001cc0ffc00730551001cc0414007300ff001cc1bec0073055b001cc1c04007306fd001cc031c007300c9001cc06dc007301af001cc2c9400730465001cc118c0073044d001cc2a1c00730a2b001cc0ebc007300b9022e400b603d2002d80e5800b601fe002d8080800b60df6002d82ad800b60806002d8005800b60dfe002d82b1800b607ae002d81f7800b60e02002d837e800b60356002d8311800b60b82002d82dd800b60122002d8522800b6143a002d82cf800b60802002d8064800b60366002d80d8800b6164a002d8092800b60e66002d8225800b608ca002d8360800b6059a002d8363800b60d9e002d836b800b60dbe002d8372800b60a3a002d83f9800b6028a002d8385800b6003a002d8016800e613420039839e800e60be6003982ff800e60c0600398394800e610b60039837b800e60bc200398543800e60b9e003981d7800e60ba60039822e800e60312044c8016c1bf4005b07010016c0b34005b000b0016c0084005b03d70016c1bfc005b05c10016c16f4005b06090016c1814005b02af0016c21bc005b05d30016c0aec005b044d0016c25b4005b09ab0016c0624005b0379022e400760b82001d82de800760b8e001d830080076055e001d830482682001700210005c0fbc001707010005c1bfc001706fd0005c1bec001706230005c1704001705bf0005c16f4001705bb0005c16d4001705d50005c00b4001705cb0005c0ffc001706010005c00e4001705550005c002c003b007b000ec18d4003b001d0055c235c0157022d0055c0c9c015705fd0055c02ac021302cf0084c0b0c0213004d0084c0424021f047f0087c1214021f00750087c0884021f0aa10087c072c021f0a450087c2874021f04010087c0fe4021f00730087c270c021f03af0143404260b6a01098311804260bfa01098380804260b82010982df804260dfa0109816780426058601098308804260b7a010983ea8042607aa010981f8804260df6010982aa804260dfe01098070804260ac6010982dd8042600c2010980848043e0a1a010f827f8043e0e1a010f83858043e028a010f801d8043e01ee010f84248043e01f2010f82058043e0a0e010f81f18043e12de010f84a18043e06ea010f81b58043e12c6010f81be8043e0986010f82568043e1122049a801dc085c007706ff001dc1bec00770101001dc040c00770851001dc23a40077016b001dc00ec0ca101098030804260b6a01098311804260bfa01098380804260b82010982df804260dfa0109816780426058601098308804260b7a010983ea804260df6010982aa804260dfe010982b180426021e0109808481f02021f07010087c1bf4021f02cf0087c16f4021f05bb0087c102c021f02210087c087c021f096f0087c250c021f04fb0087c0dec021f037d0087c0dd4021f036b0087c270c021f04bd0087c12a4021f0891024b40426039601098080804260b6a01098311804260bfa0109837f804260df6010982de804260b760109852280426143a010982cf804260802010980d9804260362010981fc804260e120109803980426024a010984e180426075e010983778042601fa0109842880426092e010980c4813ea01fb0217007ec16d401fb0623007ec17f401fb03f1007ec23a401fb0741007ec051401fb06e5007ec1c5401fb06df007ec093c01fb06d70367402ae0b6a00ab8311802ae005a00ab8300802ae00f600ab800e802ae064e00ab82fe802ae07e200ab8005802ae0df600ab837f802ae007200ab8070802ae07fe00ab8010802ae0ac600ab81f7802ae0c3e00ab808a802ae034a00ab8055803f60a2a00fd8281803f6091200fd8110803f600ea00fd83e0803f6020200fd808180a32015706fb0055c1554015706ff0055c158c0157026d0055c02ac01fb04ff007ec11fc01fb0091007ec018401fb01cb03e0402ae042e00ab837d802ae0aaa00ab837f802ae01c200ab82b1802ae0c4600ab803a802ae0f8600ab8080802ae020600ab80e5802ae012200ab8286802ae0e1a00ab8242802ae0e1600ab8021802ae10a200ab8470802ae028a08e88048c06bc1489) (ReplayFast.packedGroup 3 0xa59001cc1b5c007309f9001cc19ac007306cf001cc148c00730537001cc1b1c0073071b001cc1b040d790001810b800060416000180f2800060c4600018016800060b3a0001838480006127e000182d3800060b46000181ff800060aa6000180e58000601fe00018080800060df6000182ad80006001600018010800060dfe000182b18000607ae000181f7800060e020001837e8000603560001835d800060b82000182df800060b76000182da800060b66000182d8800060b5e0001849a80006020a000182f0800060072000182f8800060bee000181f6800060c1200018302800061512000183948000611d2000182e7800060e46000180a280006053a000182e9800060dca0001836f800060dae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1010000c1bec000306ff0000c03840003055b0000c002c000305630000c0fbc000306230000c16d4000305b30000c16c4000305af0000c00b4000305530000c1674000305a70000c1c240003093f0000c000400730745001cc10fc0073045b001cc1fcc007309ff001cc049c0073086b001cc1b940073052b001cc23a4007306df001cc01240073) (ReplayFast.packedGroup 0 0xc085c0003010d0000c03fc0003))))
def a15 : List (Nat × Nat) := [(0,0x7102820e006c828c100079020808003c01d), (5,0x1c406c828c13201d), (14,0xf807b03d41c00d905f02dc146098), (29,0xdd81c40a081840b403e010007c03a01a), (61,0x75608c03c014609803801680b005401c00dc040014), (72,0xbc02000fe07903a0160070037), (85,0xeac1c40a083fc1fa0f407003701800be05e02a014609803c81a40b405802a008003a014), (126,0x3ab1b681e00d606a02e014608803c81a40ac054), (130,0x11807e028c13007c03901680b005401c00dc040014)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15f82108057e0026015f80358057e02be016581e38059613fe01658029805960376016584fa8059611e6016580b081d0202bf06fd00afc174c02bf05a300afc1bec02bf055b00afc1bfc02bf056300afc1c0402bf05bd00afc16ec02bf09c300afc258c02bf03f900afc0da402bf03e300afc287402bf04d100afc06f402bf01c300afc07b402bf08fd04fc405560dfa015582e9805560e0201558166805560dfe0155837d805560b7a015582dd8055604e6015581148055613e2015584b3805561386015584b180556096e015581e5805560476015581fc8055606d2015581f18055601d6015582668055609a2015580cd80556032607f6809bc04d4026f06fd009bc1c04026f02cd009bc002c026f0021009bc114c026f0543009bc1bec026f055b009bc100c026f03ef009bc16c4026f05af009bc04cc026f0155009bc123c026f05d3009bc0154026f0973009bc057c026f03d1009bc1824026f0a4f009bc267c026f05f3009b4057e04e6015f80a08057e069e063680aac1bf402ab040300aac04cc02ab04c900aac1c0402ab02cd00aac150c02ab06fb00aac156c02ab018d00aac031c02ab09ff00aac293c02ab03db00aac01ac02ab03d100aac030c02ab00c900aac18dc02ab042100aac25a402ab099500aac0fd402ab035300aac0d4402ab023900aac07e402ab04d700aac133402ab04b700aac06841429013580f9804d60042013583ae804d60dbe01358372804d60a3a01358311804d609a601358384804d6127e0135837e804d60e0201358166804d6001601358229804d60a860135837d804d60ab601358201804d60dfe013582b1804d607de013582df804d60b76013581ea804d6056601358131804d6021e01358264804d602660135809a8055607b6015580358055608420155809b80556149e015581e880556006e0155806480556018a015580a080556091e015580c680556132a015580de8055603820155851680556132e015582a38055607c601558251805561072015581e480556046a0155851c805560996015580aa8057e02be016583948059600ea073c80a0c043c0283062300a0c187c0283061d00a0c1704028305bd00a0c16ec028305b500a0c174c0283005500a0c08ac028302af00a0c25840283060700a0c04540283095f00a0c17f40283035300a0c0ee40283031f00a0c17fc13b501378264804de0df6013782ad804de080601378380804de0dfa013782de804de0b76013780dd804de018e01378247804de0ba60137802a804de0456013784b0804de07f2013784ca804de143a013780d7804de0b460137826b804de09aa013781d88233a018f01bb0063c0204018f06fb0063c156c018f06fd0063c0634018f09950063c2874018f00c7009bc154414590135837e804d6080601358229804d6026601358264804d607aa013582a1804d60df6013582ad804d60dfe013582b1804d613fe01358029804d60102013580dd804d61612013584fc804d60996013581e4804d6026a013782e9804de091e013780c6804de132a0137850e804de018e013782a8828b2026b06fd009ac100c026b0453009ac04cc026b04c9009ac188c026b04d3009ac1c24026b093f009ac2214026b06e7009ac1b84026b075f009ac1b3c026b0701009ac0b34026b06fb009ac156c026b05b1009ac16bc026b0135009bc2284026f048f009bc035c026f0995009bc2874026f00c7009bc1544145901358201804d60b82013582de804d60b76013582d8804d60b5e0135802a804d612e601358139804d6063601358115804d612c2013584be804d607f201358134804d6132a0135820080aba026704c90099c0f1c0267000d0099c123c026705d3002a4043e0c46010f82da8043e0642010f8195817f2009307010024c1bf4009304090024c0ec4119d0001837d800060ab60001820180006001600018010800060dfe000182b18000607ae000181f780006104600018380800060dfa000182e0800060b76000180008012608a60049823b80126099e004982a180126059a00498037801260092010f80a88043e126a010f80298043e02fa010f80de8043e03c2010f80938043e1462010f85418043e11e2010f81e88043e07ea010f80b28043e0b0e010f83d08043e10de010f826b8043e04f2010f81ff8043e0566010f815d8043e09aa010f8087804ce054201338090804ce0c0605ce8087c1704021f05bd0087c0abc021f096d0087c174c021f03af0087c123c021f018902684012603e600498010801260eba0049836f801260dca004983118012609a60049838480126127e004980058012608a6004982678012600de0049837e801260e0200498166801260a860049837d801260ab600498201801260dfe004982b18012607ae004981f7801261046004980248043e0c12010f83028043e00ea010f84378043e0b4e010f80ac8043e07aa010f84fb8043e00a6010f80de8043e11e207a08024c07cc009300210024c1d74009306df0024c1b940093051d0024c188c009304d30024c1c240093093f0024c002c009304530024c133c0093006f0024c1bf4009307010024c0b34009305430024c1bec0093055b0024c100c009303d70024c0fbc009306ff0024c1704009305bb0024c2684009300490087c17fc021f06010087c180c021f01b30087c00dc021f0a610087c20c4021f01bb0087c07bc021f05a30087c2654021f04d50087c1784021f05cf0087c0a7c021f05d30087c123c021f01890087c1344021f01090087c1014021f02bb0087c0e84021f086f0087c135c021f03f50087c03bc0c85010982f08042613ca010981d78099200eb05f1003ac17dc00eb072903914012613420049839e801260be60728801cc188c007304d3001cc1c240073093f001cc2214007306e7001cc1b840073075f001cc1b3c007306c7001cc1b04007306bd001cc10ec00730b09001cc27e4007304cb001cc0f240073027d001cc1eec094500018005800060e020001837f80006005a0001800082a82005b006d0016c01d408b5) (ReplayFast.packedGroup 4 0x26b0001009ac1bec026b055b009ac100c026b000b009ac0084026b06ff009ac158c026b03d7009ac0fbc026b0701009ac1bf4026b05c1009ac16fc026b05af009ac114c026b0477009ac150c026b02cd009ac04d4026f013700aac0c8402ab032b00aac043c02ab0a8900aac18bc02ab005f00aac18d402ab04d500aac168c02ab015500afc123c02bf015f00b2c059402cf05c300b3c0a7c02cf02c300b3c18dc02cf03a500b3c0f6c02cf027300b3c135c02cf042100b3c024402cf000700b3c06ec13fd016583118059609a60165838480596127e01658442805960dce01658370805960ebe01658367805960df6016582ad80596104601658380805960dfe016582e0805960b76016582e780596056a016582ee805960946016582a3805960f4e0165852280596143a01658048805960802016581278059609ae01658268805960772096c80afc123c02bf06fd00afc1c0402bf02cd00afc114c02bf082300afc1bec02bf05c100afc16ec02bf05b100afc16bc02bf03c700afc256402bf027300afc18dc02bf03d100afc0a7c02bf0a4f00afc173c02bf07a500afc177402bf054702514055603e6015582d1805560c5e015583118055609a60155838480556127e01558377805560eba0155836f805560dca015582a1805560df6015582ad805560dfe015582b1805560e020155837e805560b82015582dd805560ba6015582e7805560bba015582518055602aa))
def a16 : List (Nat × Nat) := [(0,0xe203801b20a304001e403c01d), (22,0x1c00a304c010404201d), (28,0x4701fa0c0051810007802000e8068028006), (36,0x7101fe0fd070836814607c), (58,0x702357835c0b4054), (99,0xe2046410007902c0124052008), (132,0xfd07d03e01e80f107003701800bb), (135,0xe106d03641920a3), (153,0x7c03201800b70518100032009), (154,0xe2036414608003c810003c01d), (160,0x7c03841b40d905f02dc1520a3050027c12c091)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c1009ac16fc026b02c3009ac235c026b0abf009ac2354026b029f009ac174c026b09e3009ac127c026b000d009ac2a74026b00ff009ac03e4026b00a3009ac02dc026b04c7009ac08e4085d00a181318017a000b040b0002c1c04000b06fd0002c114c000b044b0002c0884000b02150002c0824000b02cd0002c116c000b04630002c1194000b08cf0002c098c00bd0001837d800060ab60001820180006001600018010800060dfe000182b18000607de00018380800060dfa000180d5800060c460001830f800060c3a000182df800060b7a000182dd8000600020005809a8001601c200058002802860ba600a180aa8028608be00a1839980286089600a1836080286059a00a18363802860d9e00a1836b802860dbe00a18372802860fe600a180a2802860e1600a180b280286108a00a1858180286082a00a181f18028612c600a184b080286045200a180b38028612be00a180f680286158200a1822880286014201698227805a60bba01698558805a612a20169822b805a607f6016981b5805a60dee016982d1805a602c6081280b2c002c02cb01ab00b2c0fbc02cb015500b2c1ccc02cb06c100b2c1b1c02cb06cf00b2c1b5c02cb06df00b2c1b9402cb07f300b2c051402cb062300b2c117c02cb070900b2c10c402cb06fd00b2c174c02cb06fb00b2c156c02cb040300b2c1bfc02cb056300b2c0f7402cb05bd00b2c16ec02cb010700b2c072c02cb016500b4c01c402d3041500b4c059c02d309c300b4c015402d3096300b4c2ad402d303f900b4c043c02d3036900b4c0f8c02d3044f00b4c287402d3099500b4c0fc402d3071500b4c154402d305a500b4c169c02d301b300b4c06c402d3091703da4059e0dfa016782e98059e07ee0167837d8059e0ab6016782018059e07de016783808059e0c3e0167830e8059e0b7a016782dd8059e0452016781158059e12c2016781fc8059e12be0167850e8059e132a016782d18059e035e016782318059e08ca016781e08233202cb01cb00b2c03fc02cb062300b2c002c02cb045f00b2c06ac02cb073300b2c1b0402cb06c700b2c1b3c02cb06d700b2c1b7c02cb06e500b2c1fcc02cb014500b2c1c2c02cb070900b2c24fc02cb06ef00b2c1bf402cb05d300b2c1bec02cb055b00b2c100c02cb03ef00b2c1c0402cb061f00b2c187402cb05bd00b2c16ec02cb05b100b2c16bc02cb016500b3c015402cf097300b3c08ac02cf096100b3c0fe402cf095f00b3c287402cf099500b3c154c02cf05a300b3c169c02cf01af00b3c118c02cf016700b4c119402d303c104674059603d2016580e58059602020165837e805960e0201658166805960df6016582ad8059608060165837f805960ac6016581eb8059607de016584118059606420165819580596021e016581318059600be0165837b8059610ba016583a080596100e016580b0823ba02ab06fd00aac174c02ab06fb00aac156c02ab040300aac1c0402ab06ff00aac16f402ab05bb00aac01b402ab0aa100aac03fc02ab07cd00aac2a7402ab03f900aac0f1c13850005809a8001600020005837d800160ab600058201800160016000581f7800160e020005837f800160dfa000580d5800160d760005831180016000a01558225805560eae015582418055608e2015582a18055600da0155809b805560d8e01558384805561542015582d1805560b4e0155836780556127e0155807f805560f9a0155836b805560dde015584358055602d20155836f80556064201558195805560e8206e48002c1bec000b055b0002c002c000b00210002c0fbc000b000500aac113402ab016500aac02e402ab015500b5c072c02d70401052240016000a016b837e805ae0e02016b8166805ae0df6016b82ad805ae0806016b8005805ae07de016b837f805ae0c3e016b82e0805ae0b7a016b82a1805ae00da016b809b805ae1542016b82ce805ae0b46016b82d3805ae01fe016b83e6805ae164a016b80b3805ae07a2016b8087805ae055e016b80b4805ae022a016b802481272000b06fb0002c156c000b04030002c002c000b06ff0002c158c000b03ef0002c1c04000b06fd0002c188c000b05b50002c16cc000b05b10002c16bc000b05c70002c0a84000b01550002c154c000b059d0002c168c000b05a70002c1c24000b093f0002c2214000b06e70002c1b84000b06d90002c1b44000b01650002c01b4000b0aa10002c0404000b00ff0002c1f34000b0b250002c2a74000b05410002c00d4000b01670002c043c000b01690002c1244000b07710002c1274000b01870002c001402d706c100b5c126402d706bd00b5c2afc02d7071b00b5c2cac0925016980c6805a6031201698271805a611b604dc80b3c1bf402cf070100b3c0b3402cf06fb00b3c0fc402cf026300b3c017c0209016582d1805960b3a0165837e805960e0201658166805960df6016582ad8059600160165801080596035601658311805960e660165823180596089a01658360805960d8e01658367805960dae0165836f805960dca016583f980596028a01658385805960172016580e58059602be016581318017a02bf046300afc0fbc02bf06fb00afc043c02bf004900afc115402bf06f900afc063402bf01af04ca402e60dfa00b98380802e6059a00b9837d802e60dfe00b98070802e6108a00b98581802e6082a00b9805c8057e0146015f822e8057e1582045080aac1bf402ab070100aac0b3402ab06fb00aac1bfc02ab00e100aac156c02ab000b00aac008402ab03ef00aac04dc02ab044d00aac055402bf01cb00afc211402bf0b0300afc105402bf00b900afc028c02bf045d00afc2b0408a10155837e805560e0201558166805560df6015582ad8055607de0155850e805560122015580c6805560312015582328055608aa0155822e8055606a6015581dc80556021e015581d2825b2026f06fb009bc156c026f0403009bc1bfc026f0563009bc208c026f0701009bc1bf4026f0543009bc01b4026f0aa1009bc03fc026f01cb009bc23c40f45) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2b300b2c0aec02cb08cb00b2c25b402cb060100b2c180c02cb02a102e7404d603ca0135837e804d60e0201358166804d600da013582a1804d600160135837f804d60ac6013581f7804d60c460135830f804d60b82013582de804d6014201358087804d600920135808a804d609ca01358288804d60df201358285804d60e16013580a2804d60fe601358372804d60dbe0135836b804d60d9e0135809a8059607aa0165815d805961586016582778059616120165802980596164a0165854e8059607a20165800680596055e016582e981dba026b0701009ac1bf4026b02cd009ac0284026b010f009ac1394026b05e1009ac01b4026b06fb009ac1bfc026b00e1009ac0084026b0563009ac0fbc026b) (ReplayFast.packedGroup 2 0x2d305c100b4c16ec02d3060100b4c180c0b9d016781a98059e0dfa016783808059e059a0167837d8059e0b66016782d88059e12da016784b78059e054e016781ba8059e06e6016784f18059e0c6e016781398277a02cb070100b2c1bfc02cb06fd00b2c1bec02cb05c100b2c16ec02cb))))
def a17 : List (Nat × Nat) := [(0,0x7101b20a304001e403c01d), (2,0xe2030014609804081e403c018), (80,0x1fa0db05f02ec14609f), (92,0x7102800c0051827c13008002080e0052018), (154,0x3880fd07c03841b20a304f81f80f807002080e003a019), (155,0xe202000f207402c010403a019), (170,0x3880a9051826010007902c010403a019), (175,0x76b0e205e01c20da06c828c13008003e01e4052018), (178,0x7102000ff07083781b40d905f028c13607e), (179,0x1c408003fc1f40f1070828c13e09a), (180,0xd906a82f01700a3)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x101009ac03fc026b0935009ac2c94026b086b009ac0f44026b0743009ac23a4026b0605009ac0564026b086f009ac0f5413ed001d837e800760016001d8380800760bc2001d8090800760272001d81eb800760282001d800e804d6000201358242804d6014201358230804d60b5e013582d9804d60b6201358010804d60c7e01358036804d60dfe0135837d804d6026a017180b8805de0bfe017780b4805de13ca0177814f805de0576086e80b8c1c0402e306ff00b8c268402e3060900b8c21bc02e302bb00b8c279402e309eb00b8c0c041325014182e0805060b76014182d7805060bae014183128050602d2014185448173a02730701009cc178402730001009cc002c027303d7009cc1bf4027306fb009cc1704027305bb009cc16bc027302cd009cc0a7402730485009cc05a402730625009cc2a240b9d01358000804d60e020135837f804d60dfa01358302804d6026a01398166804e6059e0139815c804e6090a013984c4804e60c1a0670809ac085c026b0605009ac1c04026b05e1009ac002c026b0021009ac0f5c026b03ef009ac1bfc026b06fd009ac1bec026b0623009ac16d4026b05b3009ac16c4026b05af009ac0054026b0135009cc0aec027303a3009cc2624027305fd009cc2154027303eb009cc05a402730241009cc0f940273029f009cc175c02730969009cc18fc0273050d009cc1184027304ff009cc1c3402730515009cc0f6c02730543009cc1c2c0273026d009cc2a8402730145009cc0404027300ff009cc24d40273086b0474404d60c0a01358380804d60bc201358090804d60042013581eb804d60dfa01358311804d60b82013582df804d60b7a013582da804d60b6601358161804d6152201358131804d604d6013582fe804d6055e013582ff804d60c02013582eb80992002b05e1000ac188c002b05c1000ac16fc002b05b5000ac16cc002b03a1000ac0b0c002b0a91000ac19bc002b05ff000ac1804150d00018005800060e020001837e800060c46000182da800060806000180008005608160015800a804d6026a01398110804e6042a01398104804e608fe01398280804e60a0601398166804e60bc2013981d0804e602420139800e804e612da013984f2804e60bfe066e809ac0054026b0001009ac102c026b0403009ac002c026b0021009ac1c04026b06fd009ac188c026b05b5009ac11dc026b04cf009ac0b34026b0207009ac084c026b04d7009ac1354026b03a1009ac1784026b0121009ac0074026b096d009ac2794026b05ff0337404860016012181eb804860dfa0121837d804860542001780b480482002b0021000ac002c002b0001000ac0014002b040b000ac100c002b0701000ac1bf4002b05b1000ac04d4002b0477000ac0b34002b0015000bc1354002f0b15000bc07f4002f0211000bc0d4c002f04d1000bc059c002f026300b2400560dfa0015838080056059a001582a18005608160015837d800560ab6001582018005600420015837f800560ac6001581f78005610460015830f800560c3a001582e0800560b7e00158203800560bc20015805080056021e001580248005609920015809980056022a0015826b8005601de0015810280056035e00158268800560e9a0015835c800560282001581618005611ae0015855f8005609960015846a800560b8a0015814f800560ba6001584f180056091e001584ad800560796001580c6800560ef200158358800560d5a00158353800560f36001583c5800560d3e0015800b800560c6e001581ed8005604e6001584ff8005608420015801f80056002a0139809c82862002f03cb000bc16bc002f05b1000bc002c002f0701000bc1bf4002f02cd000bc0284002f010f000bc2284002f0021000bc123c002f0abf000bc132c002f0407000bc0124002f0543000bc0f5c002f05bb000bc16cc002f0359000bc0d6c002f035d000bc0d44002f089b000bc128c002f094f000bc151c002f001700b8c05f402e3068f00b8c1dfc02e3023900b8c1d4c02e3042100b8c01ac0ed50141837e80506004201418201805060e02014181668050601420141808780506026601418203805060df6014182ad805060dfe014182b18050607de014181ea80506057601418561805060996014180b88050607b601418035805060842014180a0805de06b201778317805de0c0209e480a0c1bf40283070100a0c0b3402830ac100a0c0c7c0283061f00a0c100c0283040700a0c02840283004900a0c04540283002100a0c043c028304c900a0c1bec0283055b00a0c0f5c0283062300a0c1874028305c100a0c16f4028305b500a0c05dc028300a500a0c19cc0283060900a0c0abc0283096b00a0c050402ff0a9300bfc0f2c02ff048f00bfc256c02ff036b00bfc063402ff04a300bec123c02fb06ff00bec1bec02fb04d700bec03bc02fb062100bec187c02fb04b700bec273c02fb097700bec0f8c106d01778311805de0b6a01778189805de13b601778339805de0476017783048299a02e3054300b8c27fc02e300530584404d607ee01358010804d6001601358000804d6000a01358205804d60df6013582ad804d6080601358380804d60dfa013581ee804d60b82013582df804d6042a0135810f804d6041201358036804d6026a01718219805c6090601718243805c6090201718244805c60bc201718167805c6074201718024805c6119a01718161805c615860171830a805c60c2201718178805c608f6017184b7805c61286017181ba805c606d6017181bf805c608ea01718446811ca026b040b009ac0084026b0701009ac1bf4026b05b1009ac0b34026b013500b8c142402e30b1500b8c0d4c02e3016700b8c098c02c9016781a98059e0dfa016783808059e059a016780058059e07ae0167837f8059e0df6016782d98059e0b62016780b3805c6056a017180b5805c605420171814f805c612e2017184f1805c60c6e017181ba805c606e6017181398277a02d705c100b5c16ec02d705af00b5c05a402d70a8900b5c18d40b9d) (ReplayFast.packedGroup 3 0x1358087804d6009201358387804d6022a0135809a805de01fe01778424805de01f201778283805de02e20177824d805de0ba6017780b4805de055e01778304817f202e300a300b8c02dc02e304c300b8c2b04085501358230804d60b82013582de804d6164a0135854e804d607a201358006804d6055e013582e98126a003b0223000ec085c003b0623000ec0004003b06fd000ec0f5c003b000b000ec1c04003b05e1000ec0504003b050d000ec1c34003b070b000ec0514003b0139000ec1214003b00a1000ec1184003b0543000ec16bc003b05b3000ec16c4003b0021000ec18fc003b006d000ec157c003b06ff000ec158c003b03ef000ec1bec003b04ff000ec0074026b040b009ac2a84026b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d82b18007607ae001d81f7800760e02001d837e800760df6001d8311800760c3e001d82e0800760b7a001d82da800760b66001d82d8800760b5e001d8203800760bc2001d809c800760282001d831f800760a1a001d8230800760e1a001d82428007601c2001d82af8007600da001d8385800760142001d80a2800760fe6001d837280076003a) (ReplayFast.packedGroup 0 0x7603f6001d8000800760016001d8010800760dfe))))
def a18 : List (Nat × Nat) := [(0,0x3880d905181e403c01d), (10,0x10007f83f41be0d905f02ec14609c), (11,0x7b83801b20bc05c028c138098), (14,0x3880fd06c828c03c01d), (144,0x7101ee0e006c82f014601d), (160,0x7e83e41b20bc05b828c138098), (179,0xe204001fe0fc07c03c41c20d9051827c13401d), (181,0x7e03e01b20bc05c028c138098), (184,0xf807882f814609f03c0104062029), (190,0xe204001fc0f1074034019c0c005702a014606802000e005a00e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b83998012e0d82004b83638012e0d9e004b836b8012e0dbe004b83728012e0fe6004b83118012e08be004b83848012e127e004b80a28012e0e16004b80b38012e10b6004b828e8012e0dfa004b83808012e0896004b81668012e03ea004b80c08012e0df6004b80708012e0bae004b81f78012e0096009781968025e02d2009780b28025e0e8a0097815a8025e0bba009780ae8025e007a0097849c8025e089e009784d78025e07ea009782328025e0326009785568025e071a009784b68025e06f2045c8025c188c0097000b0025c011c0097045f0025c1c240097093f0025c06ac009707330025c1b04009706c70025c1b3c009706d70025c1b7c009706e50025c0404009701e90025c1bfc009705630025c0f5c009700010025c1fcc009701450025c1c2c009701670025c216c009700750025c1bbc009706fd0025c1c040097044b0025c0b34009701f50025c04340097010b0025c1bec009705550025c0384009708230025c18840097061f0025c1874009705bd0025c1d04009701350025c041c009705530025c28f400970a3f0025c05740097004b004bc116c012f066b004bc234c012f0599004bc1be4012f0713004bc06d4012f0879004bc1cb4012f00cf004bc240c012f072b004bc025c02ef03fd00bbc2acc02ef019500bbc114402ef045d00bbc2454089d010783808041e0016010780238041e0896010782da8041e0c46010782fe8041e04c6010782d78041e07ae010785448041e0002010780d58041e0e66010783608041e0d8e010783678041e0dae0107836f8041e0dca010783f98041e08be010783848041e127e010780a28041e0e16010780b38041e0dfa010781668041e03d2010780c08041e020e01778080805de0df60177837f805de01c2017782b1805de0b82017782df805de02ee017f80bf8061e11a6018783378061e074a018783a28061e1356018781618061e12da018780ae8061e06f2018782ee8061e14be018784d78061e0e2a018782278061e03520187847e827da02ff070100bfc002c02ff004700bfc112c02ff026300bfc000402ff01ab00bfc1ccc02ff06c100bfc1b1c02ff06cf00bfc1b5c02ff06df00bfc1b9402ff07f300bfc188c02ff045f00bfc1c2402ff093f00bfc051402ff070b00bfc059c02ff088500bfc1bf402ff02cd00bfc07d402ff01e900bfc040402ff06fb00bfc1bfc02ff00e100bfc175c02ff001d00bfc187c02ff05c100bfc16fc02ff05bb00bfc16c402ff06f900bfc06d402ff093900bfc2b4c02ff090300bfc1a1402ff045b00bfc0fd402ff03fd00bfc1cec02ff033700bfc19e402ff017f00c3c173c030f02c300c3c0ffc030f061700c3c24ac030f030900c3c0c3c08ad017f837f805fe0ac6017f81eb805fe0e02017f815a805fe0bba017f8564805fe089e017f84598115a02ef062300bbc002c02ef045f00bbc06ac02ef073300bbc1b0402ef06c700bbc1b3c02ef06d700bbc1b7c02ef06e500bbc1fcc02ef014500bbc1c2c02ef070900bbc24fc02ef088500bbc07d402ef010100bbc1bf402ef05d700bbc1bfc02ef056300bbc0f5c02ef070100bbc1bec02ef05c100bbc16ec02ef040100bbc0e4c02ef038d00bbc173c02ef06f900bbc0ad402ef05dd00bbc1a1402ef093900bbc113c02ef073b00bbc116c02ef08b300bbc2b2408ad0135837e804d60bae0135837f804d60df6013582e0804d60b7a013581e8804d60192013582c2804d6055e01358569804d6071a04648023c07a4008f00ff0023c0404008f06fb0023c1554008f06ff0023c0384008f00010023c0074008f000b0023c0fbc008f07010023c188c008f05430023c2c94008f0a9d0023c2b5c008f086b0023c1504008f03d10023c00d4008f0047009ac1b94026b051d009ac1fcc026b0145009ac04d402ef00db00bbc04e402ef070900bbc1c2c02ef093f00bbc1bbc02ef016500bbc059c02ef0b1900bbc01d40e81016783808059e0dfa0167810d8059e0406016783a28059e11a606f880b2c17c402cb05f300b2c1ca40e790139828e804e60ade013982c7804e6024a01398377804e600ea013983a0804e60e7a013982f981ca2026b07f3009ac1bfc026b0101009ac150c026b0ad7009ac0434026b0563009ac0f74026b0b0f009ac038c026b09f7009ac148c026b015d009ac0484026b066b009ac14dc026b07b3009ac163c026b04fd009ac0494026b032d009ac0c8c026b06ef03a040486028a01218380804860dfe0121837e804860c46012182d08048603a601218384804860e160121849f804860df20121846981d12008f01e50023c07ec008f03c70023c150c008f06fd0023c0004008f05d70023c1bfc008f05630023c1c04008f01ab0023c1aec008f05c10023c16f4008f05bb0023c16d4008f05b30023c16c4008f05af0023c1b7c008f06d70023c1b3c008f06c70023c1b04008f07570023c1af4008f02cd0023c0abc008f03970023c270c008f076f0023c0034008f00030023c1c3c008f071b0023c0cdc008f00470090c296c02430121009ac038c026b015d009ac1774026b027d025440006042e0001800e80006000201358005804d600420135837f804d60ac6013581f7804d60df601358311804d60b6a013582d9804d60b62013582d7804d60c7e01358221804d60a1a01358230804d60e1a01358289804d60abe01358036804d60a8601358385804d6028a013583f9804d60dca0135836f804d60dae01358367804d60d8e01358360804d60d7a0135809a804e602020139807f804e615ae01398592804e6153a01398435804e611d20139801a804e6161e013980b0804e6008e013984fa804e60a46071a809ac1bf4026b0701009ac0004026b0485009ac0b34026b000b009ac1184026b05af009ac16cc026b05b1009ac0084026b063f009ac01b4026b055f009ac1bec026b06ff009ac0384026b001d009ac144c026b0563009ac03dc026b0849009ac102c026b0b15009ac086c026b0203009ac141c026b04ff009ac059c026b0353009ac098c02c9) (ReplayFast.packedGroup 4 0x5b10001c16bc0007003d0001c118c000706f70001c121c000704450001c143c000705430001c2c9400070a9d0001c1c2c000702cd0001c21ac000703d10001c00d4000703c70001c0514000702af0001c147c000707f30001c181c000703970001c1b940007073d0001c270c000706df0001c1274000706d70001c0034000700030023c1b3c008f070f0023c1b1c008f03370023c0cc4008f06c10023c1404008f07210023c1af4008f01590023c296c0e35003d80f4800f60002003d800e800f60016003d8380800f60dfa003d80d5800f60c46003d8023800f608be003d8399800f60896003d8384800f60d82003d8166800f6127e003d8363800f60d9e003d836b800f60dbe003d8372800f60fe6003d80a2800f60e16003d80b3800f6007a004b858c8012a007b000b001ec06ac007b0733001ec1b04007b06c7001ec1b3c007b06d7001ec1b7c007b06e5001ec1fcc007b0623001ec117c007b0709001ec24fc007b0145001ec1c2c007b0167001ec07a4007b0181001ec0404007b06fd001ec175c007b06ff001ec158c007b03ef001ec1c04007b05c1001ec16ec007b0405001ec036c007b01d3001ec0484007b0465001ec0574007b003d004bc0e34012f09f7004bc0fd4012f09ab004bc154c012f03cf004bc25b4012f0379004bc204c012f039b004bc1c54012f05cf004bc064c012f05dd02274012e0202004b80f48012e0dfe004b82b18012e07ae004b80008012e0016004b80d58012e008e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5550001c1bf4000700010001c175c0007001d0001c002c000706ff0001c158c000703ef0001c1c04000706230001c1704000705bd0001c16ec000705b50001c16cc0007) (ReplayFast.packedGroup 0 0x1c07ec000702170001c03fc000701010001c1bec0007))))
def a19 : List (Nat × Nat) := [(0,0x3880f806c828c03c01d), (1,0xe205041b20a3020808003c01d), (144,0x37687101f20d905181f40f6060), (156,0x6af05181cc0b4056), (178,0x70236183540b4056), (179,0xed670237687101f20d905182040fa041)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6fb001ac03bc006b0623001ac134c006b0709001ac24fc006b0885001ac1b9c006b06e1001ac1d7c006b06ef001ac1d74006b06df001ac1b94006b0823001ac0584006b0163001ac1d04006b04cb001ac06d4006b036d001ac0c64006b00cf001ac1994006b007703ba4001e0042000780018001e091e000780388001e006a0007804f8001e0016000782298001e0a860007837d8001e0ab20007800e8001e09aa0007837f8001e0ac6000781f78001e1046000782a38001e012e000782108001e000e00a380098028e13fe00a380298028e011e00a383d28028e13ea00a380ee82882013f06fd004fc1c04013f0021004fc000c013f0477004fc0b34013f0001004fc175c013f000b004fc0f5c013f06ff004fc188c013f05c1004fc16f4013f05b5004fc0acc013f0263004fc05a4013f0675004fc17f4013f0017004fc1824055d009780f38025e0042009780018025e091e009782a38025e0df6009783118025e09a6009783848025e127e009784428025e0dce009783708025e0ebe0097823b8025e0dfa009783808025e059a009785608025e0eea0097803b8025e00e20097801a8025e0016009782298025e0a86009782ac8025e003a0097826a8025e0002009781f78025e013e009781968025a013f01f3004fc1bfc013f0083004fc1bec013f00eb004fc123c013f0623004fc134c013f0709004fc24fc013f0885004fc1b9c013f06e1004fc1d7c013f06cf004fc1b1c013f06c1004fc1af4013f075d004fc1b7c013f06e5004fc1fcc013f0145004fc1c2c013f06fd004fc1c04013f02cd004fc114c013f0543004fc10ec013f05d7004fc158c013f03d7004fc1704013f05bd004fc133c013f015d004fc027c014703d10051c0324014702af0051c21bc0147038d0051c0fd4014706f90051c0804105d009f803b8027e0a86009f82ac8027e0b6a009f82d98027e0b62009f82d78027e024e009f84088027e00a6009f80408027e0136009f84fb8027e15fe009f80728224a012f048f004bc114c012f0337004bc18bc012f0273004bc1324012f0637004bc0f4410e5007180f3801c6006a00718001801c6004200718311801c609a600718384801c6127e00718442801c60dce00718370801c60ebe0071837e801c60e020071823b801c6059a00718005801c608a6007182a1801c60df6007182ac801c60002007181f7801c60b82007182df801c60b6a007181ed801c600d600718037801c6084200718267801c615820071819b801c60cea00718196801c60c5e00718420801c60eea00718264801c604c60071831b801c60c1e0071803b801c6001a007181e8801c6058600718527801c60bba00718040801c615fe04a2801ac079c006b0003001ac0084006b0623001ac134c006b0709001ac24fc006b0885001ac1b9c006b06e1001ac1d7c006b06fd001ac1c04006b0477001ac0b34006b000b001ac114c006b0001001ac0f5c006b05c1001ac16fc006b05b5001ac01b4006b0ac1001ac00d400e307750038c0f6c00e3006f0038c027c00e304cf0038c128c00e306750038c0cb400e3062f0038c210400e305dd0038c098c00e3060f0161401b607c6006d82df801b60b76006d82d9801b60b5e006d8210801b6015a006d8251801b60bba006d84a8801b61072006d81b6821d2006b01e7001ac0f8c006b0003001ac0084006b0623001ac134c006b0709001ac24fc006b0885001ac1b9c006b06e1001ac1d7c006b06fd001ac1c04006b0477001ac0b34006b000b001ac114c006b0543001ac1bec006b0559001ac0074006b04d5001ac0004006b05d7001ac1bfc006b0563001ac0f5c006b03ef001ac208c006b05c1001ac16fc006b05bb001ac16bc006b0ac1001ac1dd4006b009f001ac128c006b05dd001ac2aa4006b0169001ac20e4006b04cb001ac2a24006b03c9001ac058c006b05cf001ac27d4006b03ff001ac014c006b092503d04000e0dfa000380008000e0bae0003800e8000e0016000380108000e0dfe000382b18000e0e020003837d8000e01c2000382aa8000e00060035801a801b608c6006d8243801b600da00718166801c610920071807c801c60a12007181f1801c600960071824e801c6016e00718051801c6085a0071856081312006b0003001ac1bec006b0555001ac1bfc006b00e1001ac1bf4006b0001001ac175c006b000b001ac0084006b0563001ac1c04006b00350038c03dc00e308490038c03e400e3040b0038c086c00e302030038c0f8c00e300470038c09fc00e3047f0038c13ec00e302cf0038c012c00e304970038c02dc00e300a30038c109c00e30ac1025e4012e0b7a004b82dd8012e06ce09608023c0f8c008f06fd0023c175c008f07010023c16f4008f05bb0023c16c4008f05af0023c0cdc008f08d30023c1224008f00470025c25cc0097042f0025c258c009700b7024f4011e0dfa004783808011e059a004782858011e0c46004782dd8011e1582004784478011e098e004780518127a007b0701001ec1bf4007b045b001ec234c08c900358001800d60df6003582aa800d6000200358005800d6004200358380800d60dfe0035837e800d60c46003582dd800d60b6a003581ed800d600da00358038800d6005a00358225800d6082a0035833a800d6065a0035819f800d611a600358317800d6059a00358131800d608ca003584b3800d604060035811c800d616060035805c800d608a200358054800d6089a0035844781172000706fb0001c1bfc000700e10001c00040007001d0001c002c000707010001c1bf4000701ab0001c188c000705b50001c07a4000701f50001c000c006b03db001ac01b4006b0071001ac00b4006b045f001ac1ccc006b044b001ac118c006b0415001ac19d4006b032d001ac234c006b0323001ac18bc006b0709001ac1b04006b02cd001ac098c006b0465001ac24fc006b06c7001ac259c006b0203001ac074c006b06ef001ac1b3c006b023b001ac2c64006b06d7001ac1164006b06df001ac1a14006b06e5001ac06d40e81) (ReplayFast.packedGroup 4 0x358166800d60e120035800e800d609aa00358005800d608a600358000800d60bae0035837f800d60ac6003581eb800d60df600358310800d60c3e0035830e800d60b82003582df800d60b7a003582dd800d60b6a003582d7800d602d200358161800d6151200358202800d60b9e003581ff800d6072600358157800d607a200358304800d60bfa003581d2800d60df200358077800d603fe00358006800d603be003580f7800d6100a0035857e800d6101e00358395800d60e26072c8006c150c001b05590006c0fbc001b01270006c293c001b006f0006c0034006b04cf001ac0cdc0991000780f98001e0042000780018001e091e0007804f8001e0c46000782698001e0eba0007836f8001e0dca000783f98001e028a000783858001e0e120007849f8001e0dde0007837e8001e0e020007823b8001e059a000780058001e08a6000782a18001e0df6000782ac8001e003a0007826a8001e0002000782eb8001e0dfe000782b18001e07ae000781f78001e0b82000782df8001e0b7a000782dd8001e0b6a000782d78001e00e200078003800d60946003582ee800d602d200358161800d6151200358202800d60b9e003581ff800d6073a003581c9800d6073600358157800d607a200358304800d6024e003582fe800d600a600358068800d603be003581d2800d60df200358077800d601f600358267800d6006a007784fa801de1476007781e4801de07f60952801ac07cc006b01e7001ac1bfc006b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x358001800d6000e00358268800d6091e0035804f800d60c4600358269800d60eba0035836f800d60dca003583f9800d6028a00358385800d60dfa00358380800d608ee) (ReplayFast.packedGroup 0 0x3580f9800d60042))))
def a20 : List (Nat × Nat) := [(1,0x3880d9051810403c01d), (3,0x7101e20d9054028c03c01d), (6,0x4601f20d9060028c0800370148074032016), (26,0x7101b20bc054028c03c01d), (30,0xe203e41b20a304c01f80c0018), (35,0xe204001f20e106c828c13007e038010406201e), (37,0x1f20f105c02c01520a3), (54,0xf106002ec14609c0480100062029), (79,0x3880d9051826c03c01d)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x382298000e0e12000382ac8000e0a860003858b8000e00660003802e8000e127e000380298000e00b2000380688000e140e0003832f8000e13f2000384428000e099a0003829a8000e0dce000383708000e0ebe000383678000e0d8e000383608000e0d7a000380018001e0c7e000780038002600720009838d8002609aa00098292800260b4607a48003c0f2c000f06ff0003c1bec000f00ed0003c208c000f07010003c1bf4000f05bf0003c16f4000f00250003c14bc000f04b70003c033c000f02cb0003c21dc000f01af0003c0ddc09ad000380058000e0042000381eb8000e0e020003837e8000e00060007826a8001e0bc201408001c07cc000706230001c0084000704d30001c1d74000706df0001c1b94000707f30001c05140007070b0001c1bfc000700010001c010c000706fb0001c03b40007000b0001c114c0007005d0001c0fbc00070b170001c0164000700330001c1944000700530001c1c240007093f0001c0f5c000707010001c1bf40007092f0001c2c4c000704cf0001c0cb4000708d30001c02d40df100018005800060042000181f7800060e020001837e800060b82000182de80006003a000180008000e0bae000380018001e08a60007823b8001e09aa000781668001e000e0009801a80026007e00098047800260136000980918002600d6000980048003e00ee000f83038003e0c1202ae8004c07cc001301e70004c0f7c001306230004c134c001307090004c24fc001308850004c1b9c001306e10004c1d7c001306cf0004c1b1c001306c10004c1af40013075d0004c1b7c001306e50004c1fcc0013043b0004c1bf4001305d70004c1bfc001305630004c1bec001306210004c187c0013061d0004c16f4001305bb0004c16d4001305b30004c16c4001305af0004c258c00130b070004c270c001303e30004c1324001303f90004c0d9c001304d10004c0024001f04210007c0a54001f09f10007c128c001f07750007c064c001f00830007c1fec001f00eb0007c261c001f0af70007c1cac001f00110007c1c6c001f07fd0007c01f40c95000982da800260b66000982d8800260b5e000980048003e0286000f85238003e149a000f85028003e13e6000f82938003e0a62000f800781c6a00ef006b003bc00d400ef017b003bc014c00ef0007003bc027c00ef06fd003bc1c0400ef0021003bc000c00ef0477003bc0b3400ef000b003bc114c00ef0543003bc007400ef04d5003bc000400ef05d7003bc0fbc00ef0623003bc170400ef05bf003bc16d400ef05b1003bc16bc00ef00770040c135c010308d30040c133c01030a550040c0204012f0421004bc25cc012f0013004bc0cc4012f04a3004bc17f4012f05dd004bc0e9405850081826780206045600818114802060096008182648020609a20081809f822b200ef006b003bc00d400ef01df003bc001c00ef06fd003bc1c0400ef0021003bc000c00ef0477003bc0b3400ef001d003bc135400ef0001003bc002c00ef06ff003bc1bec00ef05bf003bc16f400ef05b1003bc16bc00ef00ef003bc074c00ef00770040c25cc0103022b0040c01bc010304b70040c08e4131d007780f9801de0c4600778269801de0e120077849f801de0dde007783ae801de0dbe00778372801de09aa007781f7801de066e00778198801de099e0077806c801de04020077858c81d0200df04d50037c1bf400df05d70037c1c0400df004b0037c134400df01850037c2ae40945006b80f9801ae03ce006b8003801ae013e006b8001801ae0042006b8311801ae09a6006b8384801ae127e006b8442801ae0dce006b8370801ae0ebe006b83ae801ae0dbe006b8372801ae0fe6006b80a2801ae0e16006b837e801ae0e02006b823b801ae059a006b800e801ae09aa006b8005801ae08a6006b8000801ae0bae006b81ed801ae00d6006f8037801de084200778267801de065a00778469801de0c5e0077837c801de12ce0077811c801de0eea0077801b801de045600778025801de09a2007780c2801de157204a2801bc16f4006f05bb001bc258c006f0ab5001bc0a6c006f04a3001bc2ae409a1003580f9800d603ce00358003800d6000600358010800d60c4600358269800d60e120035849f800d6110a00358373800d60dc2003583af800d60eba0035836f800d60dca003583f9800d6028a00358385800d60dfa00358380800d608ee00358166800d6001600358229800d60a860035837d800d60ab20035800e800d609aa00358000800d60bae003581f7800d60b82003582de800d60b7600358006800d6072e00358157800d607a200358093800d6149e00358035800d600de003581e3800d6084200358267800d613e200358469800d60eea0035837c800d606ce00358268800d6156a0035855c8128a001b05430006c16f4001b05bb0006c270c001b09610006c0f1c001b022b0006c27fc001b006b02104001e03e6000783118001e0042000780018001e09a6000783ae8001e0dbe000783728001e0fe6000780a28001e0e160007828e8001e0e120007849f8001e0dde0007837e8001e0e020007823b8001e059a000780058001e08a6000782a18001e0df6000782ac8001e003a0007826a8001e0002000782eb8001e0dfe000782b18001e1046000783108001e0c3a000782e08001e0b7a000782dd8001e091e000780038003609a2000d801a800360b92000d815a800360bba000d83a8800360946000d84a5800360d2e000d80c9800360a8e000d803880036001a003781e8800de006e00778061801de018a00778157801de0f0a00778303801de072a007781c6801de0d3a0077837c801de0f1e007780e9801de03fe007783c9801de0e2e00778496801de0d46007783b0801de0e8200778354801de0d6600778196801de0bfe007780b2801de0f0e007780a88133a00e300af0038c151c00e308230038c1bfc00e306fb0038c188400e3061f0038c187400e300810038c023c00e307a50038c2c7400e308f70038c16a400e307130038c1cb40e55) (ReplayFast.packedGroup 3 0x610003c1bec000f05550003c1bfc000f00ed0003c010c000f03d90003c158c000f03d70003c1c04000f06fd0003c16fc000f05bd0003c16c4000f05430003c2c5c000f00330003c014c000f00ff0003c0164000f00dd0003c281c000f065f0003c2bc4000f09270003c1f04000f00f90003c2124000f03cb0003c102c000f0b150003c0f8c000f002b0003c0b3c000f098f0003c0024000f0007027b40026042a000980ed80026098600098049819aa000f01d50003c1424000f042d0003c029c000f037305554000e0dfe0003837d8000e0002000380768000e0086000380058000e0042000382b18000e07de000384118000e0c46000382da8000e0b66000382d88000e0b5e0003821d8000e09a6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x780218001e0ac6000781eb8001e0e02000780d58001e0c46000780038002608be000983998002608c200098231800260e120009836080026042a0009849f800260d8e000983e080026121e00098377800260d9e00098080800260396000980f4800260dae0009842d8002610ba0009836f800260dca0009828e8002600ea000980b281d02000f) (ReplayFast.packedGroup 0 0x780308001e0df6000782aa8001e0dfe))))
def a21 : List (Nat × Nat) := [(0,0x1c406c828c03c01d), (1,0x1c406c828c08001d), (3,0x3880fc07c030014609802c010403e01d), (6,0x4601d00c005c02a414605802000e003a019), (27,0x7101800b8054828c12208803f81f408002f), (55,0x3880fc07c83001600a905181fc08002f), (56,0x3ab1bb438811905181f40e203c01c00b4052014)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x25837f800960b7a002584c780096003a00258202800960cd60025804980096010e04a0800ec1c04003b05e1000ec1bf4003b05c1000ec16fc003b05bd000ec16cc003b02c3000ec2794003b0a8b000ec171c003b05f7000ec18e4055d001182dd800460e02001182f0800460792001182df8004607c60011841c800460056001180688004610460011837e800460df6001181ee80046059e001181d080046150e001184b68004607fe00118200800460f4a00118067800460a4a00118045800460a5e0011821b81fa2001300010004c000c001300610004c0084001306ff0004c158c001306fb0004c0044001307c10004c04040011001180058004608c2001182188004608be001181f7800460042001180008004600060011800380046080e001180308004607ae00118380800460dfa001181ee8004608160011810f800460442001181048004608ba0011822d8004608ca0011846680046059e001181d080046002a001184b780046009200118178800461586001181ba8004606860011822b8004608a2001184a18004606fe001181b580046111a044e8004c188c0013000b0004c117c001301ab0004c1ccc001306c10004c1b1c001306cf0004c1b5c001306df0004c1b94001307f30004c05140013070b0004c1474001307090004c24fc001304610004c1c04001303ef0004c0084001300010004c000c001300070004c1784001304070004c0184001306fb0004c1554001306ff0004c03b4001300430004c0f64001305630004c0f5c001306fd0004c16cc001307c10004c040c001301cb0004c004400130009000ec17cc003b0169000ec2a2c003b05d3000ec003c003b044d000ec1194003b015f000ec2384003b0091000ec116c003b0165000ec154c12690011837f800460ac600118000800460df6001180018004600c200118010800460f82001180e5800460aaa001180058004607ae001181f7800460e020011837e800460b4e0011842880046148a001180488004608b6001182008004608ca001181d880046059e001181d080046002a096c8004c1bfc001305630004c0004001306fb0004c000c001300610004c0084001307c10004c07d4001301cb0004c040c0013000b0004c06ac001307330004c1b04001306c70004c1b3c001306d70004c1b7c001306e50004c188c0013045f0004c1c240013093f0004c1184001307010004c0fbc001300070004c1784001305550004c03b4001300430004c0f64001303d70004c16cc001300090008c17dc002300750008c2a2c0023000f0008c1194002301af0008c02d4002301d903214003e0e02000f82f08003e0dfa000f82e08003e0b7e000f81678003e074202c28004c06ac001307330004c1b04001306c70004c1b3c001306d70004c1b7c001306e50004c188c0013045f0004c1c240013093f0004c1bbc001304610004c0f64001303ef0004c16d4001309a10004c17f4001307410004c06cc001308e10004c2914001304650004c0ffc1535) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2b82de800ae071a002b84b6800ae055e002b8302818e2004b040b0012c0044004b06fd0012c0024004b05d70012c000c004b00010012c002c004b00210012c0f5c004b03ef0012c1c04004b06230012c1704004b05bd0012c16ec004b05b50012c16bc004b01690012c2a24004b05cf0012c0ffc004b03930012c0094005702cf0015c01cc005702af0015c18240bf900258012800ae08c6002b810181192004b00610012c1bec004b05550012c1bfc004b00ed0012c158c004b08230012c16fc004b05bb0012c150c004b0b170012c014c004b00ff0012c1e94004b09270012c03e4004b008b0012c0f24004b03e30012c20e4004b04af0012c080c096100118004800460016001181eb800460e020011837e800460bc201408004c0004001300030004c0184001306fb0004c1554001306ff0004c03b4001300430004c0f640013000b0004c0084001305630004c0f5c001303ef0004c208c001307010004c187c001305bf0004c16ec001300070004c1784001300090008c150c00230b170008c00cc002300530008c03fc002300590008c0374002306510008c2bc4002309270008c2c24002307c10008c03e400230b290008c0fd4002303f30008c0f24002309070008c102c002303e30008c20e4002300110012c0454004b00250015c0ae4005709e50015c0ffc005707a50015c022c005704ad0015c08240961002582dd800960e02002582f0800960792002582df8009607c60025841c800960796) (ReplayFast.packedGroup 2 0x2700530009c03fc002700590009c0344002700cf0009c249c00270ab70009c03e400270b290009c2bbc0027052f0009c0254002709070009c004c10190035837f800d60df600358076800d607b200358231800d6107e04e28019c18240c71002b82eb800ae0b82))))
def a22 : List (Nat × Nat) := [(4,0x1c407c036414601d), (7,0x1c407f83f414609a), (8,0x1c407e836414601d), (9,0x1c408c830013c07602080f807803b01c00dc06402d011008003e01d00d006402c012), (14,0x7102000fd07d03d81b80be0518278138098), (18,0x3880d905e028c10201d), (21,0x2000ff07d03e41b20be05b828c13c098), (25,0xd90518278130097), (26,0x3880fc064028c13007c02f008003e01d)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1440 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1440 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1440 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 1, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1440 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<193) : outRef i%2≠0 → outRef i/2<1440 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<193 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<193 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<193 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<193 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<193 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<193 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<193 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<193 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<193 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<193 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<193 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<193 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<193 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<193 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<193 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<193 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<193 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<193 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<193 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<193 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<193 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<193 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 32, newAt (1408+i.val)<193 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1440) : newAt i<193 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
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
    · by_cases he17_20 : i<1280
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
      · by_cases he20_21 : i<1344
        · have h := newPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<7263 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<7263 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 64, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<7263 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg3 : ∀ i : Fin 1, outRef (192+i.val)%2=0 → outRef (192+i.val)/2<7263 ∧ wantedMask (192+i.val)=rootMask (outRef (192+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<193) : outRef i%2=0 → outRef i/2<7263 ∧ wantedMask i=rootMask (outRef i/2) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H1_R2_H2_R2_H1_R2.H1 := by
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
