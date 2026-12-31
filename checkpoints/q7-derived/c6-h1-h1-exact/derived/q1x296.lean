import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x30004b1123495512844a01e8048429784a8129c7ad122093924e049c1e65ccb72d1c972109cb372589580ac884408fc84008f483d7254670049866619884b312bc2a106dc3260cec11508a0327044010f08902230a882b80aa42a40a8c0a3085821507601bf027409b02681070414104 else 0x4d8c4d9134d23813584d874bdd277471d1173edcdf7345cba7274aa12ab4ad93e80a6d3a10f9f73e9cd072e484f348484972e063e19f8c1119d4ee133344bc37204c132fc4c539e84c412e8cc212fcdb932e1cf87339c9a3021cf7736dccd72642bc2f2424e3450d107369ccc72d412d) else (if page < 3 then 0x74f9d3474b1d227395cd772fdca33ed8fbb3ed4fbc74f5cff7359ca24ca532a4cb14205118e993a9d41750c8ddd37952ac50114303380ce749194015051d3c738dcd52bb8a802a20a8a2a2ca874d9ca894e3496d25bc96925d096e4d4497325ac97273ac7ee48f87f348ed34e1fd523d else (if page < 4 then 0x57f1831617585957e95f557a95e85bc15ee5bb96fe5bad6ea5ab55f258115f457cd17c4f9d17d4fa117e4fa51824fb147246113ed51cdd94764dd91761dd4074d9d197409ce77365ca54eb544a4ebd3b1512dd927619d3f74d5d237461d017399cd8729139f421508d421108f763dd85 else 0x641d900640dbe46415bad5e8d79c6dfd79f6de57a16ef5b7c5e79ba26eed2e04b552d76db1b676e9d159457992869618c2425909c42698503f04fc83f017975e119f25e39a32679d7925dfd78c68b59e45c299f3583976f628575363c575c623988d5d3576562658985d4191e63458cc))) else (if page < 7 then (if page < 6 then 0xed439c0e7c3870dbd4f153414b952d1498524d479513544250a53ef4ed13a14e4d36f4d6d3304ab52663bf8eac3798ce82e50af82a3497621547fb1a10622137035b0b341f26cddb386ce5c216cf9c237049ae670f9aa36a11c3970e9a4068fd9fe67f5a046e31bd264d993864e9c0e else 0x28fca3b28d8a3228b0a222854a0928009f027049af267092824949212474917243890323e88ee238c8b4228c88c21a477f1df07771dc876c1d5c74e1d147331c146f61b986bc16f85bc16e45b416bc58f15bc562155054414cc5221198463117845a114844810fc42c10703fe0fbc3dc) else (if page < 8 then 0x2594bc529149d5221482518945f51694554f5d3d04f313c14b492cf4b2d2c14add2954a4928e4a1127c48992244861211450513c44d913044a911e443d10643f4e66398ce5e3964e52391ce1436a0da53680d963628d6a357cd343298ca43284c9e3264c903214c7d31d4c6530e8c26 else (if page < 9 then 0x62b19f46a6982c6121b05610998565f997765d983b60dd8355f79655568d5514d5d4094d59408524548351f8d223490bce500138e4e3138a4d893524d3d34d4e453554d4106c258cdce41a8f9c1f88f9a1884bca030cbc62f1061802d40b41844524144451008a8214045c11204080a9 else 0xbf0fa543458884244802053157965057b56bb4daa2081bba559062d204063460b4e7509b8ebe18bcac9454d15709ccbe2434cac6435cec1612d99164859876cb94236fa1c59665999566519936371c076375c05700db6f6fc1844611dbe55ecdbee6f8dbdf46b5ad563e1a356b51a9b)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2afd68258b9bea7064afc01d84f52c34b0b004c50a13e850700a05fc17f45f417cc5fe17c85f817c4e6e36cccae45bca4f29393e54cd892f1e1d40d50493fb4e213874d2002d51c142d52b547b51f1ad24181a983e354e17749dcc772ddca7721dc77719dc57711dc37709dc17701dbf else 0x4194949043989c051493f09799b83eb0a643354eaf3e8594d2958ab41e50a6f20382ed09ed6830be8a9d13cc5db3314cca527db143c454a73acc66e62947173ae90aa02e0fad002cceb001c79149c90af206449d11f10da773915d178430e2f7c2f70cccfb3034c62e097478d612493c) else (if page < 13 then 0x1258cf43edc1516d04e852e5c2335e2cbab0005074294ce8339c4bd820050ab08c811e091d075125c84a370cbac02c0188044c94825150680c54ba73e6198c203d174609cfd42b397b13ac0fe164887964598a910acd9ff519599d32d5dd04768cb446196dc54049351af80bd0128953 else (if page < 14 then 0x5ca972c575972b577168c6ae9ab64e51af96bf819f4dc98e55b459b96450294653994857155cd56cd9476525ab753cd5c75c717265b514f45751b7667754f25a159a0540150268955d06cd472e3ac82e75da894b2528fab178106f24d85c711f426941fca5545b827c3ee4cec0480487 else 0x3f5cac3046c1212590dde45951506bd8d6e1a140d70dd4a0b3f750db43642712b1cac52ea428c066c1970a40fda3f8014243510d50b8c2e80bd8ec03b24ec20b8431105401400a2426305a81671ce426f17642740519af245895c65745a3c5b4982a59dd5656f3016f6c8db256949c1f))) else (if page < 18 then (if page < 16 then 0x42a14e724dc49e200c1a12f6c5d83ab419c422c0b103000af3f54f9118288371770a76178907a4341abc5da1bb16501086625c0bb42218925e1d14d2acc1755b5914f458d7480a4db315a05620700561f5471bde06305d70ba81442b08ab12a8c16b11e08043134fa92ad40df1710fde else (if page < 17 then 0x61dcccc65f59201ea533903947fd4cd4f966300631253496825305e7178c95420309612f9197f3ba94250390a2542b85d62509ae4626d9983ee095b774d9972a14061299493461350821208e6b38e4e943e3dba42bed6700b3d6c60bad1a62f7584a4da4cba2e8c24518d4dcf25c079b else 0x4ee12716610eab0708fdb2a6817a41c8a960e34155068c6bf5dd46002b2191f4e101d9662916060f4cc8660882426d508111bc5d0418cec55dd997b08e81d411c81f4432599241d8f972f8d7715d9c9f327d14896664a8413907b622dd82b5324a5a336480d66000414500fd6623d333)) else (if page < 19 then 0x8bc035313c9e31f0419463b4f8e08b993d6ac81b308d14d15c90162055d87912481c007581d50768486055814833a415f1eb015e057587d51213ee45ecefa3f3ce795c84efd2aa0ccf662ccce3bf198365f0ef63b813342a3d3fd24c07884a68db532c12e54d2917139c135e1a90c2a else (if page < 20 then 0x1f5c88f22407985d7499e00dd680051c3e00b547e05d847dc45a07bd1f542f21f616d90bc42f35d897285c80491122d727298d4e412d0773069d74b05990bb13841695ddc1d321b14475d2823b05cc161058022102b823019e015a08c41b631d0163057015b6acd06e29cc4714328185 else 0x77748801f107bc1e4c7a31e907c556ec79f1eed8ee)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0x7e054407080690112032c012810f0182033c05e8103009604242c0831f02aa040401b810d008a156c0bd802d008606940d4815700320834014801500f600f410e80e503aa023c0488053002600e401180b9001a088c028803301ba03cc05f815901c6000c04c80070c06065c008809b0012021406b8063 else (if page < 2 then 0x42e08140538061014a013c00e80270192073401a809301520014051800f0b5201dc00080b7002e011c0638215010e01f4005803b011a071c02b86250342069c02e802f0336025410f80ab0092006c0158021009a02d402a80730106027c05081a300b2041c0be809d0062084c0ad8097008215740b980ad else 0x7c0c481f500b6034c02f8683))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x21c066007c08701b80870140087021c087021c03c021c087000007c020405d020c04b0184051006001101e805300cc05701a802b009c04300fc01e019001600b407500400470170028015402101e003900540540218079015802301ac020005c00501c001301940030020072002806d else 0x21c087021c087021c0870038087021c087021c087021c01c002c03d021c00f021c0870004087020808700d808700e807701a4087021c0370034035021c01401b0052021c087021c040016007301f407b01c404d01380480010009011005a01d00190068063021c03b019c002013c087) else (if page < 3 then 0x21c04900a4087021c0870104087021c087021c087021c087021c087021c087011400c009002f021c03e021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c08700e002c021c032012808700d002e else (if page < 4 then 0x21c087021c087021c084021c087021c087021c087021c087021c087021c087021c087021c01b021c087021c076021c0870188087021c087021c087021c087021c087021c087021c087021c0250178026013005f021c087016c0870018087021c087021c087021c085021c087021c087 else 0x21c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c0870048087016401d021c08701fc0680118087021c022021c087021c07e021c087))) else (if page < 7 then (if page < 6 then 0x21c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087 else 0x21c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c08700c0087021c087021c087021c087021c087021c087021c087021c087) else (if page < 8 then 0x21c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087 else (if page < 9 then 0x21c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087 else 0x21c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x21c087021c087021c087021c087021c087021c087021c087021c087021c04200a8087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087 else 0x21c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c06f021c087021c087021c087021c087021c087021c087021c087021c087021c087021c031) else (if page < 13 then 0x21c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c060021c087021c087021c087021c087021c087021c087021c087021c087001c087 else (if page < 14 then 0x21c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c0870200087 else 0x21c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087))) else (if page < 18 then (if page < 16 then 0x21c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087 else (if page < 17 then 0x21c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087 else 0x21c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087)) else (if page < 19 then 0x21c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087 else (if page < 20 then 0x21c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087021c087 else 0x21c087021c087021c087021c087021c087021c087)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x1b80bc052027c2041010804608084032011c204101080770808403a0118202100e80460808403a0198403a019008e1020808403f8404201f008c1010807c0230404201f00cc201f00c80470808403e01d8202100f8076100f80740230807c03a0198f84763e1198f8446f808403e01b8e84663a111c205d0108076100e806c01b6c07601f00df601f00d802ed80ec03a01bec03a01b005f601f00e806e32111ae03700f805f700f805c00f5c06e01900bee01f00c805f081440420118203101080468804401e00d8803c01a0098403e011007cf017807c01f7807c01e007bc03e00f005de01f008803ef008803c00ff008803c00f7804401e00bf804401e00b8403a011006cd016807401b3405a011006cd00e804401b6807402200de804401a005b402200d005f402200d005c9014806401348064022009a4032009002c9008802400b48044012005a4032009003c9008802400f48044012007,0xacd0aa00a720a440a1609e809ba098c095f0931090308d508a7087a084c081e07f107c407ae079807820754073e072806fa06cd069f06720644061705ea05d405a60579054b051e04f004c204940468043b040d03e003b303860359032d030002d402a70279024b021d01f001c40197016b013d011000e300b50088005b002d0000) else (0x3c81840b2057e2061028804788144092011e206102881278814409a011e205102780468213ba084de8212fa084b682129a0847e8211da0846682111a0030008203e01e00e0060020a0030010004101f00f00700208102080c4043fc07e03b01bfe03b01b807ff01d80dc05f0407e03b01bcec2533b08ecec2337607b01d806eec0f603b015dd80ec05601b9b84666c07601f00e006e032013005adc0ee03700bdb81dc06e027b701b809c02f0207102080c7881040620298203101480478810406202d820310168046080c405a029e203101780478810406202f820310178047101780a40230406202f014e202f0168046080c405e02dc405e02d014cbc2532f08ecbc223bc06202f013cb42532d08fcb423b2d088ed016809401bb406202d012f602f015802f580ec05a02bec05e02d015ca423f2908eca4233b80a404e007,0x9fa09cc099e09700942091408e608d008ba08a4088e08780862084c0836082007bc0758072906fb06ce06a10673065d06470631060205d305a4058e052a04fb04cc049d046e0440041203e403b60388035a032c02fe02d102a302760248021b020501ef01d901ab0195017f01690153012500f700ca009c006f00590043002d0000)) else (if page < 3 then (0x1790a0de42777909bde425f7908fde423b7908cde4223fc0ee05701bff03b819c06fe40ee05701bff03c81dc06f710a0dc42537108edc4223c40da069028f103781a40a3c40de06d028f103781b40d30207f03881bff81bc09e02ffe07103780bff81c40de067fe07103781afe81b409a02dfa07103680b7e81c40da04dfa0710368197e81c40da06be206902480a7c81c40d2029f20710348127c81c40d2065f2071034819ec2141b0847ec211dc20590288087f817c09e01ffe05f02b807ff817c0b601ffe06102f807f0817c0ae01ffe06102f815f0817c0b601ffe06102f816fe817409a01dfa05d02a8076e815409a01dfa06102e8077081740aa01dfa06102e8157e81740b601dba05b0268077081740b601dac8487c8164092019f206102c8127c81640aa019f205902a8127c81840b2055f205902b8067c81640ae049,0xa0109eb09d509bf09a90993097d09670951092308f508c708990883086d08570841081307e507b70789075a072c06fe06d006a206740646061805ea05bc058e05600532050404d604c004aa049404660438040a03dc03ae03800352032402f602c8029a026c023e021001e201b4018601580142011400e600b8008a005c002e0000) else (if page < 4 then (0x4c825c12a089a104c825c12bae0b704c825edc13e09904be882c4122089b10508244113a209104682268412208d044e882c412208fd1048823c113620af048823f3c15e09f047e7827c12208faf04f824411f9a0ad04e823684132091044e482a4132089c904c8244113520990488226040f2071020c081e40e20618103e81c40830207d0388186040fe071020c081fc0e20618103f81e40830207f03c8186040fe079038c081fc0fa0418103f81f40c30207f03e81c6fe17dbf85e6fe171bf8586fe141bf84eefe12dbf84a6fe11fbf8476fe111fe077037817ff81ec0ee06f8103f81bc0bf0207f03b817e040fe077037df42f37d0b0df42837d09ddf425f7d096df42537d08fdf423b7d088c081f40ea05dfe07b02d80eff81ec0d603bfa07b02d80eff81f40f603bbc85c6f2161,0x97b094c091d08ee08bf089008610832080307d407a507760747071806e906ba068b065c062d05fe05cf05a005710542051304e404b504860457042803f903ca03b4039e03880372035c03460330031a030402ee02d802aa027c024d021e01ef01d901c301ad01970181016b0155013f0129011300e400b60088005a002c00160000) else (0x3f41c20dd04ef0837419a09de106e835413bfa0e106e8357841ba0db04ef083741b60cdf10708344123c20d10648247c41c20d1064f0834419a091e10688334193c20d10678247c41c20d1067f0834419e0c9d10678334123c20d10678337841be0d1067f703781a00cf065031809dbc0d0067832818c08e02777037819e0ca063023809dde0df067831f7c19e0cb063f083741a20cdc105f02f01700b00500102000c105f02f01700a00205f82ec16e09fbf05d82dc15ff40be05e02ec1640aa04d7d82ec13603bfb05f82ec0777e0bd05d80efd817c0b805b82c814c096f705b825c06fee0bf05b80defc16e09701bf88304162091f105882a4123e20c105882a7c41620ad048f883041620adf105882b4153e20b10578246c415e0a9048d882bc15a091c105882bc15b620af05682a7bc1620af047f883a41620a9e905882a4113c20c10508247841820a104cf08284132091e1060828413bc20a104e82478414209d04ce0828413a099a104e8264123c20a104f82478414209f04ce0828413e099a104f8264123c20df050827f6c17609f04ded82ec13a09b,0xcd20ca30c740c450c160be70bb80b890b5a0b2b0afc0acd0a9e0a6f0a400a1109e209b3095d090708b108820853082407ce07770748071906c306940665063605e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 7 then (if page < 6 then (0x51827812001e0087e027012007c00e00428c13809000e00428c13009000c00428c120013008404103fa07dfb03dfc81e7dc0efea075f1038f781bfb40dbd2069e1030ef817f740bbb605bd702bea8157440a39a04dcb025d880c6bc05f5a02da9014d1808e840433e01f9d00ecd806e640332e0179500ac880463c01f1a00d89004c041e20e1060c041f20e1060c041fa0e1060c041fa0f1070c041fa0f9060c041fa0f9070fe83ec1ea0ddfd07d836c1770107c83dc1d3f20f706b82dfc41da0e9058c041e20ed074c041e20ef074fe83b419a0adf1076833415bf20e906482a7c41d20c9054fc83c41d20a9f907883a41930107083741a3c20df067827f841be0d704ff0837c1b609f8083f41c20dd,0x87f084307fa07be07820753073d0728071306fe06e906d406bf06aa06950680066b06560641062c0617060205ed05d805c305ae05990584056f055a05450530051b050604f104dc04c704b2049d048804730443041303e303b303830353032402f502c5029602670237020701d801a9017a014b011c00ed00bd008e005f00300000) else (0xfe05182780fc01efc05182780f801ef805182780f001ea304f01cc03de00a304f01c003dc00a304f018003d9c0a304f013803d980a304f013003d900a304f012003d800a304f010003d5c0a304f00b803d580a304f00b003d500a304f00a003dfc0a304e01f8039f80a304e01f0039f00a304e01e00394609c0398073c014609c03800738014609c03000733814609c02700733014609c02600732014609c02400730014609c0200072b814609c0170072b014609c0160072a014609c01400728c13c09c00f0073f814609803f0063f014609803e0063e014609803c00628c13007300c78028c13007000c67028c13004e00c66028c13004c00c64028c13004800c60028c13004000c57028c13002e00c56028c13002c00c54028c13002800c51827813001e00c7f028c0fc013fc05181f0027f00a303c004fc0146070009f0028c0c0013c005181000275c0a3017004eb014602c009d4028c050013a304f00780274609c00e004e8c130018009ff028c12007e0087e028c12007c0087c028c1200780085182400e6010f005182400e0010e005182400c0010ce051824009c010c80518240090010c00518240080010ae051824005c010ac0518240058010a80518240050010,0xe300df40db80d7c0d4d0d110cd50c990c5d0c210be50ba90b6d0b310af50ab90a7d0a4e0a1209d6099a095e092208e608aa086e083207f607ba077e0742071306d7069b065f062305e705ab056f053304f704c80499046a043b040c03dd03ae037f0350032102f202c30287024b020f01e001a40168012c00f000b40078003c0000)) else (if page < 8 then (0xd0048017f81f80a303f01f3f81f00a303f01e3f01f00a303e01e3f814607e039fc028c0f0073fe078028c0fc070fc078028c0f8070f8078028c0f0070f005181cc0e1fc0e005181f80c1f80e005181f00c1f00e005181e00c1e00e005181c00c1fc0ce05181f809df80ce05181f009df00ce05181e009de00ce05181c009dc00ce051818009dfc0cc05181f8099f80cc05181f0099f00cc05181e0099e00cc05181c0099c00cc0518180099fc0c805181f8091f80c805181f0091e00c805181c0091c00c80518180091fc0c005181f8081f80c005181f0081f00c005181e0081800a30398103c01800a30380103801800a30300103381800a30270103301800a30260103201800a30240103f815c0a303f00bbf015c0a303e00bbe015c0a303c00bab81460730177802b81460700177002b81460600176002b81460400177f02b014607e0167e02b014607c0167c02b01460780167802b01460700167002b01460600166402b01460480166002b01460400165702b014602e0167f02a014607e0147e02a014607c0147c02a014607801454028c0e6028f0054028c0e0028e0054028c0c0028ce054028c09c028cc054028c098028c8054028c090028c0054028c080028ae054028c05c028ac054028c058028,0xe940e760e3a0dfe0dc20d930d640d280cec0cb00c810c450c090bcd0b910b550b190add0aa10a650a2909ed09b10975093908fd08c108850849080d07d107950766072a06ee06b20676063a05fe05c205860557051b04df04a30467042b03ef03b30377033b02ff02c30287024b020f01e001a40168012c00f000b40078003c0000) else (if page < 9 then (0x1720b704cdc82dc153820b905bfa02f01700b20520253d412bea0bdbd04ad9828eac1474e0a3a5051ea827412baa09904ace826412b46093a3045d1821e8c10bf40ea055fa075032f903a8157c81d40cbf40f2075f6073ee073d604b015ef03580af2811404bb40d2065f605f02dfb02e816ef81740b77c0b2057ea05d02af502c8156e81640abcc0b7cc0ab6c0abf407a03bf407601df407602d8203d01df901c80df901b8066080e406fd402b9405a025b404a005ca029012da029012d500e8057a015002e402a005e806402bb009dc0275009d600f005f80340173803c00f7007801fc0120079401a005,0x7590737071506f306aa06950680066b06560641062c061705f505d305b1059c05870572055d053c051b04fa04d904b804a40490046f044e042d040c03eb03ca03a90388036703460325031102fd02e902c802a80288026702460226020501f101d001b0018f016f014e012f011000f100df00cd00bb009b007d005d003e00200000) else (0x16e0ae04f017808203701800bc04001f0075f810007f03e81b80bc03b01bdf810007f03d01d809e03edc06082741340998003c41820bb04880eef811c03f81f40c203b01000740351003881840520200088038011cc0d6064031c10dfc0fc07803841bc0dc0680300141fa0f207083741ac0928003f41f40f906e02ef201820bc056824812008c045022410c0840164e80f403e01e00ec05401afe07803bc1d40e606767027812008f045021a3c04f01f008003e01a00b4780b205701f008003e01a8f01780b603e01d808003e016f406082ec16e0a404a5c0100071034013c092030017de01f00ec04001f00e805802800cb801e40e206e03401840a00308f017807c02000f806802d6004001840bc05c0280082000e106082f81760b804e8102000e106082f81780b804f8102000c205c02c014007802000e80500192e03700f806002f015009afc07f03d01d80dc05e01f5800f207103081780b00500105f810007f03d01d80bc03eb802000e206c0340140061bc0be050027c134096fc07c03d41a80a3e106f835014609fdf06b82f81700b7051f083781b80d80680307f81920b805182640fc07903881a7e41ea0d5fd07c83d7cc147d60a3e7051f2828f6c19609bfb06f836f741b609bfb06e836f7c1ba0dbf706b831fdc1be0d7d50628257741aa095f506e8357c81b40d606a024b6c1afb60d5d706af203501980c50420113f417a0bbbd05d8276f41760adc105e82efe41720b7,0x10c110370fd30f7c0f400ef60e850e210de50d750d2c0ce20c4b0bf40bab0b620b0b0ab40a500a0709a3093408d00879082207be075a06dd0686062f05cb0574051d04d40498045c041303ca035a03380316030102ec02d702c202a0027e025c023a021801f601d401b20190016e0132011d010800f300aa00880066004400220000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0xb0038010007f030816009e0490107e833415a0a304675036819c0cb0457f03e01ee0e606b7e03ec1de0dff403e01e00ea07203501980c80540115201c80d406603200b00500250110013901a80cc06402d01580a802200957c0e406a03301900455903901a80cc0640117202d01580a8022009002800c004b681c80b405602a004a1e07202d01580a8012ae81c80b405602a004ada022009002800c004bc81d007803801900900297d03a00f007003201200525a07401e00e006402400a4a40e803c01c00c8048014bf81d007803801900900291f03a00f007003201200528207401e00e006402400a4740e803c01c00c8048014c6c5f905700bafd174415802cbf45d105400a32f18d4180040ba45a904f007ae8169c13c01ee046ed07001836d1abc1ac0d402b0152d415fc13801cb5057f04c0063a01c541d40e6035019b961c5c1cc066e2c6ed0720193811b641b405add86c306d016b6c1abc1a8054b0009204502181080120050018009d58e820f003875639683a80d5dac1f0078ed474107901cbab83c80e5c405d710075c405b71006ddac1fc07ee046dbd60689d5c687d1065fd0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1ba05a9b50581b4c57f,0xe140da30d670d2b0cef0cc00c430bc60b570b0d0ac30a540a0a09c00976092c08d5087e082707d00779072206cb06740642061005de05ac057a0548051604ca04980466041a03e803b603840352032002ad027b0249022401f201cd01b701a1018b0175015001380120010800f000d800c000a80090007800600048003000180000) else (0xbe03f010007d03a01840b603c01ddf023809c04001f40b603c01d808003b2e01f00dc06002f015003800fc20d805e82dc13e099e2013c08203001000440180088e01840aa03b00f807620090038818406001f00880380199e0be05802bc1540a6bf03f80fe07903881b80bc03e01be002b810006e027810407c03c01b80bc05201fc004001e40e206e028010407c03c01c00a7c018008003881b80d805002080f80780380187f03e00fe07d03c817809204101d80dfc41c20de06e03601417e08f03f81760b704001fc0e204f01d80dc04001f8003f81f40e206102f01340760209e04c017809203e01d80dc04001f00e8066fc0fe04001fc0f405701f00dc03f0007f03d015c07c037010007c0351e04f0178082037010007c03200ebc03b01b807c03a0190065e02c015a0aa05202323c09e02f00f807602000f807401de40e204f024810407c03c01c00bc0417e07f02000fe07d03901b80c805e02a00f806e02200947013806102a80ec04001f00e8052ec15008003f81e40e203b01b80bc0537007801e40e206c0278104060029ed610106081f00f1c406082ff88033fe07c83d81e00e807003601800b804001e2000fe07d03b01c40dc05002680f8076030e406a03301900b405401b808803e017fd06a82f01700b20520266f015807c02000f207603a01800ac05401c0062e008003881b80d004d0185f010007d03a01b00b803ca804c00e00600290130080032016002df810007f03d01c40ce03e01bde02380f804e02000f207603901680ac03c01c008804001d00d00480140060024b00e206501e00c005a02a9c02e011004802000f0050018009c408f017808201f00d0066b807c03001740b40540265f010007d03d01c40ca03cb704001fc0f406e01f00f007603701800bc05401ae202b813803001780b403e01d008ca02300a804c00e00600290130080032016008df810007f03981b807dbb0d5fe20c105f02f01700a00204e02000fa07402d80ec04001d00a5702a010007f03c81c407c03701800bc05200ebc04a01f00a804001e40ec07101c00c0052026ae03d00f807803b01800bc05402600d003afc0b704001fc0f403e01b807c02e00fbc02000fa07902f815c06f0007f03e81e80ec07201f00f006e022010007c03a01a00b804801e00c005001a000fe07a03b017807c02000f806802d2005001e00c004001d00d005002200e00647413c07601f00dc064031017808003e01a00cec02e013e09d04c825a7407f03e80f807803b01780b403e01d,0x1c981c271ba91b451afc1a981a4e19dd19941923188c1802176b16ee16a51600159015061495142513b4135f131612a5122911771106108910180fd90fb60fa00f160e8c0e100dba0d220ccb0c740bf70b930a930a3c09cd0976091f08c8082407b3071b06d106b9066305f3055c04c4043a03bc0365026601e9015f00c7007e0000)) else (if page < 13 then (0x4b023803c01800b405402000e80680232e05701c40ce03e01b80c005e02abc02000f2071033816006f1004801c40c2030010004401c008e806c03401920c60625f81fc08003f81e80ce03e01b80bf00150080034010407c03c01c00c00520260124b815c03e01d80c005e026008802f880f106782bc1540919601c40d603c01d80c005a024fe05b82000fe06b02080f807603701800befc0fe04001fc0ec06e03580f8077c405702000fe07d02780c005e02000fdf810007f03e819c07c03b01b80be820fe05b82000fe06b01f00ec06e030017df02500a804001f40f406501e00e00600290136002ec13808003e815408203b01000740357c04001f40e605c01e4b007803b01800b4048011005c7807c037010007c034011003ce825807a01f00f007603001680900177e07f02000fe07d03b01b807c03bc004001b008203e01e00e005a02000e80680237c09602ec10007d03880f0076030016806f8814104001f40ca03c01800b65807d03580f00760300168092500a801c00c00520260088016f011807c02dc10007902c00e006e02000c80230013004101f00e006002000e806401e007be04701f80bb04e02000fa06c02680f007602000edf02380fc05d827010007d02e00f00760250100076f80fc04001fc0fa07403600f00774107f02ec16e0ae04001fc0dc03e01d80dc06002f0074b009a03c01800b4054024bc02000fe07903a01a0070037fd07d03e41c20d605d828e3c09e03f815c07c037010007c035e20c805b828c1020600240107601700a004c82581297807c02000f207403881840920388003841bc0d8068030013c0980480083c81c20df06a033c125fc0c004001fc0ec06e02f010407c03c01c00c2f008003e81e40ec06801c78833c17c0af055029813f1c04e017008203b010007c03a019e204001e20c105c02b4081c408003c41a00ac054010405e02d0148083000e804101f00f0070032018009003a01b006c001e20ee0760340153c408003e41e40f107082a41480910387883a016e0af0548292a00fe06802780f807603801b80c005e02d014f02358f1018a0459701b807c03701800bc054029fe07c028c10207d020f702f815e0aa053023b301380900468228109f808003e81b00aa03c01d808003e01de006c030017a09e04e026412c02000c50413807d01e00e0064030016808003a005e405a02a00dc04401900b80280097c09d03f010007d03d01d007c03c01d80a804201d,0x1beb1b6d1afc1aa51a3419eb197a18e31872182817c4173a16c9164b15da154f14b7142d13e3137f131b129d122c1195110a10a610420fde0f460ebc0e170d720d010c4f0bf80b940b3e0acd0a6a0a2109b0093208e9085207fb07a5073406dd065205bb057104f304aa041303fb03d80374032b02e20299021c019f011400a50000) else (if page < 14 then (0x3c01620ae05602a0121e00c005882b8150090e805c02a414c0a40447803001620ac0540243601a00c90630310111b80d0066832818808c8003e41ec0f406c02e3e41ec0f407403601717c04001f40f406c02e7e83e81e80ec06e02f2000fd07d03d01d80bc9401a00600290130022f008003c81d80d0058fc06e83681a80cc04e6f02f813e09a04b023bb817c0b005782a814dfc0df06d035819c09e9601b006002d0150032000e106f03701b00a08003841b80d806802836017009904b0250111b00b8050026412c088d0050024411c08c0447083781b80d80680282000e106f03601a00a08003e41e80e806c02e3201300900448218109b00b80500264128088c0050827813809804870030014209e04e02437817c0a004f825811d900a8048022410c084b805802a414c0a40447c03c01d20e60720323c01d20e6072032015150098048022410c084ec05e02b41540a40467602f01600ad0550292b01380900468228109980ac0480234114084f007683a81c80cc0566c030413a0990447e83e81f20dc060dc82dc0f004000c65e31a850018008001f00f00700308f02780bc03b010007c02c00e8003c41c20dc06c02801231f04e02000fa05b01d808003b7f05d827010007d02a80ec04001dbf02000fe07a030815c07c0378e02700c205b01d808003a014bf02000fe076030816c07c03b8003e81e80aa03b010007c03b3807f03e816c07c03b010007c03a01600a47c16e09804001fc0f405e01f00dc060029010006402c011e202b80fe07102680c005e02000f806802200cbe03f010007f03e81e80e804d01dc001fc0fa07903081600a003e01d80dc04001fe203841820b002047007601f00e80640197804001e40e807103380de580ac03e819407803001680aa5c03e01b80c005e02a008801f880ae03b00c005e029010007c032011,0x150e14c5147c143313ea13a11358130e12c5127b123211e8119e1154110b10c2107910300fe60f9c0f520f090ec00e770e2e0de40d9a0d510d080cbf0c760c2d0be40b9b0b520b090ac00a770a2e09e5099c0953091708db089f082c07c80771070d069c063805d40570050d048303c4032c02bb022401e7019d014600e2007e0000) else (0xbc02000f207602e81540716004001840b80570280082300370100064028011003cb808203701780a8022007be02000fa07402d80ec03b7c03e81e80e807103080b7841820be05c02bc15a0408003841820be05d82640810007e83d01e20dc06682f2d807c03681a80c804c0164800c0040010807803801887013805c010007802800d20030010004201e00c0042bc06002f81680ac04e00f5e010007903b01d00b0038bf02000fe07a03b01b807d7e04001fc0f406903380fa3805c01e007403401400658010006102f01600a0020b002000c205c02c01400412c03600f006002d01500925803c01800b40540240064a00d003801800a40480089400e006002901300900112c03600f006002d0120032f008003c81d00d005801c5e010007903b01d00d003888014006001100700300117e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e00f806802c00e8f017807c02000f805801d1e02f00f804001f00d003ae007103701b00d00500185c010007103701b00d0030b802000e206e03401400611e01f008003e01a00b003a5c06e01f00c005e02a0074400a0030010004401c0088800c004001100700300111c02e00f004001d00d003220050018008002200e0064600b003801000640280088c00e004001900b00500115803001640ac05402400623803c01000740340140064700b803c01000740340148e017007802000e80500191002800c00400110060022000fd07d03d01d80bbe106082f815a0a90207082e013209604a0223601820b704f82641110007e83d01b80cd056f082f813e09a04b023b701780a004e8268129b80bc04e826812808cce057024011e08a0434001c20de06e03601a11802c00800320160044041fc0fc07803801810107f03f01f00f00607f03c01de0ea07302ba020fe07e03e01e00e0,0x14f4149d144613ef1398134112ea1294123d11e6118f113810e1108a10330fdc0f850f2e0ed70e800e290dd20d7b0d240ccd0c760c1f0bc80b710b1a0ac30a6c0a1509be0967091008b90862080b07b4075d070606af0658060105aa055304fc04a5044e040403bb0372032902df0296024d020401bb0171012700dd0093004a0000)))) else (if page < 18 then (if page < 16 then (0x5f010007d03601840aa03cfe07e03e01800a304302063807d02a80ec04001f00ef1015c02f016807c03a0118e01f40aa03c01000740352801b80c005e02d01480225007103280e006002901347009a03c0100074034014a0030010004101d80dc0612801b80c005a0290130022f808003e81d00e206b01dcb007803001680a80220059600f006002d015007400b1c01e008003a01a0088016f008003c81d80e804901c5e00fe07d03c8124070037bc81d00b805802a81100297f03d01780b805b025006a3805c01d808003e01d00a5f80fe07d038813c07601f8e01f40b603b01000740297e03f81f40ec05e02080eefc07f03b01c40c204f01f7e83e41ec0f107402e3c417c0af051827c123fa0f107703a01c20cde204001820bc05c0282f807f03e81e40b803bd805e82dc14009f04cc7005a02000e806800b7c03f81f40e206501dec03241820a904e8267c419a0bc05682a8123c4080030417009102050017608002080ec0411802c010403a0190046f030416e09f04c823a000c105d827c132040e106082ec15e0a902070832417009904b02465803b01780b405200cfd07c83a01b00c1ec05e02b414608cdf04f027013608afe07e03ec1d40dada04f027013608ad404e026012a084fc07c03d41c80d4c004c02000f206802c010407c03c01c00800320088003f817008203801b80c004001d00d0052780b803e01e00dc04001f00e806803200ec0028010407c03c01c00c00400110060023f81c007f03d01d80e206102f017009e0208003c81d80e806102f01600a00380106002000c205e02e014008203e01800830013004101f00c004001d00c80580110004101f00f007002d00e8068028011b083f010007d03d017007802000e806ba01b00b805b82a414009904400dc0514103f81f40f407903080f80780378003e81d00e206102f0134078020e405a02b008803a015005001a3004901c008003201600a5e010007903b01c40ca038,0x164b15f4159e154714f01499144213eb1394133d12e6128f123811e1118a113310dc1085102e0fd70f800f290ed20e7b0e320de90da00d560d0c0cc30c790c2f0be60b9d0b530b090abf0a760a2c09e3099a0950091408d8089c0860082407e807ac0708067e05f4056a04e0046303e6036902ec026e01f10180011000ae00570000) else (if page < 17 then (0xe204001fa0fa07b037017c0a304f0270131e20c005d828c13809002000c4053f20f105c02c01520a3fd06d82f81760a304ff101520a304c02000f20580208074033c08d5e0d702d0152380fd060028c08003c01000740340140036ec0e205040c205a01f008003e01d00d75636d03c01ac0d405c028c11007903481580a97804001fc0f207402c00e006ffa0db05f02ec14609a8f01fc0c203e01d808003e01d00b71023c11c07f028c13c07e030816807c02000ef101f80a304f01fc0f806102d010403bc408f04701f80a304f01fc0f806102d00f804001de203f81fa0fa07c83d01c00c0057028c13c080030016808201d00a4701580a304f02400fa06101d808003a014fe070036c1800be05d828c13e09604001d808203e01e00e004201d8f03f81c00a304f01800b405401f00dc04001f00d71025c11e07e033815c0a304f01f00dc0410180076500fc06402b01500a303e00e0060026fc07802ec1600ad051d702b014609002080c6fc02e014608803c81c40d36002380a3016808003a01a009003400de00a805182780f206900f5f010007d03d01e40b803cfe07c03801800a302e010407c03c01b807c03a01a00a7101fc0fc070030014609e020007c03b0007e83d01c20db05df101ec0a304f8267a01bb41477803c81d80e807102c00df8014609e048008403bd5cdd95f8147c08d5e0d403f817c0a801fb00092045021810808003f81e80ec05e01f00dc03e01d00d0048022004f906082b814609904b00b803ffc0b704f01fc0fa06101d80dc04001f00ef101ec0c105c028c12dc08d5e17c07e035810007d03c81840b205601df1018004101f00c003e01d00c80478810007883841820bc057028c05dac019c0ae02700bae008003f81c40d806802080be000fe07a03c81d00d005e01f00e006f0007e83841bc0d806783373019007203501980c804c024008b880f2070829013a09904a02481191e01f00dc03e01a00c804401dee0f2070035017c0a004f825812408ee2047808202000f806803200ee203040832803c8194070030014809be41920b80548298132096bc03e00fe07903401840af2805401a006e02f01680a65007103380dc060029012504076030016808003a00b8f01fc0b603b010007c02d7c04001f40f406501e00b6f80fc04001f40f405500ec6013005801b807c03a019,0x1aa81a1d19ad1964191b189d185e17d3175316b91655160c159b1503148513e01307127c11a410ff105a0fdc0f930f4a0ef10e710e1b0dc40d130c950c4b0c0e0be90b920b490b310b190ac009d8097508eb08a108070796072506e60682060505ae053e04cd046903ec03880365030e02b80261020a01b3015c010500ae00570000) else (0xe2c0e407001900c1ac019c0cc02701338810007e83e41e20c105c02c4147d58e2e0a303f81bc05f7e01e20b8054828c032011004f101f808003f81f40f206c02c00e3880fe07e02b814609e04e01fc0c202e0107101f008003c816006002f01680a40400190045f81fc0fc051827810007f03b01b80c203e01df101fc0fc056028c13c09c03f8184058020e203f417c0b8051828012001e00e0042c0044014605001800bc05a0200090044011d0038811905181c407003001680a4011c407e83e41e20b80518260040018fd06682b4146091eac6ed0e205041fc0f907003001700a304001fc0e205001e00e006002900a75637687101fc0e005182000fe07d03881840b60500107c835c17c0b805b828c13fc40bf05f01f80f005182000fe070030816b201460900148064013c408003e41d00da05c028ff81820be05e02e016e0af056828c0810007e83d01d80d605e02ec146095e203f015c0ac05181fc0f807101c00c0053fc0f005f02c015e0a3e203f015c0ac05182000fe07c03d01c406001ad5c1c4077028c09c040017007af808003f81f40c205501dd8005182400216002300a3048016007002901000640297c04001fc0fa06102a80f007770067830017c0bb05782a0146090047023010007102800c3f81e00c105f02dc15e0a3048ff03c01820be05b82bc1520a3e200c005e029010007c03200be204e825c11c07f028c13e07e01f00f006002f0148080032009b001c409704a02300ae054028c13003e01800bc05202000c804802360038812808c02a0146030014808003201400900440157e06002f81460a004f825812208003f81e80ec04001f7101b20a3bf03f81f00a304f823c10007f03e81e80f007603880f80777804001fc0fa07902c00e006fc40bf04b81fc08003f819c07c030017809ba01700a90518247880b0057828c13e091fe07c028c13c081020807bf81f80a304f020408201ed5e0a3039f03051eaf06a028c0fe05f02a007f7607102820a303f816008201f00c804b880f805182000fe058020807c033f80f905d82e014607c038010406201cfd07c82ec1700a304a74107e028c0f9c40bf047810007f02b808003fc40bc02a0100079038816008203e014c780c205701f00dc04001f00d7e83c41780b0056828ec0071027411e051816c08201f00c8048012004e202fc14607e0205e01fc0f805182000fc07402f81680a8038f405e02dc14609d04cf0235781680ac054,0x1bd81b991b5a1ae91a9d1a3719c6193b18a3180b17801702167515f5158415481453139f134912be1275121e11a1113010a5105c0fc40f5e0f070ed50e550df10d320ccf0c6c0c080b3c0a6109ad08fb08d8081907b5072a06ee06a4064e05f805d305bb056204e2047103f403ab037903150297023301ea015001130088003f0000))) else (if page < 19 then (0x8e00f007602000e805002200be205041fa0f807082f81580a303c00f806002000c804400c004e205041fc0fc07c02a014607f03880f0070028bf028c13c08003f81d80e206402b015007c03b00f71023c0ac05182780fe05602a00b0040019e205f823c11807c028c13c08003f81e00400190047101fa0e105f028c13e09da083f81f80f803f81f40f407903880f807803801bc7007802000e8068028011005f102000e106d82f81780a30507e83e41d00e106c02e2c0028c0320120088028013d00388178096028c10007903880f006002d008802f8810007f03841820ae056028c12007ef806402e01520a304c024388100070830415c0a301700a003201100471015c09e03700f806002f010007c0320140088023880fe07c03581820a304f0263880f807802b814609e03f81c006002900c8047880c8057028c13c09c0168064022009e202b81500a304f027012003e0180080032009e2028c13c09001800bc05202000c8027f81c20c105f028c12007e02000b0032009e202b815009e04c01fc0e203001780a404001f00c8047880cc057028c13807601e00c005202000f80640280110047101fa0f9060828c078030014809004001d00d0030011fc08003f81f40ec07103700f807603001680aae815fc388100070830405a02000c8044011c408f01fc0b602000f8067880f0051827813807001680800320110047101580a304f027007c02c0100064022008e203f81c00a304c75638b828c0fe071037ff03c01800a30408187f81e00a30408184083c406082e0102031e203c41800b0056828c10007f03c8160080038f106002e0146098048010006202ff105c02c01520a304c0243880fe07c03c01800b805180c78817c08e03c415c0a805182441000410188082b81580a302080c4053c407e83e41e20ef05c028eb014609002080c4053e00c005702a0146031e203f81e00b0057828fe01e00b805802a41475c0a805182400e2031e203f814607e0388104063bb00b405602a63406002b815806c02080ec0700240107140720192c08270039604130018d5c0cc0265f805600b2fc02a0051ab819c04ed840d402a65c06001031a02b805dbb01b40d602d015abf827013001c00c5fa05602a0058028,0x19741910184417ac1707167c15d7158014db1477141313ca137112ca124c11f6116b10c610620fca0f4c0eb40e360dac0cfa0c3b0b890af20a650a0e098308f808bb086f082607dd07a007080698064205de054604fd04a6045d041403ca0381033802e102af022f020a01e501c0019b01760151012c010700e200bd007e003f0000) else (if page < 20 then (0xe203f814609804001fc0820300148067880fe078838415c0a3050027c12208003f810405201ce203f81f80ae051827010007f02080a4039c408f04702000e106c0340138041010007c03a019f105d82b414609d048f101fc0fc057028c13c08003f810405201ea082b81580a301d80c005c02000e8018009e20bb056828c1191c070830017c09f04c023808203e01e00c004001d00c8030011c407f03f015c0a304802000fe04101480438812c094047023011007f03c414609f04c0104060029010006402200ee203f815e0a304c0200060019fe07d83c41d40e106f036013a091e203f81e20af051827c1300400180067880f1070830415e040e204782000f107082bc14609e04c02000fe0410140080033c408f04001e20e1057828c13c09804801040500198f03381580a304f01fc082037016008003200ee205042000f1070828c13c098048023c0820300148067880f1057828c11dc40bf05f023c11807f03f019c0b0051827813008003f81b8082028010006401d1e07e033814609e03f81f0082037010006401dc407f03f01e20e105782b414609e048f101e20af056828c13c090f105b82bc1520a304c02438812c09404702300ac051827013004101f00c0052019008f1025011c08c02b014609c01e00c00580290100064023e20bb05782b414609c04875638b9abc38817e05182000fe07d02b00c005a029013807f880fe078028c130080e203f81e00c004001fc0fa07203881b808203001680a0044011e203f41c20a304c01fc0ee018eac6ed0e205f82f812807f028c10007f03e81c40dc03801800a4011c4078038415a0a905182601236003880ae054028c13c09803700f806002f014808003e0190090023880e1060028c13e04001ed800e202b014606e01f00f006002f016808003a01900b804b8814104001fc0dc03001780800320140047f03c01dc0be057828c123c40a083f81e00af05182440fc0300100074032009e205041fc0ce051827813808003f81c404001cce057028c0fe071037f101fc0f0067830014609f04c02478811e01f00bc04001f00c802f8812e09404701fc0c0051826012207e038810406002f0100074032008e203f81c20c0057028c10006e02000c00400190088023880c0057028c13c07f037010006002000c8044011c403700f806002f010007c03200e005f0235784700b205601d808003a0140088016b807c03b01800bc04c02000e806402200be2050410007f03700c005e017e2047023011007803841800a304c01c008203000e80640220088e00f007602000e806402200bf9051806402200a004dd107c828c11004801471023c11c08c04401fc0c005f028c13007e02080c005e01900880238811e08c04401c209d02080c005e01f00c8044011c408e04602200fe06002f814609803f010406001d00c8044011fa0f907b03841b00b8bf03f81f80ae05182000fe07603881680ac05401f00eefc07f03b01c40b603e01d807ec007102820a301800b404001d00c80480237e06002f815e0a304f82000fe07a03b010007dc40a082a00d00300148080032008,0x232c22ae21fc217120cc20831ff81f6d1f311e651dda1cf41c901c201ba21b581a9919f4195c18aa186d176d16d51657160015aa14eb143913e3132212d8120c11a810cd10690f8e0f370e760deb0d950cf00c580c0f0b9e0b3a0a5409a208fd087f07f207680704063805d4058b053f046603c102f502ac01fa0196010900710000) else (0x38817e0bc04782300fe07e03c41760b7051827813009104001fc08203e01d80e006e03001780a0040019e205e01f80f1051827012207f01c00a0039c407f03f014609804802000fe0410180080033c408f04602200e1054028c13c09d048010406002f0140080033c40a083f81e20e1057028c12008003f80b805002000e0067880a8051827812004101800a003a019e204701e20ad051827812002800e8067880fe07e028c13e09804001fc0820300100067c416e0a90518244111c408e03f81f80f107082b41460a004f80f004001d00cf8830016e0ae051826012208002080f807803801700a0040019e203f81f80f1070828c13e09d,0x7ba066c05e10549047d03be034002c2022a01e1012f00640000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1292 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<7645 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank) i else 0x100000000000000000410000000000000000000000410000005002000000000000088000084102000180000000000000024981810102000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7646 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7646 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7646 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7646 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7646 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7646 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7646 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7646 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7646 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7646 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7646 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7646 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7646 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7646 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7646 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7646 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7646 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7646 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<7646 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<7646 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 12, refAt (1280+i.val)<7646 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1292) : refAt i<7646 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<7646, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1292) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7646, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1292
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51f01ffc148c07ff00d501ffc0b0407ff060501ffc0dfc07ff003b01ffc189407ff004501ffc1a2407ff080101ffc1e4407ff043901ffc137c07ff03ff0323c22241239060584a08181601ce060580718181601ca06058074818160cee0605818b8181604e60605845881816095e0605823181816041a060583028191e0552064783518191e0d9e06478142813b20c0b00e70302c038c0c0b00e50302c03a40c0b06770302c0c5c0c0b09410302c08340c0b02c10302c12bc0c0b03f70302c14740c0b05290302c21040c0b059b0302c145c0c0b05130302c143c0c0b050b0302c141c0c0b05050302c140c0c0b032f0302c03bc0c0b05230302c10ac0c0b08150302c147c0c0b00d50302c109c0c0b05c30302c118c0c0b04610302c117c0c0b045d0302c0ff40c0b0a050302c0e9c0c0b08090302c02240c0b06050323c14c40c8f064702fd419de095e067781fb819de0a3a06778294819de1082067782cd819de0a2e06778289819de0a1e06778285819de0a0e06778282819de0a0606778197819de0a3e06778291819de01aa067784a0819de0cee07d181b281f460d0607d181bf81f46135207d184b48263a0d0705250341c14840d07024d0341c25cc140106778257819de07ee0677828e819de0a5206778420819de0b360677828b819de0a2606778287819de0a1606778283819de0a0a06778281819de065e06778291819de08560677840a819de0a3e0677806a819de0a4a06778290819de132e06778415819de12d2067781bf819de049a09908009c147c002708150009c148c002707ef0009c05fc002704270009c2714002709410009c22c4002705210009c27fc00270013033bc0b140cef0069033bc01cc0cef007b033bc040c0cef0649033bc0d9c0cef034b033bc11f40cef0237033bc22a40cef087b033bc16a40cef028f033bc0dec0cef037d033bc0dbc0cef010d04564192604e60649845881926095e06498231819260c9206778154819de0d4606778367819de050a04ec8324c28041429010382928040e0a420103817f8040e05f6010381268040e12e60a008009c27fc0027051f0009c2054002705230009c1fbc002700e90009c039c0027042b0009c0354002704270009c2714002709410009c22c4002705210009c2824002702a90009c004c020701030324c09cc0c9301090324c122c0c9305a90324c0d340c93047d0324c08dc0c9308a90324c21ec0c93028f0324c0d840c9308990324c043406a905a98154816a604fe05a9810a81a8a091702c104fc4042606ce0109823e80426046e010984548042610f6010985038042605c6010981478042606f601098158804260f3e0109808680dba020700130081c2714020709410081c2824020702a90081c27fc0207051f0081c2054020705230081c1fbc020701b90081c05fc020700ed0081c03a4020700e50081c038c0207042b0081c0354020709e90081c109c020708b10081c1494020705210081c11b40207046b0081c122c02070a0f0081c184c0207047d0081c24cc0207022f0081c08840207096b0081c1bec020709630081c0ac40207026f0081c25d40207062f0081c05a4020706490081c0b7c020701090081c040c0b53062b02d4c130c0b53097702d4c0b9c0b5300cb02d4c03340b5307cd02d4c18740b5305a9033bc0b940cef02ff033bc0dc40cef001b036e4184e1422034c8245c004c091709c50245c250409170a090245c0aa4091709ff0245c147c091708150245c148c091707ef0245c03a4091700e70245c0354091708b10245c14840917089f0245c1854091705190245c1454091705110245c1434091705090245c11b40917046b0245c0b0409170a0b0245c28340917048b0309c11f40c2709330309c08f40c2702210309c1f440c2706fb0309c258c0c2702b10309c09bc0c2707910309c27e40c27040f0309c0bfc0c2705490309c0da40c27050304c24004e138a001384a08004e1412001381548004e1162001382578004e08c6001380098184e04e6061381068184e0db2061383678184e050a04ec8009c250400270a090009c1484002705250009c0934002709730009c27fc0027051f0009c2054002705230009c1fbc002700ef0009c03b4002700e30009c10ac002700d50009c27a4002709c50009c227c002706150009c1464002705150009c14440027050d0009c20e40027046d0009c11ac002704630009c11840027045f0009c11740027048b0009c283c002702fb0009c0d34002709170009c15040027031b0009c11f4002709330009c14140027022f0009c08840027054f0009c1bec002700890009c0ac4002706830009c1fa4002705310009c008c0027001303984122e1412048b84ff8122e0a3e048b840a8122e0a46048b83f78122e01ca048b80738122e01aa048b84f48122e138a048b84a08122e1162048b82908122e0956048b82548122e08e2048b82368122e08d6048b822e8122e0826048b85098122e063e048b823e8122e1266048b81108122e12d6048b837d8122e12c6048b81588122e04de048b83c88122e136a048b815d8122e05ce048b81208122e0f9a048b82bc8122e093a048b82468122e0cee048b83098122a063f0413018fc148c063f042b018fc2054063f051f018fc0354063f089f018fc1854063f0519018fc1454063f0511018fc1434063f0463018fc1184063f045f018fc1174063f090f018fc0c04063f031f050bc1534142f050b050bc265c142f077b050bc1414142f050f050bc140c142f0513050bc25a4142f0531050bc145c142f07b9050bc1e44142f003d04cf4284e0a420a13844f8284e0c2a0a13828c8284e0a2a0a1382888284e06460a1382a88284e060a0a1381c18284e0a0e0a13823e8284e12660a1382828284e045e0a1382818284e130a03988504c27fc1413051f0504c2054141305230504c1fbc141301b90504c05fc141300e90504c03941413042b0504c0354141309e90504c109c141309c50504c1494141305210504c282414270a13050bc285c1405) (ReplayFast.packedGroup 3 0xe90312c03940c4b00e30312c039c0c4b042b0312c03540c4b04270312c27140c4b09410312c14940c4b05210312c19dc0c4b03170312c0ffc0c4b03650312c27dc0c4b06830312c0e9c0c4b037f0312c00ec0c4b09a90312c18140c4b03970312c11f40c4b02370312c22a40c4b087b0312c281c0c4b02e30312c0a3c0c4b03fb0312c0ac40c4b079f0312c0434079d060582138181608c6060582308181608be0605822e8181605920605803f818160fea06058002818160b66053081ffc12bc07ff03f701ffc147407ff052901ffc210407ff059b01ffc145c07ff051301ffc143c07ff050b01ffc141c07ff050501ffc140c07ff032f01ffc03cc07ff00e901ffc039407ff00e701ffc205407ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1382908004e0026062583128191e00d2064780398191e06fe064781b28191e049a064784b9828020c4b04af0312c004c0c4b03f70312c14740c4b05290312c21040c4b059b0312c145c0c4b05130312c143c0c4b050b0312c141c0c4b05050312c140c0c4b09e90312c0ed40c4b032f0312c147c0c4b08150312c148c0c4b07ef0312c03ac0c4b) (ReplayFast.packedGroup 0 0x4e138a001384a08004e0a4a))))
def a0 : List (Nat × Nat) := [(9,0xe203f81460980400104060019), (129,0x1c407f03c41c20a30480078038010), (132,0x78830016e0a304f026012208002080f8078038014008003c019), (399,0x1c408e04601500a304c0240082030014008003a019), (511,0x1c40a083f81e20a304c01f8082030017808003a019), (581,0xe2047823810007083601a0041010007c03a019), (724,0x1fa0f1070836013a091), (770,0xb00128051826006e03001780b405202000c805802400a), (777,0xe2047823011007082a014609e048010406002f0140080038019), (804,0x1c40bc03f81e20e1051828013e09103f80e005001c), (827,0xe2047823811808803f81e20a304c01f80820300178080032011), (833,0x7101fc0f1070828c13e09d), (1289,0x1c40a083c415c0a304c024006002e014008003a019)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a90323c10c40c8f01850323c0a8c0c8f03850323c11f40c8f09330323c23dc0c8f022f0323c268c0c8f039b0323c23e40c8f00890323c14e40c8f08050323c065c0d0902a3801480a8e0a3e02a3801d80a8e0a4602a3806d80a8e0a4202a3816480a8e12aa02a3834080a8e137602a380d580a8e0d260740810ec0a14043b0013010ec27a4043b09c5010ec2504043b0525010ec1484043b02a3010ec191c043b0483010ec11ec043b05c5010ec08740b31064782098191e0a460647828f8191e01b6064782138191e0a420647844f8191e0c2a0647828c8191e0a2a064782a58191e064a064781d48191e06da064782858191e0076064780228191e0a0e064782828191e0a06064782d08191e070a0647823e8191e046e064784548191e10f6064785038191e05c6064781478191e0786064781588191e076e064780b48191e0e52064780868191e02e606e682d0c147c0b43003b02d0c109c0b43046302d0c11840b43045f02d0c11740b4302c902d0c01fc0b4308bb02d0c16cc0b43053102d0c00b40b43000502d0c1cdc0b43005b03944156e0a46055b80228156e0582055b828f8156e01b6055b80c28156e0d2e055b834a8156e0bb608808151c0b04054702850151c148c0547051f0151c036c054700130151c27a4054709c50151c2504054708b10151c1494054705210151c11c40547046f0151c11ac054704610151c11740547055b0151c1224054702a90151c16040547047b0151c17140547068b0151c08d4054708290151c23ec054706230151c255c0547095d0151c1234054704910151c12e4054707a30151c1e94054704db0151c0924054702a302d0c1c2c0b43026f02d0c16840c8f03670323c0c040c8f07f901c0416860c0605a1818181686062605a1818481686021a08f082c0c14940b03052302c0c147c0b0303a902c0c0db40b03030702c0c00ec0b0307f902c0c00a40b03004502c0c0e6c0b03073702c0c27c40b03005d02c0c0acc0d11055b81608156e050a055b80098156e13d2055b84e28156e1282055b82928156e0a42055b82ad8160609060581823d816060d1605818157816060c4605818414816060aba058182c081686046a05a181c08168606ce05a182d080c020b03052302c0c10bc0b0302c102c0c147c0b0300db02c0c0b240b03095702c0c180c0b0302ff02c0c0c0c0b0305810323c034c0fe9060381608180e0a460603828f8180e12860603800b8180e0fea0603804c81eba0abb031502aec0df40abb07f901d24156e0026055b82ad80f12050b00130142c2714050b09410142c1a0c050b06250142c0d4c050b00130142c27a4050b09c50142c2504050b08b10142c12bc050b04630142c1574050b02730142c0834050b06030142c0aa4050b06a30142c1b3c050b028502764180e0826060383128180e0a3e060382138180e0a42060381e28180e0c06064781c28191e08fa0647811b8191e11520647843d8191e140e064781478191e0786064781588191e076e064780868191e0fc2064780b981caa0c0705230301c18940c0703c50301c06140c0704130301c10bc0c07089f0301c18540c0705190301c14540c07054b0301c142c0c0705070301c14140c0705030301c0ea40c0703250301c147c0c0700db0301c118c0c0704610301c117c0c07045d0301c01fc0c0706030323c002c0c8f00050323c14c40c8f008d0323c011c0c8f04e70323c16440c8f00d10323c10240e49060382918180e0c4a060381e28180e030a060381068180e0826060382908180e0a4a060381268180e0a3e0603806d8180e084e060383018191e00aa064780d78191e0e520647815d8191e018608b28301c18940c0703c50301c104c0c0705230301c10bc0c0703c10301c147c0c0704270301c0b1c0c0707d70301c28140c07039b0301c02240c07041b0301c1fd40c0700830301c02640c0700d30301c06540c0707290301c1f9c0c0706570301c200c0c05055f828f8157e00fe055f81648157e0a46055f80c28157e01b6055f82908157e095a055f82558157e0952055f80758157e033a055f80dc8157e0cc6055f83308157e0cca055f82968157e0a76053882aec104c0abb052302aec10bc0abb001302aec25040abb09c502aec18940abb090902aec144c0abb051702aec166c0abb04af02aec0f040abb052702aec227c0abb061502aec14640abb051502aec152c0abb050b02aec27a40abb03a902aec147c0abb042702aec22c40abb05c302aec14840abb04a902aec0c1c0abb055b02aec0f140abb055f02aec0e140abb047d02aec24cc0abb08f702aec08bc0abb022102aec26940abb039b02aec25ac0abb02e702aec23e40abb008902aec0f0c0abb07cd02aec14e40abb045502aec0ee40abb042102aec15740c79055f81548157e0826055f82918157e085e055f83128157e1212055f82898157e0a2e055f82cd8157e095e055f81e08157e0a4e055f81d48157e0a3e055f82138157e1162055f82548157e00fe055f80068157e134a055f80aa8157e11f2055f81dd8157e0a72055f81338157e050e055f84108157e083a055f83858157e0772055f83a88157e05ba055f800c8157e010a072082adc004c0ab7030702adc104c0ab7052302adc10bc0ab7090902adc144c0ab7051702adc166c0ab704af02adc0f040ab7052702adc227c0ab7061502adc14640ab7051502adc152c0ab7050b02adc27a40ab703a902adc147c0ab7042702adc27140ab7094102adc170c0ab7052102adc12a40ab7018502adc156c0abf038502afc11f40abf093302afc23dc0abf022f02afc26940abf039b02afc23e40abf053902afc11640abf042102afc157c1009055b82098156e0a46055b82178156e1212055b82898156e0a2e055b82cd8156e095e055b81e08156e0a4e055b81d48156e0a3e055b82138156e0b86055b82548156e00fe055b80068156e134a055b847c8156e0a72055b820e8156e08b2055b82ad81d420c4b05210312c14940c4b024d0312c120c0c4b047b0312c0abc0999) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4af000dc0f0400370527000dc0db4003703a9000dc0c9400370523000dc1484003704a9000dc0c1c00370029000dc191c003703c5000dc06a400370385000dc11f400370933000dc23dc0037022f000dc0884003709a3000dc0e6c003702e7000dc23e40037042d000dc0224003707cd000dc14e4003703b9000dc10840037001b0151c18f4054700930398406a60a4601a9828f806a601b601a98164806a612aa01a98340806a6054601a980d4826ea0c8f03070323c227c0c8f06150323c14640c8f05150323c152c0c8f050b0323c141c0c8f05050323c140c0c8f09090323c144c0c8f05170323c166c0c8f04af0323c0f040c8f05270323c0db40c8f03a90323c0c940c8f05230323c14840c8f) (ReplayFast.packedGroup 2 0xb60a46002d8044800b60a3e002d801d800b6084e002d8231800b608c2002d822f800b608ba002d8164800b600fe002d845d800b60b66002d8302800b60a62002d8050800b6005a05fa800dc227c00370615000dc146400370515000dc152c0037050b000dc141c00370505000dc140c00370909000dc144c00370517000dc166c0037))))
def a1 : List (Nat × Nat) := [(13,0x7101e20e106002b814609e04c024010007f02000c0040019), (22,0x5800e2028c13003e01800bc05a029010007c032012), (270,0x3880fe051826010007f018008003a019), (322,0x3880fe051827c13008003f80c0040019), (685,0x1c08d5e1c404001fc0fa02000f807402c014), (686,0x3880fc05702b014609e04801f005e01d), (687,0xeac6ed0e205041fc0a304001fc0fa03c01c00c005e029), (704,0xe203c41800ae051827812004001f008003a019), (720,0xb001c4051826007c03001780a404001f00d0064028012), (769,0x1c4056028c13c03e01800bc05202000e8064022008), (786,0x3880f1070830413e040)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb58324802d6030a00b58052802d608fa00b5843d802d6034200b581a7802d606c200b58242802d60f7e00b58229802d60d1e03568050c09cc014302cf0050c22c4014305250050c148c014305210050c147c0143046f0050c11b40143046b0050c092c014306e10050c229c0143004f0050c0d2c014303690050c16a4014300b30050c0df4014303670050c11f4014306190050c21ec0143028f0050c0a5c0143037b0050c0dbc014306cf0050c0b7c0bcd004b82918012e0856004b840a8012e0a3e004b806a8012e0026004b81678012e084e004b84e28012e0a42004b806f8012e01ce004b80728012e01d2004b80bf8012e033a004b80dc8012e009600a18050802d6016a00d384978034e059200d3823e8034e115200d3843d8034e140e00d380848034e05c600d381588034e007600d384ba8034e0e5200d38211818ea016b00a1005ac147c016b0523005ac0354016b042b005ac109c016b0815005ac037c016b0013005ac0b3c016b09c5005ac2504016b0525005ac1484016b0853005ac00ac016b0485005ac222c016b02c1005ac02d401a70a0f0069c02b401a703010069c11f4126500b5805c827b20143004b0050c147c014305230050c03540143042b0050c109c014308150050c037c014301b90050c0674014300e90050c0394014300130050c0b3c014309c50050c2504014305250050c14840143046f0050c11b40143024b0050c2764014306e10050c17c4014302b50050c0b9c0143004f0050c2774014300b30050c2784014302a904eb4013e13b2004f822f8013e08c2004f82368013e08de004f82908013e0a4a004f81258013e0be2004f82718013e090a004f84458274a0097051f0025c148c009700d50025c10ac009704270025c2054009700df0025c06740097017f0025c0394009700e70025c004c009702cf0025c2714009709410025c22c4009705250025c1484009706830025c006c0097002b0025c24bc009702730025c0834009702c90025c11f4009708a90025c21ec00970a070025c023400970a030025c19240097028f0025c0ac4009700a50025c2814009707b90025c0e740097010d01d1400ae059e002b8237800ae08d6002b8230800ae08ba002b8429800ae090a002b84f8800ae0d6a002b81498182a003702cf000dc149400370521000dc229c003709c9000dc24a4003709cf000dc0e04003700b501804004e138a001384a08004e0a42001384f48004e0026001b800d800ae078e002b823d800ae0d16002b8157800ae0c46002b811c8259200370013000dc27a4003709c5000dc250400370525000dc14840037001b0015c0b140057004f0015c00ac009704830025c11ec009705c502cc400ae0a46002b828f800ae01b6002b8213800ae1162002b8292800ae0a42002b844f800ae0c2a002b828c800ae0a2a002b8257800ae1212002b82a5800ae064a002b81e0800ae0752002b81b6800ae0a26002b8285800ae0a4e002b8033800ae00be002b828b800ae0a0e002b8183800ae06a6002b82cd800ae0a0a002b84fb800ae0b52002b8281800ae0736002b81e2800ae085a002b8044800ae030a002b8005800ae070a002b823e800ae046e002b8454800ae10f6002b8171800ae051e002b81e1800ae076e002b8229800ae0fc2002b8411800ae02fa002b802b8139a001705230005c0614001700890005c10b40017051f0005c036c001704270005c118c001704610005c117c0017045d0005c01fc0017041b0005c0284001707510005c002c005700050015c14c40057002b0025c012c0b2100a1825480286013200a180508034e0d0a00d383088034e11f205388027c0b14009f05230027c147c009f00db0027c109c009f08b10027c1484009f06830027c1894009f09b90027c0ea4009f03530027c01c4009f03070027c09cc009f008d0027c0f14009f01850027c013c01a703850069c11f401a702370069c22a401a7087b0069c0a3c01a703c30069c0edc01a704530069c043401a707e10069c24dc01a7017d0069c068401a7039b0069c02240c01008d8154802360d9e008d836c8023604f204ba8027c147c009f007f0027c0b24009f089f0027c1854009f05190027c1454009f054b0027c142c009f05070027c1414009f05030027c2424009f05130027c145c009f059b0027c01c4009f03070027c104c009f04af0027c0f04009f05270027c0c94009f05230027c036c009f04270027c1484009f04a90027c118c009f04610027c117c009f045d0027c0614009f004f0046c002c011b00050046c14c4011b008d0069c011c01a704e70069c168c01a700d300cac066c032b08f900cac19840a71004f82918013e030a004f828f8013e01b6004f80ca8013e0736004f80448013e0fea004f804c8013e01a6004f83d78013e009e04e680cac148c032b018500cac147c032b007f00cac2424032b051300cac145c032b059b00cac12bc032b03c100cac149c032b00db00cac1494032b04a900cac11bc032b046b00cac1214032b07bf00cac27c4032b023300cac1ad4032b03b900cac0acc032b02e500cac0484032b06ef00cac0644032b019500d4c06640353075d00d4c1d44035300c900d4c10740353061100d4c23e40a71001b82918006e0a3e001b806d8006e0026001b84f48006e138a001b84a08006e0a4a001b82908006e050a001b810e8006e003601a98241806a608f601a982e2806a60b3201a98345806a6055e01a9811a806a6105201a98311806a6042e01a981a7806a6069601a981a6806a6122e01a9818d800b200370523000dc147c003700db000dc109c003708b1000dc149400370521000dc227c00370615000dc146400370515000dc152c00370325000dc0ea400370353000dc0db40037050b000dc00ec00370507000dc141400370503000dc006c035309f700d4c16a40353039b00d4c0f140353002d00d4c0e140353047d00d4c08dc035308a900d4c21ec03530a0700d4c0a3c035303c300d4c0ac4035303b700d4c0434035307e100d4c05cc0e11) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x24b0025c2764009702b50025c012c014308a70050c0dfc014300690050c0dfc014305230050c10ac014308150050c147c014300d50050c109c014308b10050c1494014304ad0050c11c40143046f0050c037c014300e90050c205c014305d90050c0afc014300450050c0b7c014303650050c279c0143048701244012e062e004b84e78012e01720396801bc004c006f051f001bc109c006f09c5001bc2504006f0525001bc012c006f02c5001bc00dc014300690050c01cc014301030050c0284016b00b50069c0d2c01a7036b0069c27dc01a700a501b4402d604e600b58167802d6116200b58292802d60a4600b58290802d608de00b58341802d613fa00b58046802d606c600b581a8802d6069a) (ReplayFast.packedGroup 2 0xde002600378167800de138a00378292800de0a420037801b8012e009600a181da80286015a00a1805480286014a00a1818b80286072e00a181d38028608fa00a184548028610f600a184fb80286051e00a181fd8028606ca00a181e780286021a08768025c00dc009700130025c0b3c009709c50025c2504009705250025c14840097))))
def a2 : List (Nat × Nat) := [(5,0x3ab1bb4b001c405702b014607f03e80c005e02d014807c032012), (9,0x7101fc0a304c0200060019), (13,0x1c407882bc14609f04e0260082031), (21,0x7882ec15c0a304e0240082031), (27,0x7101fc0a304c0200082019), (39,0x1c407f03c41c20b005782b414609e), (70,0x7e83c41c20d8068028c14009f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17383a3805ce138203468081c2504020709c50081c026c020702730081c2054020705230081c10ac0207051f0081c10940207089f0081c1854020705190081c1454020708390081c004c0207053f0081c1414020705070081c142c020703490081c036c020706a70081c06e40207017f0081c143c020705130081c145c0207059b0081c12bc020703430081c149c020708b10081c1494020705210081c12b4020704ab0081c12a40207024d0081c1f3c0207020d0081c0cdc0207008d0081c19ac020703470081c14b40207055f0081c1994020703330081c14ec0207047d0081c08dc020708a90081c14e40207087b0081c0b8c020704590081c18ec0689009b840a8026e0a46009b82158026e0a3e009b82128026e113e009b830a8026e0a32009b828a8026e1072009b80098026e0a7e009b82828026e0a0e009b82858026e0692009b806d8026e0d4e009b80dc8026e01de009b80758026e0a1e009b82898026e0a2e009b82cd8026e095e009b81a18026e0a4e009b848a8026e0632009b84e28026e1282009b84588026e0a4a009b82908026e095a009b82548026e05f2009b804d8040e0662010380358040e02060173819b805ce0cd601738014805ce0a5a0173827f805ce0c7e01738047805ce05be01738098805ce11f201738199805ce067e0173829c805ce08fa01738133805ce126601738317805ce045e01738154805ce066a0173832780d1a020708150081c148c0207042b0081c147c020704250081c227c020706150081c1464020705150081c20e40207053f0081c1414020705070081c142c020700db0081c1a9c020700e90081c06e4020703310081c0be40207006b0081c22440207050f0081c144c020705170081c12bc020703430081c149c020708b10081c1494020705210081c11840207045f0081c2764020709cf0081c2744020702b50081c138c020703330081c0cd4020702670081c040c02e7034700b9c270402e702a900b9c18bc02e702df00b9c130c02e700cd039f4040e0836010380dc8040e01da0103828f8040e084a010382918040e08560103840a8040e0b360103806d8040e095a010382558040e0952010380c28040e0c9e010383268040e0a72010382968040e138e0103829d8040e0ebe06728050c01ac0143051f0050c1094014305230050c10ac014300db0050c0114014305d30050c1e3c014306590050c04b40f09009b80098026e05f2009b840a8026e0a46009b82158026e0a3e009b82128026e113e009b830a8026e0a32009b828a8026e1072009b829f8026e0a0a009b82838026e0a16009b81a48026e01b6009b83538026e0372009b80778026e01da009b80758026e0a1e009b82898026e0a2e009b82cd8026e095e009b81a18026e0a4e009b848a8026e0632009b84e28026e1282009b82908026e095a009b82318026e08c2009b822f8026e08ba009b83418026e1206009b803a8026e006e009b819b8026e0cd6009b82968026e011e009b81998026e08fa009b84998026e045e009b819a8026e0112009b84048026e0ef2009b83f3814c2011f05230047c147c011f00db0047c12ac011f04a90047c118c011f04610047c117c011f045d0047c0b24011f007f0047c192c011f08ab0047c19c4011f05310047c14ec011f00010047c14e4011f041d03a8400de05f20037841c800de12060037803a800de0a4200378292800de049a0037848a800de063200378291800de08de00378236800de08c600378230800de08be0037822e800de0c4e003784e7800de13920037819f800de06660037819a800de002e00378404800de0bee00378003800de000205308009c2714002709410009c22c4002705c30009c148c002705210009c147c0027089f0009c1854002705190009c1454002704270009c004c006f02cf001bc00dc011f068b0047c152c011f03c70047c036c011f00a10047c241c011f00b50047c023c0137036d004dc00ec01370103004dc0e6c013700a3004dc0e140137047d004dc22a40137087b004dc0b8c0137028f004dc0f0c013703b7004dc05a40137010d004dc1b9c01370173004dc06fc0137017b004dc2004013700c5004dc0d4c0137009b00bec16a402fb065501e24040e0a3e0103801d8040e1212010382898040e0a2e010382928040e113e010382428040e1116010384fb8040e078a010381a98040e08260103802f8156a011f02730047c0b3c011f068b0047c0f1c011f051f0047c109c011f08b10047c170c011f05250047c148c011f05210047c12b4011f024d0047c1a0c011f020d0047c26e4011f008d0047c0d4c011f03c50047c104c011f01850047c034c011f01030047c0e6c011f00a30047c0e14011f047d0047c22a4011f087b0047c0a3c011f03c30047c0edc011f04530047c0434011f07e10047c23d4011f008f02b04040e08e2010382378040e08d6010382428040e0f7e010384f88040e0d6a010381248040e0772010381598040e05ca0103815f8040e0242010383ae8040e032206ee8069c1e9c01a704a10069c0a0c0bc900b58183802d6126a00b58055802d608fa03848050c148c0143051f0050c00dc014300130050c0b3c014309410050c1a2c014303c70050c036c014309c50050c22c4014305250050c1484014304ad0050c11c40143046f0050c11b40143024b0050c2764014306e10050c17c4014302b50050c0b9c014303bb0050c012c014308a70050c0db40143003b0050c04c4014300a1005ac06c4016b0741005ac1d0c016b005f005ac0afc016b0353005ac121c016b05a9005ac0924016b057704f3402860a4600a1828f8028601b600a18458802860a4a00a182388028608de00a182308028609fa00a183a2802860e8e00a181e28028605e200a1817680286091200a18154802860b5200a181248028610fe00a1825181e920097046d0025c11bc009705210025c14940097024b0025c0b3c009705f10025c2764009709410025c1a2c009704610025c117c009709cf0025c138c009703850025c1a0c10f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x9b82918026e0856009b840a8026e1072009b80098026e0a7e009b82828026e0a0e009b82858026e0a1e009b82898026e0a2e009b82cd8026e0692009b806d8026e095e009b81a18026e0a4e009b84e28026e1282009b82908026e113e009b830a8026e0a32009b828a8026e095a009b82558026e0952009b83538026e02fe009b80dc8026e013601018081804060662010180b980406066e01018335804060a5a010180bd8040606660101823e80406046e010184548040610f60101817180406051e010181a2804060676010180b4804060c760101837380406020e01018080805f608aa017d8440805f60a72017d80c5805f60cea053a80bdc12bc02f7001300bdc0d0c02f7052700bdc12b402f7052300bdc147c02f7034900bdc036c02f7052100bdc250402f709c500bdc205402f7042b00bdc109402f7089f00bdc185402f7051900bdc145402f7083900bdc14fc02f7050500bdc141c02f7050b00bdc1a9c02f701b900bdc026c02f7010300bdc0cc402f7017300bdc0cdc02f7066b00bdc14b402f700ef00bdc03ac02f7050f00bdc144c02f7051700bdc166c02f708b100bdc12ac02f704a900bdc01fc02f7055f00bdc22ac02f7034700bdc14ec02f705a900bdc14e402f7090300bdc204c02f7006300bdc0d1402f704810472405ce0a460173828f805ce01b601738292805ce0a4201738237805ce08da01738125805ce0cde01738116805ce067e01738370805ce026201738173805ce09fa) (ReplayFast.packedGroup 0 0x9b828f8026e084a))))
def a3 : List (Nat × Nat) := [(9,0x3880fe0518260100019), (27,0xe205041e20af051827c1380980480104060018), (37,0x1c407f03c415e0a304c0240080031), (71,0xe586ed2c007102fc12e09403f815c0a304001fc07003001780a4024011), (77,0x7101fc0a304c0200082030), (80,0x71023c09e04001fc0e405602080b404401f00e804401c00a), (90,0xf106002dc146098048010006202f), (105,0xfe07e03ec1e20ea070836014009f), (185,0xe205f81e20e1057828c13009104001fc03e018)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6bb00aac211402ab029d00aac1e8c02ab04ed00aac234c02ab049900aac1abc02ab026b00aac1bd402ab04b700aac1bdc02ab025502bd402660a4600998217802660a420099823d802660a4a00998241802660f9600998162802660a3e009982138026611620099841c80266095e009980068026612860099820d80266002e009984a4802660a0e00998285802660a1e00998289802660a2e009982cd80266114200998420802660a5200998295802660f5a009984a68026605c600998064802660ea60099804c81d52000b04130002c147c000b04270002c148c000b02c70002c039c000b00e50002c03a4000b01070002c0bdc000b02ff0002c0c0c000b003b0002c0114000b08090002c1ca4000b07370002c1384000b07c50002c00140b55010780758041e01ca010780738041e0826010782918041e085e0107828f8041e084e010782908041e1396010780068041e0fda0107805f81ca2017b051f005ec109c017b0523005ec0c54017b037d005ec0d8c017b0395005ec02f4020f000d0083c00ec020f04130083c01540e51010381878040e0742010384a28040e001a038e805ec0c54017b037d005ec0e94017b00170344402b60a4200ad8292802b6049600ad804d802b6002600ad817a802b6128200ad8458802b60a4600ad828f802b6095e00ad8231802b6077e00ad8183802b6039200ad80e1802b602ae00ad81e1802b6078a00ad8240802b6096200ad84c5802b612d600ad844a802b6091200ad8422802b6047e00ad814e802b605c600ad815c802b609da00ad8249802b611a600ad831c802b608d200ad8172802b6048e00ad81a9802b6015a00bd8363802f60db200bd836d802f604be06de8056c01c4015b042f0056c227c015b06150056c1464015b05150056c152c015b050b0056c141c015b05050056c140c015b03250056c1c4c015b02b50056c07a4015b03bb0056c03d4015b073d0056c058c015b01610056c25fc015b096903994026e0026009b84a08026e102a009b804d802b6015a00bd8167802f6017a010384928040e124e010381d68040e137a0103805280e82015b009b0056c148c015b042b0056c2054015b051f0056c0354015b04270056c004c015b02f50056c2504015b08b10056c1494015b05210056c12bc015b04630056c02b4020703f30081c0764020701d50081c0fec020703fd0081c1204020704b10081c262c0207096b0081c2254020708450081c08fc0207023d0081c0a74020702e30081c0ae4020704ed0081c124c020706390081c11a4020702470081c0d94020700730081c0384020700e70081c0394020700e90081c03ac020700ef0081c03cc020701030083c0ed4020f09a70083c041c02ab037f00aac00ec02ab09f900aac1e0c02ab027101e74041e0562010780098041e05ea010784a08041e1162010782368041e08d6010781068041e0e260107845c8041e0db2010780f78041e0d7e03968081c233c020709b10081c08ac0207098101cb402b6013600ad8291802b6085600ad840a802b60a3e00ad806a802b6084e00ad8009802b605ea00ad84a0802b6116200ad8292802b60a4200ad8257802b608c600ad80e6802b6038e00ad80e8802b607de00ad81f8802b607da00ad8194802b6090200ad8258802b6131600ad844a802b6091200ad8293802b6108a00ad8176802b6047e00ad811e802b6053a00ad8297802b6092600ad8469802b60c7200ad8420802b605ae00ad8234802b605e200ad8123802b606ba00ad8039802b601c200ad8074802b6037200ad80568040e075a010380818041e06ee0107844d8041e008a010784a38041e09be091c8081c2504020709ab0081c0834020704bf0081c0f74020702df0081c0554098d00ad8256802b6095600ad8254802b6119e00ad84d9802b6045200ad8173802b609ca00ad8357802b6098e00ad816f8208201370013004dc026c015b02cf0056c02f4015b09250056c0c3c015b00ad01d64026e0a46009b82158026e102a009b828f8026e01aa009b82138026e0026009b817a8026e1282009b84588026e0a4a009b82908026e095e009b82318026e0136010381f98040e062e010380ec8040e03aa0103803d8040e07f6010381fe8040e01c2010382408040e0962010384c58040e112a010380738040e01c6010380728040e108a0103814e8040e0926010382348040e06ca010384cb8040e132a0103811e8263201370523004dc10ac01370815004dc147c013700d5004dc109c013702f5004dc22c401370525004dc1484013704af004dc118c013701cd004dc071c013701d1004dc0fbc013703f1004dc0c3c01370481004dc12c40137098b004dc22540137007b004dc21140137029d004dc038401370493004dc039c013700e3004dc039401370469004dc0d7401370999004dc265c1329001384a08004e0a4a001382908004e1072001384e28004e0026009b804d8040e0672010382418040e08f6010382e28040e0d16010381578040e13c6010383128040e1052010383118040e0472010382678040e06620103819a8040e05f2010383fc8240a01370013004dc0d24013709c5004dc2504013708b1004dc149401370523004dc14840137051f004dc11bc0137046b004dc026c020702cf0081c0404020702730081c040c020f03370083c02a4020f00a50083c0ccc020f03350083c11f4020f08a90083c281c020f087b0083c1214020f088b0083c27c4020f06b50083c0a3c020f03450083c0d1c020f01f10083c0a64020f033b0083c1b3c020f02df02f34040e1282010384e28040e0a42010380098040e0136010380808040e04e6010381678040e0692010384588040e0a4a010382918040e08de010382368040e08d6010381258040e0cde010384538040e0dc2010380278040e06620103819a8040e02e6010380598040e0372010381998040e0f760103823e8040e0c32010381628040e052e010383678040e0db20103825c8040e093e06de8080c0be4020300b90080c02b4020303330080c273c066d) (ReplayFast.packedGroup 3 0x4cf0056c1334015b07cb0056c1ecc015b02270056c0d94015b037f0056c0b14015b03970056c0e9c015b04130056c00ec015b000d0056c239c0e5100998290802660a4a0099812580266119e0099804d8026600260099817a80266128200998291802660a3e009982308026608be0099822e8026601b6009980568026609060099823d80266099e00998266802660f96009983d980266044e00998162802660d7200998359802660206009980e180266017a009980e48026602aa009981898026607260099804c80d8202ab052100aac11ec02ab052500aac120c02ab08b100aac12bc02ab04ad00aac12ac02ab04a900aac118c02ab046100aac117402ab07ad00aac12c402ab098b00aac225402ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xad8389802b6056a00ad8386802b6050e00ad8410802b60e1600ad81dc802b605aa00ad800c802b60e7a00ad80b081cb20133009b004cc147c01330427004cc004c013302f5004cc250401330525004cc1484013304af004cc092c013308cf004cc0264015b03f70056c1474015b03f30056c0f1c015b03170056c14a4015b04830056c11ec015b) (ReplayFast.packedGroup 0 0x2b6060e00ad8230802b608be))))
def a4 : List (Nat × Nat) := [(2,0x388141056028c13c09c04800f806002e014808003a019), (9,0x1c407f028c130080), (76,0x1c407f03c015e0a304c0240060019), (77,0x7101fc0f00518260082019), (86,0x10007e83841b80d806002f815c0a304f826812c09003881b80d806802000c004001d), (94,0x7101f80ac054028c13c09c04801f0040019), (128,0x7882dc1460980480104062018), (129,0x7101e00ac054028c13c09c04801c0040019), (131,0x7102820ac05182700600290100074032011), (170,0x38810007e83e41e00e106082b01500a304e0260118088)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad819b802b60ff200ad819a802b60e2a00ad819e802b600320690804dc1a2c01370525004dc11840137045f004dc1174013707b3004dc089c013706b9004dc1acc02a9009980098026605ea009982908026601360099804c802b6015a00cf823d81ef2015b00ad0067c0264019f009b0067c004c019f02f50067c2504019f08b10067c1494019f05230067c1484019f051f0067c227c019f06150067c1464019f05150067c12bc019f04630067c0efc019f054b0067c0c94019f03c70067c0ea4019f01c90067c070c019f050b0067c036c019f03c30067c0f14019f05070067c1204019f04b10067c262c019f096b0067c2254019f04890067c1414019f08450067c08fc019f023d0067c0a74019f02b90067c140c019f04ed0067c124c019f08d30067c18e4019f04690067c091c019f03530067c033c01af036d006bc017c01af0045006bc035c02af092700abc1684070900d781b68035e00be00d784588035e0a4600d7828f8035e095a00d782548035e137a00d781488035e0d5e00d781db8035e04da00d782ef8035e05be070a8067c12ac019f04a90067c11b4019f046b0067c0834019f07130067c1b64019f02710067c07bc019f01ed0067c1afc0d7500ad804c802b6013600ad8009802b605ea00ad84a0802b6116200ad8292802b60a4200ad8257802b6095a00ad8255802b6095200ad8231802b6049600ad8467802b6117e00ad84d9802b6045600ad81df802b6078e00ad8272802b6039200ad80e1802b604d200ad81e1802b6078a00ad8240802b6096200ad84c5802b612d600ad844a802b6108a00ad814e802b60d7600ad8276802b6092600ad836c802b60e1600ad824c802b603ea00ad812b81bda0133009b004cc2504013300990056c0b3c015b09250056c1a2c015b03bf0056c0c1c015b00b101d44026601360099828f80266084e009980098026605ea009984a0802660a4a00998291802660a420099804c802b6015a00cf81e38033e110e00cf818b8033e076a00cf82418033e08f600cf82678033e099a00cf83e58033e12ca00cf806b8033e06ca00cf81bf8033e058a00cf81658033e082600cf801d8033e008a00cf80148033e12a600cf840d8033e00b607288056c0bd4015b05250056c148c015b05210056c147c015b00db0056c02b4019f04830067c11ec019f05c50067c133c019f04cd0067c1f2c019f02c50067c033c02af035d00abc0bec02af034b00abc245c02af031b00abc0d4402af01c900abc070c02af015700b0c00a402c3036100b0c0d8c02c309a100b0c225402c3096900b0c0ae412bd00cf817a8033e0a4200cf80568033e08f600cf82928033e090600cf83e58033e058a00cf82e28033e099a00cf83458033e0a4600cf828f8033e01b600cf82138033e116200cf82178033e082600cf80b08033e02ca00cf81878033e118e00cf81828033e05fe00cf80e48033e0a0600cf801d8033e008a00cf81898033e0a0a00cf83d68033e131600cf81768033e053a00cf831c8033e05e200cf80bd8033e060200cf838d8033e043e00cf81818033e132600cf80448033e0f0600cf80678139a02f7051f00bdc109c02f705c300bdc255402f7007f00bdc1ca402f700c700624059602c201658209805960a4601658217805960a4a01658056805960906016582908059608f6016582e28059605ea0165826680596099e016583458059602ca017b80bd805f606ee017d81c7805f6075a017d83fc805f60e3603a080bdc104c02f702f500bdc148402f7047b00bdc149402f7048300bdc1f2c02f702c500bdc171402f704cd00bdc133c02f7068b00bdc148c02f7051f00bdc036c02f701c900bdc055c02f7017b00bec1c6c02fb017d00cac0654033707f900cdc00a40337095f00cdc0e8c033709a104ca4065608260195829180656085e0195828f80656084e0195845880656113e0195830a806560a320195828a806560a2201958286806560a120195841c806560a02019582a3806560a920195818e8065606f6019581b4806560a06019583d680656136e0195810f806560522019584c98065612b20195807d806560f0601958021823a202fb08b100bec0ec402fb096100bec0e6402fb07ad00bec0a4412b1017b81c1805ee06ce017b84ab8257a02cb02f500b2c148402cb047b00b2c149402cb048300b2c1f2c02cb02c500b2c22c402cb02c900b2c1bfc02cb016500bdc0ddc02f703ad00bdc256c02f7068100bdc0bb41315016580068059605920165817a805960a420165823d805960a4a01658241805960f96016581628059611620165828f80596095e01658231805960392016580ab8059602f60165803f8059612a2016581bd805960f5a016582588059613160165844a8059605c60165814e805960dd2016582768059611a6016580b2805f60e2a017d8172805f606e2017d807b81cf202f7000d00bdc22c402f7052500bdc148402f7036b00bdc0ec402f704b100bdc262c02f7089500bdc0bb402f7029d00bdc253c02f7029504694058602c2017b8187805ee0386031480b0c104c02c302f500b0c148402c300ad00b0c11ec02c3052500b0c120c02c307cb00b0c0b1402c305c500b0c133402c3016100bdc05cc02f701c300bdc0ddc02f7038f00bdc0eb402f707f900bdc1c6c0741017382e2805ce0766017381ca805ce0e36055c80b0c148c02c3051f00b0c036c02c3000d00b0c058402e701c300b9c0ddc02e703ad00b9c1a0402e701a304af405860592016181f8805860766016184a880df2015b05230056c147c015b00db0056c0bd4015b08b10056c1494015b05210056c12bc015b04630056c0efc015b03070056c0ea4015b01c90056c070c015b01570056c0f0c015b03c50056c1204015b04b10056c262c015b096b0056c2254015b04890056c2114015b023f0056c08f4015b029d0056c0b8c015b04ed0056c124c015b08d30056c18e4015b04690056c0b94015b02470056c0d4c015b00710056c02b402c3036d00b0c268c02c3002900b0c26841329) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xad844a802b611ba00ad8370802b6053608d2804dc0264013709d9004dc0ad401370521004dc273c01370523004dc10ac01370815004dc147c013700d5004dc109c01370013004dc0bd401370941004dc0c5401370395004dc01ec013700e1004dc039c013700e3004dc0394013700eb004dc03b4013709eb04ed4026600260099817a80266128200998292802660a46009982908026610720099822e802660132009b81a48026e0682009b80e88026e0392009b80e18026e0672009b81a28026e0d52009b81a38026e0906009b82e28026e099e009b82668026e0f96009b82588026e112a009b849c8026e0f7a009b84818026e0f46009b81988026e058a009b817c8026e04f2009b80228026e0136) (ReplayFast.packedGroup 2 0x56c1484015b00990056c273c015b00130056c0bd4015b09410056c1494015b06830056c2724015b00ad0067c0c4c019f03930067c0d84019f007b0067c148c019f042b0067c2054019f051f0067c0354019f04270067c041c01c100ad8292802b6091200ad8290802b6049600ad8458802b608de00ad8236802b6096200ad8495802b612d6))))
def a5 : List (Nat × Nat) := [(76,0x1c407f03c0146098), (77,0x7101fc0fc057828c13009003e0104060019), (86,0x1c407f03f41700af051827c13009003c0104060019), (185,0xe203f01c20c1057028c13c09003e010005001d), (189,0x1c4051827812007601f00c005e029010006402c014)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5003dc01ec013702cf004dc214c0137002b004dc12140137088b004dc0b04013707fd004dc12040137087b004dc225c013701c7004dc0c5c013700b901cb401ee000a007b8291801ee0856007b840a801ee0a3e007b806a801ee084e007b804c801ee0136007b818b801ee076a007b803d802b601c200ad8073802b601c600ad8072802b601d20676804dc026c015b00ad006bc01a401af007b017f402b6013600ad8009802b6038e00ad80e6802b6000a00ad828f802b60a4600ad806a802b6013200ad84a0802b6116200ad8292802b60a4200ad844f802b60c2a00ad828c802b60a2a00ad8288802b60a1a00ad80568035e118e00d781898035e062a00d7817f8035e060a00d782818035e090200d784c58035e12d600d7844a8035e007600d782828035e05da00d781468035e057200d780bd81532015b05230056c10ac015b051f0056c0354015b08150056c109c015b00e10056c03ac015b00e50056c026c015b00130056c0734015b00050056c1484015b00ad006bc120401af047d006bc0ec401af037b006bc0e4c01af007f006bc00ec0b3d00ad8002802b6002600ad80e3802b6013600ad80568035e0a4600d782158035e0a3e00d7806a8035e102a00d782138035e01c200d780748035e01ca00d780718035e039a00d7804c8035e128200d784588035e08da00d782358035e01ae010780838055e02aa015784998055e04420157837d8055e12d6015781588055e0762015781b08055e131e037a80aac148c02ab042b00aac147c02ab00d500aac205402ab042700aac038402ab00e900aac039402ab00e300aac184c0705010782918041e08560107828f8041e01aa0107840a8041e084e010780708041e01d2010780728041e01c6010784588041e0592010780068041e1302010781718041e12d6010781d88041e06c2010784c780dea01af0523006bc10ac01af051f006bc035401af0815006bc109c01af00e1006bc03bc01af00eb006bc039401af00e7006bc001401af0099006bc004c01af0941006bc22c401af089f006bc185401af0519006bc145401af0511006bc143401af0509006bc20ac01af08a5006bc152401af031d006bc0dac01af096b006bc140c01af028d006bc22dc063d00ad8291802b6085600ad828f802b601aa00ad840a802b6084e00ad8070802b601d200ad8072802b601c600ad8009802b6128200ad822f802b60ffa00ad81d9802b6114600ad8415802b6135200ad81b1802b6132a098e804dc004c013701cd004dc026401370941004dc148401370683004dc026c015b04810056c11f4015b03130056c0e4c015b03610056c01ec0159009b84a08026e0132009b83418026e0a42009b82928026e049a009b81618026e0026009b80e38026e013600d781628035e00e600d7803d8035e11d602fc804dc004c013701c7004dc073401370523004dc10ac01370815004dc147c013700d5004dc109c01370099004dc2504013708b1004dc227c01370615004dc146401370515004dc14440137050d004dc03840137009b006bc035c020f08c70083c0c4c020f05030083c25ac020f05050083c0b8c020f028d0083c0a2c020f054d0083c2364130100d782918035e085600d7828f8035e01aa00d7840a8035e084e00d780708035e01de00d780758035e01ca00d784a08035e013200d783418035e000a00d784588035e113e00d7830a8035e0a3200d7828a8035e0a2200d782868035e107200d7806b8041e06a2010781b08041e0a820107848b8041e0636010784b58041e0a0a010781468041e116e054c806bc148c01af042b006bc147c01af00d5006bc205401af0427006bc038401af00ed006bc039401af00e7006bc148401af0525006bc093401af0005006bc026401af0941006bc22c401af0413006bc1dec01af00ad006bc284c01af031f006bc24cc01af0221006bc08bc01af096b006bc0e8c01af097d006bc02240fd100ad8291802b6085600ad828f802b601aa00ad840a802b6084e00ad8070802b601da00ad8075802b601ca00ad8071802b601ce00ad84a0802b6013200ad8341802b60a4200ad8292802b6049a00ad8006802b613d600ad84e6802b6056a00ad84f8802b6056609ee804dc148c0137042b004dc147c013700d5004dc205401370427004dc0384013700e5004dc038c013700e7004dc250401370099004dc1a0c01370521004dc14940137024d004dc004c01370463004dc11840137045f004dc1174013707fd004dc224c01370315004dc0cb401370363004dc210401370413004dc265c0137059b004dc1dec01370995004dc145c01370513004dc143c0137050b004dc141c01370505004dc140c01370531004dc0054013709ef004dc0ad40e61000582918001608560005840a800160a3e0005806a80016084e0005804c8001600260005817a800161282000582908001613b2000584e780016056a0005804d80016000a00ad818b802b6072e00ad803d802b601c200ad8073802b601c600ad8072802b601d600ad8076802b613d609da8002c026c000b00990002c2764000b02b50002c1484000b09cf0002c148c000b042b0002c2054000b051f0002c0354000b04270002c004c000b02f50002c2504000b01cd0002c0014015b04810056c0c4c015b03930056c01ec015b00e10056c039c015b00e30056c0394015b00eb0056c03b4015b09eb04ed4026e0132009b84ec8026e0a42009b82928026e0496009b84a08026e08de009b82368026e08c2009b822f8026e059e009b82f88026e09c6009b83418006a000b00130002c071c000b01cd0002c1484000b00990002c273c000b05250002c092c000b02cd0002c148c000b042b0002c2054000b051f0002c0354000b04270002c0bd4000b09410002c026c000b00ad0002c2744000b0005006bc033c01af00e1006bc0b1401af0069006bc01ec11d500cf84ec8033e01d200cf84ed8277a000b05230002c10ac000b08150002c147c000b00d50002c109c000b02c10002c01cc000b0a0d0002c001401c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5150011c0014004709410011c0264004706250011c152c0047050b0011c141c004705050011c140c004706830011c0d4c004704130011c0c94004709e50011c0ea4004709b90011c004c004702f50011c22c4004705230011c147c0047046d0011c11ac004704630011c11840047045f0011c1174004709330011c0884004708f70011c08bc004706fb0011c0e6c004706cb0011c0224004700170011c09bc004700430011c1ff40047008d0011c08140047070b0011c0b74004707210011c014c004700550011c0254004707310011c1dec004707e70011c008c0a61004382908010e0a4a004381268010e1162004382388010e08de0043846b8010e0d9a004381018010e05060043823a8010e04920043825081c2a007b089f001ec1854007b0519001ec1454007b054b001ec142c007b0507001ec1414007b0503001ec2424007b0513001ec145c007b0325001ec0ea4007b051f001ec109c007b0525001ec148c007b0463001ec1184007b045f001ec1174007b02c9001ec0034007b007f001ec2674007b003d0021c010c00f70083003dc1fd400f7064b003dc0e6c00f70531003dc27c400f70027003dc0acc0e61003d8006800f60592003d8209800f60a3e003d8213800f60a46003d844f800f608c6003d8230800f608be003d822e800f60ef6003d8462800f6116a003d8394800f60a62003d8042800f6007a099e8002c0264000b02e90002c004c000b05250002c1484000b045f0002c2054000b) (ReplayFast.packedGroup 1 0x4700050011c0264004709410011c1484004709e50011c1a0c004706250011c0d4c0047003d0011c0e140047047d0011c227c004706150011c14640047))))
def a6 : List (Nat × Nat) := [(2,0x7101fc0a304c0240082019), (17,0x7101fc0a304f826012003e0180080032011), (30,0x3880f106002b814609002000f80600290100074032011), (33,0x1c408003e41d00e106802e014609f), (103,0x1c40a084001e20e1057828c13c0980480104060019), (170,0x1c407082b81500a304f02400820300140080038019)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4af0007c0034001f03f70007c1474001f05290007c2104001f059b0007c145c001f05130007c143c001f05230007c10ac001f051f0007c0354001f00990007c004c001f02f50007c1494001f00050007c13dc001f09410007c09cc001f04270007c0ba4001f08b10007c1484001f046b0007c118c001f045f0007c0384001f00e70007c03a4001f000f0033c0dfc00cf048b0033c0d9400cf02150033c27dc00cf05a90033c1a8c00cf06cf0033c0e9c00cf07fd0033c0ff400cf049f0033c09ec00cf027d0033c120400cf061b0033c124c00cf03d90033c0e5c00cf04b90033c053400cf041b0033c092c1235000f82918003e0856000f828f8003e01aa000f804c8003e0026000f817a8003e0a4a000f80028003e09ee000f82138003e01c2000f80068003e1282000f82908003e049a000f83418003e0f9e000f81b28003e07fe03b48006c0014001b00990006c004c001b02f50006c2504001b08b10006c071c001b000d0007c003c00cf02c50033c01a400cf00730033c1a8c00cf08a30033c09fc0695000f80098003e038e000f80068003e039a000f82918003e0856000f828f8003e01aa000f804c8003e05ea000f82928003e000a000f827b8003e1282000f81398003e084e000f84588003e0a42000f822f8003e01c2000f80738003e01d2000f80338003e001e00718240801c60ffa007182d48012a00cf00990033c148c00cf00130033c0bd400cf05250033c001400cf04f70033c0ba400cf09410033c22c400cf04af0033c11ac00cf045f0033c019c00e305a90038c1ff400e3061b01ca4019e04e6006781748019e1162006782578019e08d6006780258019e0c36006781b38019e0916034c8007c2504001f00130007c0bd4001f00990007c0014001f01cd0007c071c001f000d0007c148c001f042b0007c147c001f00d50007c1494001f04f70007c109c001f00e10007c039c001f00e90007c019c001f02730007c22c4001f02c90007c003c00e309f70038c16a400e303b30038c18840749000f84a08003e0026000f817a8003e0132000f80028003e039a000f80e38003e001a000f82918003e0856000f828f8003e01aa000f82928003e09ee000f82138003e01c2000f80738003e01d2000f80338003e01e2000f80758003e04e6000f84588003e0b86000f80258003e001e0071801d801c60916007181b1801c606a2007184c5801c600fe0071817680312001f00990007c004c001f09410007c0b84001f08b10007c1484001f051f0007c228c001f036b0007c25ac001f007f0007c0b8c001f028b0007c1ba4001f000f031a4019e04e6006784588019e0a4a006782908019e0a3e006782378019e08da006781258019e13b2006783378019e045a0067815a8019e0dc2006784ea8019e0b52006780258019e0902092a8025c22c40097037b0025c122c06c1000d8291800360856000d828f8003601aa000d804c800360026000d817a800360a4a000d80028003609ee000d84a08003604e6000d82138003605d2000d8458800360a42000d82578003608e2000d82358003608be000d8126800360d06000d83e780036041a000d835180036011a000d8367800360ffa000d81d98003606c6000d825d800360902000d830d800360086000d82598003600e6000d824b80036072a000d81458003601c2000d823c8003600fe000d807580036090a08568002c0264000b09410002c1484000b00050006c0034009702cf0025c012c00cf068b0033c02d40751000d80028003600ce000d804c800360026000d817a800361282000d80068008a00cf00990033c004c00cf02f50033c250400cf03c70033c1a2c00cf09e30033c08c412c90023828f8008e084e002382928008e0a42002381838008e09060023823d8008e0b8a002383458008e046a002384f18008e0c4a002384148008e099e002381188008e049e002381808008e05fe0023803f8008e05f6002381818008e058a002384aa8008e0076002383f68008e08260023804181ca2001b00050006c004c001b02f50006c2504001b05250006c1484001b000d0011c019c004700710011c008c010b036d0042c0d2c010b047b0042c1714099d0023804c8008e1282002383418008e0c4a03528006c148c001b051f0006c036c001b00050006c0264001b00130006c0bd4001b09410006c1494001b05210006c227c001b06150006c1464001b05150006c1444001b050d0006c20e4001b00230006c01ec001b000d0042c0214010f047b0043c1714010f068b0043c08d4010f04cf0043c08c4010f054d0043c255c010f094904a14021605ea0085803d80216001a00858291802160a420085828f80216113e0085830a802160a320085828a80216095e008582548021608da008582358021608be0085822e802161212008582a5802160782008581b6802160752008581c2802160a2600858285802160a4e0085801d8021600520085823e802161266008581108021611ee0085828b80216045e0085837d802161346008582cd802160736008583658021605ce008580d38021611f20085821680216011200858137802160c3a00858352802160a720085817280216012e0085821081d5a001b05230006c147c001b00db0006c0bd4001b05250006c1484001b000d0042c0214010f04830043c11ec010f05c50043c1a2c010f08290043c133c010f02310043c250c010f06030043c245c010f034b0043c0c6c0059008580068021606da008581d4802161346008580d181a0200f7051f003dc109c00f708b1003dc148c00f70521003dc227c00f70615003dc146400f70515003dc118c00f70461003dc117c00f7045d003dc276400f709e3003dc273c00f709d1003dc0ad400f704e3003dc152c00f70325003dc0db400f70385003dc0e6c00f70267003dc142c00f7003b003dc003400f7042d003dc106c00f7062f003dc141c00f702df003dc141400f706a5003dc140c00f7005b003dc021c00f70097003dc1ca400f7059f003dc196c00f70415003dc02040a61) (ReplayFast.packedGroup 3 0x7181ef801c60c3200718147801c60262007182ef818d200d300990034c148c00d300130034c0bd400d305250034c13dc00d302e90034c250400d304af0034c11ac00d3045f0034c1ff400d3061b01ca4019e0a42006781d28019e074600678240824aa001f00990007c148c001f00130007c0bd4001f05250007c13dc001f09410007c09cc001f02e90007c22c4001f05210007c12bc001f046b0007c117c001f024d0007c1f3c001f020d0007c0234001f03b30007c1ff4001f00a90007c186c0729000d84a0800360132000d80028003604e6000d80098003605ea000d845880036001a000f80078019e058a006780348019e00e6006783518019e0d9e006781bf8019e06ca0067813d812ea001f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd0038c004c00e301c70038c003c00e301cd0038c037400e302cf0038c026400e309410038c0b8400e305250038c148400e3046f0038c11b400e3024b0038c19bc00e3004f0038c1b8400e300670038c02cc00e300690038c01c400e704810495401c6039a0071828f801c60a460071806a801c60a4200718235801c606f6007181c9801c606c2) (ReplayFast.packedGroup 0 0x38c001400e3))))
def a7 : List (Nat × Nat) := [(2,0x3880fe0518260120019), (6,0x7101fc0a304c0104060019), (7,0x1c407f028c13e09804881f0082031), (17,0x388100078838414609002000c0032010), (37,0x38811e08e04001f00e1068028c13c09c03c0104040019), (51,0xe203c41de0ac05181f00f002c), (52,0xe203f81f80a304c02440f8028), (56,0x1c407f02bc14609c04c01fc082019), (61,0x388100078838415e0a304f02601200400180080032011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1df01aa400ee03a2003b80e680fba001b00e30006c059c0019001d815880076102a001d8458800760a46001d828f8007605ea001d8140800760fde001d8368800760dda001d80718007602ce001d816a8007605ca001d8006800760026001d83998007600ea001d81ae8007606c2001d81a6800760982001d809f8007603be03548009c0c3c002703130009c0c04002704c10009c04fc002701df01844003605aa000d81588003608be000d822e800360592000d83608003604ca000d80068004e0e660013803a8004e06ba001381b08004e0b9203588006c0c3c001b03130006c17240615000b83828002e0d9e000b836d8002e04a606e48002c22c4000b05250002c148c000b05210002c12bc000b04630002c2504000b00130002c0bd4000b00990002c0014001703490005c002c001b02f90006c13dc001b03390006c0734001b01c70006c0d14001b03470006c1204001b08e50006c262c001b02c50006c0a74001b04ed03514002e000a000b804c8002e0026000b817a8002e1282000b82928002e0a42000b841c8002e0016000d819c800360906000d823d800360b8a000d83458003613c6000d8312800361052000d8267800360462000d8198800361206000d83fc80cd2001700050005c0d24001700990005c004c001709410005c1484001708390005c0734001701c70005c0d14001703470005c1204001708e50005c01d40017006b0005c240c001706830198400160132000580098001605ea000582e1800160a4a00058291800160a3e000580028002e09ee000b80068002e078e000b806d8002e0076000b81c28002e0016001d80278007606da001d800e80156075200558051801560736005584f88015613ee005581598015606a600558344801560bae0055802f80156008a005580d281612009f00990027c148c009f00130027c0bd4009f05250027c0014009f04f70027c0034009f003b0027c0e14009f000b0027c2504009f02730027c22c4009f05210027c11c4009f046b0027c117c009f024d0027c1f3c009f020d0027c003c009f03a90027c1a8c009f06cf0027c1ff4009f00a30027c12ec009f04810027c0e6c009f04970027c1254009f0485023c400ee0a46003b828f800ee0132003b8009800ee05ea003b8292800ee000a003b827b800ee001a003b81e3800ee01b6003b8213800ee05d2003b84a0800ee1162003b82e1800ee0a42003b8257800ee08d6003b822f800ee08fa003b8454800ee0c36003b8147800ee0ffa003b81e1800ee076e003b82d4800ee02d2003b8086800ee06a6003b8217800ee0826003b8007800ee06da003b801d8013e1002004f802f8013e008a004f802a8013e00b6004f80638013e10e6004f839b8013e080e00c48007c09cc001f020d00464002e113e000b830a8002e0a32000b828a8002e0132000b82918002e0026000b817a8002e0a4a000b80028002e09ee000b80068002e0a96000b82858002e0a0e000b82828002e0a06000b84848002e0a26000b828b8002e0b36000b828f8002e078e000b806d8002e095e000b81e08002e0a4e000b81928002e1282000b84588002e001e000b81b68002e003a000b81d48002e0086000b81a98002e13ee000b81cd8002e0016004f82d480f12008705230021c104c0087005f0021c01140b41001d804c800760a46001d80098007605ea001d829280076000a001d827b80076001a001d81b6800760a3e001d81e38007601b6001d8213800761282001d8458800760b86001d82908007608de001d81258007613b2001d833780076045a001d802780076056a001d81dd800760736001d809880076085a001d820d800760086001d8244800760b52001d81a9800760826001d802f80076008a001d82eb800760ba6001d83cd80076003a006782ab8019e05ba006781dc8019e05d6076e8021c0264008705230021c004c008702f50021c1494008700050021c13dc0087000d0021c0db4008703c70021c0eec008701310021c147c008700db0021c2504008702730021c22c4008705210021c117c008707fd0021c0f14008704810021c010c00cf03530033c121c00cf02150033c25b400cf06cf0033c12e40dbd0043828f8010e084e004382e18010e0a46004382098010e00be004380228010e0ba6004383cd8010e031a05568007c0b24001f05230007c147c001f00990007c004c001f02f50007c1494001f00050007c13dc001f000d0007c0f1c001f00db0007c2504001f02730007c109c001f08b10007c1484001f04710007c11ac001f045f0007c2794001f020d0007c0ea4001f06a30007c1b3c001f008d0007c12ec001f02870007c1ff4001f04970007c1254001f03bb0007c1204001f00430007c11e4001f02e30007c1214001f061701cd400360132000d8291800360026000d817a800360a4a000d80028003609ee000d84a08003604e6000d81748003605c2000d8458800360a42000d82578003608d6000d822f80036001a000f806e8003e00ce000f80348003e072e000f823e8003e1152000f85038003e0c36000f81478003e0562000f83fe8003e07f6000f83078003e0c6a000f82d48003e001e00718086801c606ca007181bf801c60f720071802a801c600b609f88034c0b3c00d300990034c250400d305250034c148400d300a90034c02cc00d303b50034c0e9c00d3024b0034c1f3c009d006780068019e059e006780028019e0132006780098019e1282006784588019e0a4a006782908019e08de006782368019e039a006780e38019e001e006780428019e0496006780278019e0dc2006780388019e00ce006982d4801a6016600688042c004c010b01c70042c0734010b02cf0042c0264010b02e90042c0bd4010b09410042c1494010b04af0042c11ac010b00730042c01a4010b04890042c222c010b00830042c186c010b03b10042c029407450083844f8020e0c2a0083828c8020e0a2a008382888020e0a1a008384808020e014a03828039c0b3c00e700a90039c24b400e703b30039c12141115) (ReplayFast.packedGroup 3 0x55835b80156047e00558172801560de20055817181302009f04710027c11ac009f04670027c12cc08f1001d840a800760a42001d80028007608fe001d8458800760a4a001d829180076095e001d8231800760bf2001d81268007603f2001d8105800760b06001d836a800760c66001d823b8007608ce001d825d80076097e001d836180076048e001d810180076056a001d82498007611ba001d8498800760016001d800e8013e0d9e004f83758013e05ca004f80068013e0076004f81f98013e03b203fa8006c0b54001b02b10006c2054001b05230006c147c001b07ef0006c038c001b01670006c0034009f00130027c1ccc009f00750027c0d74009f03610027c0d34009f04c10027c04fc009f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x523002dc1fbc00b701b9002dc067400b700e9002dc039c00b70425002dc10ac00b700d5002dc148400b706f9002dc249400b709f5002dc234400b70891002dc011400b70185002dc17f400b70803002dc1cdc00b700c304c4401560a420055823f8015611620055828f8015608de00558235801560e660055839680156056200558159801560daa) (ReplayFast.packedGroup 0 0x2dc0b2400b7051f002dc205400b7))))
def a8 : List (Nat × Nat) := [(2,0xe203f8146098), (5,0x7f03f01f00f007083781b40d806a030014009c), (6,0x7101f00f0070834414609c04c8240112080036010406000e), (7,0x3f41e20e106c028c13e091), (9,0x17007c03c0146099048022410006c02800c0050010), (14,0xe203f81e00e1051827c120041), (29,0x1f00f005182040fe041), (33,0x2c0071014609801f00c005e02900f8074032012), (39,0x1f20d505e02e0146099), (42,0x1c40b804401f20f405e02b41460a004c82000e2050018008002200e), (45,0x3880fe07e03c01580a304f027012008003f81c4082030014808003a00e), (57,0x7882ec15c0a303e0104062029), (65,0x2b81580a80518104062028)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8780028021e08fe008781638021e0ba60087839b8021e025a008782078021e0576008780618021e007e0087804d8021e061e008781888021e062a008783e18021e030a008783fd8021e0caa008782d88021e09ce00878225815c200b7051f002dc205400b70523002dc1fbc00b700e7002dc03a400b7019d002dc023400b701b9002dc03b400b70425002dc10ac00b700d5002dc148400b70005002dc11fc00b70525002dc0ddc00b702ff002dc0df400b70067002dc013c00b70485002dc0da400b7014b002dc19440ca50033800e800ce0a3e0033840a800ce0a46003383f7800ce01ce00338074800ce033a00338046800ce02fe00338212800ce05920033802d800ce00be00338038800ce00c600328038c0d7400e303610038c0d8c00e301690038c05040c510033828f800ce084a0033800e800ce102a00338291800ce0fde003380bf800ce01ce00338074800ce033a00338046800ce05920033802d800ce00be00338002800ce0a4a00338290800ce00e2003380198021e049600868038c148c00e3051f0038c109400e308150038c1fbc00e3017f0038c0b2400e3005f0038c011400e300e90038c06e400e308910038c03ac00e3042b0038c035400e305210038c11fc00e305d30038c1cdc00e3012d0038c103c00e302bb0038c030c00e300bf0038c00fc00e3009b0038c0c3c00e3059301894017e06f6005f81be8017e02d2005f8426818a200b7001d002dc147c00b70815002dc148c00b707ef002dc039c00b700e9002dc067400b7008d002dc06e400b7005f002dc016c00e300750038c018c05fd005f82928017e0a42005f84fd8017e04960070802dc007400b7051f002dc205400b70523002dc1fbc00b700e7002dc03a400b7019d002dc023400b70525002dc148400b7005b002fc00cc00bf024b002fc021c13e90033815a800ce0a3e0033840a800ce0a46003383f7800ce01ce00338074800ce033a00338046800ce037200338215800ce01aa00338163800ce00be00338448800ce008a00338043800ce006600a381f68028e065200a381878028e07e200a3832c8028e0fca00a380108028e0bfa00a383fd815aa00b7001d002dc147c00b70815002dc148c00b707ef002dc039c00b700e9002dc067400b7008d002dc06e400b700f3002dc03ac00b70425002dc10ac00b700d5002dc148400b70005002dc11fc00b702c7002dc016c014708910051c0114014705d30051c1cdc0147012d0051c103c014702bb0051c030c014700bf0051c00fc0147009b0051c0c3c014703110051c0c54014707f30051c0614014707fb0051c1954014704e70051c16c40147044b02de4026e008a009b80738026e113e009b82318026e08c2009b822f8026e08ba009b83f28026e0132009b80428026e0a62009b83fd8026e0a06009b84408026e0a0a009b828b8026e0a0e009b82898026e0a1e050a804cc038c013300e7004cc25fc01330011004cc0ae401330731004cc0ac40e31005b828f8016e102a005b82918016e0fde005b80738016e01d2005b80ce8016e011a005b80dc8016e0a42005b80028016e08fe005b82928016e06ee005b80338016e00b6009982428013a011b05230046c10ac011b051f0046c0354011b04af0046c118c011b04610046c117c011b045d0046c0fdc011b032f0046c1474011b03170046c0d94011b037f0046c0ff4011b05290046c01d4011b00450046c17f4011b07fb0046c2104011b06590046c1f94011b059b0046c2474011b05170046c0104011b05130046c1cdc011b050f0046c0084011b050b0046c14c4011b05070046c14140a05008782918021e008a008781648021e0a3e0087840a8021e0fde008780738021e0856008782928021e0dfa008784f68021e10aa008780148021e004a008783f2827ca006705210019c147c006708150019c148c006707ef0019c03a4006705250019c06e4006705e30019c0114006708910019c0ad40067019d0019c03cc006700eb0019c039c006704250019c10ac006700d50019c12bc0067046f0019c11b4006702cd0019c1834006702e70019c1674006705270019c00cc010f02f70043c0c54010f01850043c17f4010f08030043c139c010f091d0043c159c010f040b0043c26fc010f040303b4400ce095e0033828f800ce0a460033806a800ce102a003383f7800ce0372003382ce800ce0a4e00338022800ce01d200338448800ce033a00338075800ce01ce00338212800ce085600338163800ce004a00338010800ce0fca00338042800ce030a003382fe800ce1006003383c2800ce123a00338392800ce006609be8042c118c010b04610042c117c010b045d0042c224c010b032d0042c2104010b05310042c166c010b05030042c145c010b05050042c144c010b05070042c143c0a1500718164801c6102a0071828f801c60a460071806a801c60a4200718002801c608fe00718292801c6107200718257801c6095a00718255801c60952007181ae801c613f6007181a5801c606c6007182a0801c606be00718467801c6030a007183e1801c60a0a00718293801c60df2007182d8801c60a0e00718242801c60a1600718027801c60a1e00718289801c60a2e007182cd801c60a720071849f801c60a760071827e801c60a5a0071844e801c608b607ea8034c227c00d3051b0034c166c00d305430034c210400d307fb04494019e0a46006782158019e0a3e0067806a8019e113e0067828d8019e1072006782808019e095e006782548019e06ee006782a38019e06f2006781be8019e0f86006782838019e0a4e006780c28019e0bfa006784018019e0a16006782878019e0a260067828b8019e0b360067843a8019e0a860067829c8019e02de0067849f8195200bf0523002fc10ac00bf051f002fc035400bf089f002fc20e400bf0501002fc11bc00bf046d002fc151c00bf037d002fc27d400bf0507002fc061400bf05fd002fc200c00bf060d002fc142c00bf02e7002fc143c00bf0655002fc144c00bf016f002fc22040a2d) (ReplayFast.packedGroup 4 0x54c147c015308150054c148c015307ef0054c06e40153019d0054c0354015305250054c1484015308390054c0b1c015304af0054c12b4015304ab0054c12a40153035d0054c0bec015303630054c15040153035f0054c0d34015307c30054c0614015305050054c149c015305b10054c141c0153050b0054c143c015305130054c145c0153059b0054c14e40153093f0054c14ec015309c30054c14b40153034f0054c198c015308550054c089406a100a5801980296003a00a5828f80296102a00a58291802960fde00a580738029601d200a580ce80296011a00a580dc80296085600a5844f8029600b600a5844880296010e00a5805180296118e00a5818a802960a0600a582fe802960ff600a5828280296110200a58283802960a2e00a58285802960a26050e8051c148c014700450051c147c014704250051c10ac014700d50051c1494014705210051c227c014704630051c11840147045f0051c1174014706590051c1f94014700210051c00a4014700850051c17f4014707fb0051c2204014705170051c144c0147050f0051c142c014709070051c141c0147090f0051c092c014708cf0051c0894014705050051c2444014705030051c1e3c0147040d02984021e0a46008780228021e0a3e0087840a8021e0fde008780748021e0372008784488021e033a008780798021e01ce0087800e8021e08560087806a8021e0a42))
def a9 : List (Nat × Nat) := [(25,0xe203f81f80f0070828c1380900400104060029), (45,0x7101fc0fc07c83c014609e04e0240100041018008003c01d), (47,0xbc03f01f00f0054028c13c08003f80e006e01e), (51,0x1c40bf05f02380fe07e03c01a80a304f027010007f020808003c01d), (52,0x1abc2380fc06b035014605601d808003e01d), (56,0xbc03f01f00f0051827010007f01c00dc05201c), (66,0x1f80a303e002800c004), (67,0x7101fc0fc078038414609004001fc082030010007c03a00e), (70,0x1c40be04782380fe07e028c13c09c04802000fc041), (76,0x14107082e013209601e00ec06002000e804401c00b), (77,0x5041f80e105c028c13209602d015807803b018008003e01d009004401c006), (81,0x38817c08f04701fc0fc078028c13808002b010405002000f807402200f), (82,0x3880fe07e03e41e00e1051827012008002080c004001d), (84,0x1c407f03f01e00a304e024010007f02080c005001c)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3130050c140c014301690050c1414014309870050c141c0143050b0050c143c014305130050c145c014308810050c10640143077f03ed400d6014200358291800d6003a00358019800d605e600358290800d6000a0035823f800d60a4a00358244800d608d600358238800d60b7600358052800d6015200358022800d60a3e0035840a800d60fde00358074800d6037200358448800d602fe003580b3800d601da00358073800d6084a00358215800d601aa00358163800d6095a00358255800d608de00358236800d60cb2003583f2800d601ba0035815a800d6004200358014800d601720035806b800d6049600358467800d60c1a00358063800d609ca00358228800d60196003580c4800d60f0a0035833f800d60fe200358392800d605660035801a8038601c200e581d080396044a038e8070c11bc01c3046d0070c183401c302e70070c0b1c01c308c10070c1ce401c305e90070c089401c304470070c1db401c3032102b1403760a3e00dd840a803760a4600dd83f78037601ce00dd802280376085600dd83f28037601d200dd806a803760cb200dd80dc80376112200dd80bf80376084a00dd82908037608fe00dd816380376095e00dd82318037608c200dd822f8037608ba00dd82e9803760e6e00dd809680376081e00dd815d80376018600dd804c803760a6200dd8281803760a0a00dd8283803760a1600dd8287803760a2600dd828b803760b3600dd845080376108200dd82d7803760a5605288050c148c0143001d0050c00cc014302f30050c1484014300050050c11fc014305250050c12240143046b0050c11c4014305bb0050c0294014300a90050c01140143051f0050c2054014307ef0050c03a4014301b90050c22440143017f0050c039c014302e10050c10940143042b0050c0354014302c90050c028401bb030f006ec0c4401bb02f7006ec0c4c01bb0169006ec050401bb088f006ec261c01bb063b006ec108c01bb043b006ec1fc401bb07db006ec15940b4d00a1829180286003a00a180198028605e600a1829080286000a00a1823f802860a4a00a182448028608d600a18238802860b7600a1805280286015200a18022802860a3e00a1840a802860fde00a180748028601ce00a182158028601aa00a182578028608c600a182308028608be00a1822e802860cb200a183f280286014200dd81f680376065200dd8293803760a5e00dd8420803760b3600dd828b803760a2600dd8287803760a1600dd8283803760a0a00dd8281803760a6200dd801080376013200dd815d81cda0143051f0050c2054014305230050c1fbc014300e70050c0074014300330050c0bcc014305210050c00140143047f0050c1494014304890050c11ac014304710050c16ec014300a50050c02a4014300450050c10ac014307e50050c03a4014300d50050c1964014302c90050c06e4014308910050c05fc014301670050c1094014302c70050c12b4014304ab0050c11bc0143046d0050c028401bb02b5006ec008401bb0029006ec02e401bb00d7006ec092c01bb060d006ec031c01bb04e5006ec114401bb0785006ec1c9401bb02b3006ec00d4118100d781638035e076200d781d78035e064600d780b4816ba018f046f0063c11b4018f04630063c1184018f045f0063c1174018f00c7006bc141c01af0505006bc140c01af0531006bc0c8c01af032b006bc183401af0169006bc0b9c0ec100c7844f8031e0c2a00c7828c8031e0a2a00c782888031e095e00c782378031e08da00c782858031e0aa200c782878031e0c1a00c782898031e05ce00c7828b8031e0b3a00c783b08031e0b3600c780b48031e108200c78295814a201730523005cc14840173051f005cc062c0173058f0403402860a3e00a1840a802860a4600a183f78028601ce00a1802280286085600a183f28028601d200a1806a802860cb200a1816480286037200a184488028602fe00a18075802860a4200a1823f802860a4a00a182448028608d600a18238802860b7600a1805280286084a00a1844f802860c2a00a1828c802860a2a00a18288802860a1a00a181638028608c600a182308028608be00a1822e802860ba600a1839b80286025a00a1820780286057600a1806180286017e00a1804c802860b2600a182988028607ea00a18281802860f0a00a18050802e60a0a00b983f8802e60e4a00b982a7802e607aa00b98159815f20153051f0054c2054015305230054c1fbc015301b90054c05fc015301670054c03b4015300e70054c10940153042b0054c0354015305250054c20e4015305010054c12bc015304ad0054c12ac015304a90054c0ddc015302ff0054c151c015303790054c0c740153037b0054c141c015305270054c05a4015307810054c142c0153050f0054c144c015305170054c166c015305390054c24fc015307610054c19a4015305ef0054c032c015300cd0054c062c0153052d0054c19fc0153053b0054c04ec015306870054c19ec0153073b0054c16dc0153043b0054c10fc0153056903b640296116200a58292802960a4200a582578029608c600a5815280296096200a584c580296108a00a5814e8124a0067001d0019c2054006705210019c00140067047f0019c22c4006705250019c12bc006704630019c021c006700330052c121c014b04650052c220c014b02130052c18cc014b01fb0052c028c014b04930052c09ec014b04b30052c1c14014b06d90052c1b6c014b025f036f4028e090e00a381008028e04ee07108043c021c014703f30051c075407f9008780e88021e038e03f08019c00740067051f0019c1094006705230019c10ac006708150019c0354006707ef0019c039c006700e90019c0674006701b90019c0234006700330043c02a4010f00ad0043c0294010f00b30043c2244010f00870051c028c0173030f005cc0c4c01730315005cc061412e100b3828f802ce084a00b38291802ce085600b3806a802ce06ee00b381bd802ce06fa00b380c2825c2015b00750056c018c05fd) (ReplayFast.packedGroup 4 0x1d828f80076102a001d8291800760fde001d80748007601ce001d800e800d608560035806a800d60a4200358002800d608fe00358257800d608c600358230800d608be0035822e800d601420035801a8031e07ee00c781978031e0a3a00c7818b8031e06ca00c781bf8031e0a5200c780228031e108200c7832c8031e0fca00c782cd8031e0a2e00c782898031e0a1e00c782858031e0a0e00c782828031e0a0600c782988031e004200c7804c8031e057607368050c02b4014302fb0050c01ac06950035828f800d6102a00358291800d60fde003580dc800d602fe00358074800d60a4200358002800d608fe00358019800d60a4a00358244800d608d600358238800d60b7600358052800d6003a00358212800d601aa0035844f800d6107200358257800d6095a00358255800d609520035801a8028606ba00a181a5802860a8200a181af8028606c200a18448802860a0a00a182938028602d200a183c0802860a0e00a184c3802860a1600a18287802860a2600a1828b802860b3600a18440802860a7200a1822b80286127e00a18343802860cd200a18296814ea006b051f001ac2054006b0523001ac1fbc006b01b9001ac05fc006b00e9001ac039c006b0521001ac0014006b047f001ac00cc006b0525001ac1224006b046b001ac11c4006b05bb001ac0294006b02f3001ac0074006b0425001ac0354006b089f001ac02a4006b0891001ac00d40143030f0050c231c0143))
def a10 : List (Nat × Nat) := [(14,0x3880fe078038414609c0480200082030), (25,0x1c407f03f01e00e10518240082030), (67,0x1fc0fc078028c102041), (80,0x14609e04e0240082021), (81,0x1c20db05d828013a094), (82,0x7101fa0f907083501700a3), (84,0x7101fc0f8078028c13c09004001fc0f8041018008003c01d), (86,0x14609e048010404201d), (89,0x7102820fe07e03e01e00a304f01fc08201e), (92,0x38817e08f02000fe05b01f008003e00f), (107,0xbc04701f00ae051827010007f02d015807803801b80b804001d00d002800c004), (110,0xe203e01c20a304f027013208003f810406002000f807402200e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf183b0803c60cd200f180c5803c60a5a00f1848e803c60a7600f1822b81a1a008f01b90023c0674008f017f0023c03a4008f00e70023c148c008f042b0023c147c008f00d50023c0014008f05210023c011c01e308430078c02cc01e300450078c038401e307fb0078c17f401e30831042d4011e0a460047828f8011e0956004781768011e0af2004780628011e008e00f1816c803c607d200f18449803c607f200f1834c803c6108200f1848e803c6020a00f1822b820fa0003001d0000c147c000304250000c148c0003042b0000c2054000300d50000c1484000300050000c11fc000308b10000c1494000304af0000c118c000300010078c0b1401e300a10078c1f1c01e3024d0078c07e401e308430078c237401e3004f0078c0bb401e304930078c217401e3035b0078c01f405f50001828f80006102a00018291800060fde000180dc80006033a0001809c8000601d20001800e8000608560001806a800060a42000180028000608fe0001829280006113e0001841c80006095e000182388000608d600018000803c606b600f181ae803c605f600f182a0803c606be00f1807e803c60a0a00f18293803c60a0e00f18285803c60a1e00f18289803c60a2e00f182cd803c6108200f18013803c6112600f18244803c60b7600f1802d803c6069600f18448803c6025600f183c9803c60eb600f1821c803c6110200f1834c803c6018608068013c166c004f05230013c147c004f089f0013c0614004f08c30013c237c004f069d0440400060a3e0001840a800060a46000183f7800060372000180748000601ce0001800e80006084a000182158000601aa0001829080006000a0001823f800060a4a000182388000608d6000180008009e0912002782dd8009e112a0027815c8009e00b6002783628009e004e00f18186803c6061e00f18188803c605ee00f1817f803c610d200f182fa803c6025600f1834d803c6112200f18022803c60bc600f18061803c6007e00f18315803c60e7e00f182b3803c60e4a00f180a9803c6081207688013c1484004f00050013c11fc004f05250013c1224004f046b0013c11c4004f05bb0013c016c004f08950013c0ae4004f04b10013c147c004f08150013c148c004f07ef0013c06e4004f00e90013c039c004f00e50013c009c06ed00e5829180396085600e584bf803960a3e00e582128039601aa00e5829080396058e00e5844880396008a00e583f8803960e4a00e583c7803960cb200e583f280396056600e5802a8039610d200e582fa80396025600e5834d80396081e00e58061803960ad600e582288130a00ab03d1002ac15f4073d002782918009e08560027828f8009e102a002783f78009e01ce002784bf8009e02ce002780718009e084a0027806a8009e0a42002780028009e08fe002782928009e113e0027830a8009e0a320027828a8009e0a22002782868009e0a120027841c8009e0a02002782578009e08c6002782308009e08be0027822e8009e06ea002782a38009e0a92002781bc8009e063a0027807e8009e0a0e002782818009e0a4e002782858009e0a1e002782898009e0a2e002782cd8009e11c2002781b38009e00aa002780728009e0a6200278013803c6080600f181b5803c60e3e00f18125803c6119e00f18112803c6002e03688072c005401cb00090072c1e6401cb02b104c9401560e5a0055802a80396002e0368802dc149400b70521002dc12bc00b70463002dc093400b708dd002dc21e409250001828f80006102a00018291800060fde000180dc80006033a000180748000601ce0001800e8000608560001806a800060a42000180008016e00b600e580228039601c200e582fe803960ff600e584188216a01c305230070c148401c3051f0070c0fa401c308690070c218c01c300c3034c400060a3e0001840a800060a46000183f7800060372000180ce8000601ce0001800e8000608560001806a80006000a000184218000605da0001806280006008e0001800080c52018b05230062c0f94018b0699046d40006000a000184218000605da000182908000603f20001828f80006102a00018291800060fde000180dc80006033a000180788000601c60001807380006084a000182158000601aa0001823f800061162000182e18000608da000180238000607d20001807e80006000200c5800180316000e00c581ca80316102200c581e680316001200c5804280316080e00c5820280312001300150004c00240f31000780788001e01c6000780088001e010a0007800380386002a071e8008c147c002304250008c148c002300d50008c170c002300810008c10140189000382158000e12fe000380088000e0572000383cc8000e056206d68000c0014000308430000c0bb4000300470000c1484000301f90000c11fc0003000100014011e0a460047828f8011e058e004780c28011e0bfa0047832a8011e0f86004784018011e0b62004780a78011e018e0047808d8011e09ea0047834e8011e0cba00478208815c20007046d0001c0fa4000703950001c03f4000706790001c20440007072d0001c0f34000700150001c0044000700030042400060a460001828f80006058e0001801980006030a000182fe800060caa000183e1800061006000180638000609e60001808d8000609ea0001834e80006000e000180008011e0cba004782088011e008e056a8063c227c018f04a90063c1514018f08ff0063c20ec127d003381f4800ce09e60033807e800ce000e00338000800ce0e5a0033800880212003b0815000ec1484003b0005000ec11fc003b0525000ec0074006702cf0019c24c4006709250019c214c006704850019c21540067004f0052400760a42001d80028007608fe001d82928007608e2001d8235800760066001d8244800760b76001d805280076006a001d800e8031e007600c781f98031e03b203fa801ac1484006b047f001ac22c4006b0525001ac12bc006b0463001ac1194006b0213001ac18cc006b00a3001ac07ec0925) (ReplayFast.packedGroup 3 0x5250083c0934020f051f0083c2054020f05230083c1fbc020f01b90083c05fc020f01390083c1094020f042b0083c0354020f047f0083c22c4020f089f0083c12bc020f00f10083c03f4020f06990083c038c020f00f30083c166c020f08a10083c21d4020f08410083c14a4020f01190083c14ac020f010503ac4038e01c6010780738041e0e5a010783cc8041e056a010781588041e0dc60107836b8041e057e0107815c81c9201e705170079c144c01e7050f0079c142c01e702b30079c006401e700170079c244c01e7057d0488403c6095600f182bc803c605b200f18176803c60a4600f1828f803c6113e00f18256803c6095200f182a2803c607ce00f1841d803c60f0200f18063803c611fe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x107816c8041e05da0107828f8041e102a010782918041e0fde010780dc8041e01ce010782158041e01aa010782578041e020e010d81f28043607da010d834c804360a4e010d8297804361082010d82cd80436123a010d8079804360232010d820c81c82020f04ab0083c0014020f08430083c15e4020f049b0083c0bb4020f05210083c07e4020f) (ReplayFast.packedGroup 0 0x10782558041e000a010784218041e0af2))))
def a11 : List (Nat × Nat) := [(0,0x7101fc0f9078028c13809004001fc082030), (1,0x8e03601800b804c82580a004101f00ec070030010007402200b), (3,0x7102820fc05181f00ec05002080c005202000e804401e00a), (4,0x60014009204101f00f00700300100074022005), (8,0x71026c07602080a401e007), (14,0x7101fc0f0070828c120041), (19,0x75635787102fc17c07f038014608003f81f40e206102800f8078020), (25,0x8803f01c00a303e01c4060029010007402200e), (26,0x3880e106a028c13a099), (35,0x38814107f03f01f00f0070028c13808003f810404001d), (42,0x3f41c00a3046018009802c), (45,0x7101fa0f906a02e014609f), (98,0xe205f82f80fc078038014608003f81d80e003e), (99,0x38014607f03881bc0c8060), (112,0x7102fc11e08e03f01c00a304f02000fe07c01f008003e01d), (113,0x5041bc0d806002f817009f04c82580a004101f00f0070030010007402200c), (114,0xe205f823c11c07e838014609c04001fc08202000f8074028011), (120,0x38817e0bc03f81f00f7070028c10007f038818007c038), (121,0xd5c0fd051807402200d), (131,0x7101fc0fd07c03c01c00a304f82000fe041018008003a011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2dd00d3c0f64034f03a700d3c078c0e1d006b8291801ae0856006b828f801ae01aa006b81b2801ae00d6086680d2c01f4034b051f00d2c2054034b052300d2c1fbc034b019d00d2c039c034b042b00d2c1484034b000500d2c11fc034b08b100d2c1494034b00a900d2c01ac034b015700d2c1224034b004f002d4055e0a42015784588055e000a015780548055e06ca015780fc8055e0a4a015781268055e095e015781fb8055e0a3a015782948055e10820157803e8055e0a3e0157840a8055e0a46015783f78055e033a0157809c8055e01ce015782128055e08560157806a8055e08fe015782e18055e07fa0157808d8055e0f26015783be8055e0c860157816f8055e123a015780718055e0cbe0157822d8187a00d703650035c148400d700050035c11fc00d705250035c148c00d7069b0035c17f400d702b90035c225407f90001800e80006000a00018458800060a4200018000801ae0152006b80ab801ae0346006b8186801ae00d6037480d1c01bc0347007d017f4055e0a42015784588055e000a015780008055e0152015782928055e090e015784418055e05d60157828f8055e102a015782918055e0fde015780dc8055e02fe015780748055e003a015782128055e01aa015782578055e02ae01a380b08068e02fa01a380d18069607da01a581f78069606ee01a582938069610da01a58448806960a5e01a58082806961082091c80d1c147c0347052300d1c03540347081500d1c1fbc034700e900d1c06e40347052100d1c22c40347000500d1c0004034700a900d1c055c0347042500d1c00740347017f00d1c14940347048700d1c220c034702eb00d1c05840347017d00d1c04e40347047f00d1c06340347089100d1c04ac0347019b00d1c06540347059b00d1c24740347051700d1c144c0347050f00d1c142c0347050700d1c14140347050300d1c231c034700fd00d1c1e4c0347043903ad4066e089e019b82288130a032b084100cac12bc032b052700cac14a4032b014d02954063608da018d82358063606f6018d8318806360c76018d81b78063605c6018d84268063603be06fa80bec148c02fb052100bec147c02fb069900bec030c02fb016900bec201c06f501658290805961162016580028059601520165829280596090e016584418059605d6016580dc80596033a01658074805960a4601658215805960a3e0165806a80596113e016582378059608d60165825e8059601660165808380596091a016582478059605ae016584488059602560165848280596110201658420805961126016580c2805960c82016582f0805960296016583c48059605ca01658489805960746016580f181ada02c3052300b0c147c02c3089f00b0c12b402c304ab00b0c12a402c3054500b0c0f9402c303e700b0c20ec02c3016900b0c1e0402c3068700b0c031c02c308ff00b0c19a402c3052d029d4055e0a42015784588055e000a015780008055e0152015782928055e090e015784418055e05d6015782328055e0a3e0157840a8055e0a46015783f78055e0372015780ce8055e01d20157800e8055e08560157806a8055e08fe015781638055e112a0157803a8055e020e0157846d8055e02ae0161807e8058606220161817b80586062a0161817f80586030a01618461805860f86016183f5805861122016182d8815c202af051f00abc205402af052300abc1fbc02af019d00abc06e402af08db00abc0bbc02af016700abc04e402af00e900abc035402af052100abc001402af047f00abc22c402af02c700abc058402af044f00abc0bb402af00c300abc05bc02af016d00abc170402af02e300abc1ce402af014f00abc06ac02af015700b2c1e4c02cb075b00b2c134c02cb043900b2c104402cb091d00b2c15c402cb084100b2c1f0c11250161828f80586102a01618291805860fde016180dc80586033a0161809c8058601d20161806a8058611de016180ab80586112201618095805860faa016183c9805860eb601618449805860872016184208247202af015100abc053c02af052300abc10ac02af051f00abc035402af02c700abc0df402af037900abc0c7402af018500abc230c02af07c300abc1a740ae1010782918041e08560107828f8041e01aa010782908041e0d32010782ff8041e01860107840380df20153047f0054c07e40b0500758291801d60a3e0075844f801d6095a00758255801d60952007582a2801d607ca007581f4801d61076007580c2801d60f86007583f5801d60b620075847f801d60a5a053a8000c007400030001003ac02a400eb0079003ac01d40619000180008041e0a3e0107840a8041e0a46010783f78041e0372010780bf8041e02ce0107800e8041e084a0107806a8041e1072010782578041e095a010782558041e0952010781ad8041e06ba0107817d8041e0a82010781af8041e06c20107807e8041e0a0a010782938041e02d2010783c08041e0a0e010782858041e0a1e010782898041e0a2e010782cd8041e0a720107849f8041e09aa010783348041e027601078296814ea015300010054c147c015308150054c148c015307ef0054c06e40153017f0054c03a4015300e70054c0074015304250054c10ac015300d50054c12bc015300470054c0bcc015301070054c1b14015300a900abc011402af010d00abc039402af084900abc0c3402af031100abc0c4c02af011100abc21c402af012b00abc149c02af030f00a6c05a4029b04a900a6c1e04029b053900a6c24fc0bdd010d829180436008a010d829080436000a010d823f804361162010d828f804360572010d820c804360c66010d815d80436100e010d84348216a020f051f0083c2054020f05230083c1fbc020f01b90083c05fc020f001d0083c0354020f00050083c227c020f04ab0083c210c020f02ed0083c15e4020f01070086c0c34021b030f0086c231c021b03130086c1a64021b05030086c1414021b05070086c142c021b050f0086c144c021b05170086c21d4021b01050086c115c107d) (ReplayFast.packedGroup 3 0x1a782578069e07ee01a7828e8069e0a5201a784208069e01fa01a7803e8069e0a3e01a7840a8069e0a4601a783f78069e033a01a780748069e01ce01a782158069e0a4201a780028069e08fe01a782928069e08de01a782358069e034a01a781bf8069e00d601a782438069e08ca01a784418069e112a01a781758069e07fa01a782ff8069e034e01a9848e806a60ffe01a98172806a6029601a980a4806a6074e01a981ec806a603c606b680d3c1484034f000500d3c1494034f048700d3c220c034f02eb00d3c1194034f051f00d3c2054034f052300d3c1fbc034f019d00d3c04e4034f00ed00d3c03a4034f042b00d3c0354034f012900d3c2234034f077d00d3c1e1c034f02bf00d3c1944034f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f700d4c14740353052900d4c21040353059b00d4c01f40353051f00d4c20540353052300d4c1fbc0353019d00d4c039c0353042500d4c10ac035300d500d4c14840353000500d4c11fc035308b100d4c1494035304ab00d4c0934035301f900d4c210c035300a900d4c15e40353049b00d4c0d94035300e300d4c03cc035303fd00d4c17f402ad) (ReplayFast.packedGroup 0 0xd4c12bc0353))))
def a12 : List (Nat × Nat) := [(0,0x1c407f03c014609004001fc082030), (53,0x38817c08f04701fc0f9051827813808003f0184082020), (58,0xe205f82f80fc078038014608003f81d00c003e), (84,0xd805b827c13a099), (131,0x38817e0be04781f80a304f02000fe074030816c082020), (134,0x1c408f03f81c00a305002780fe03e010007c03a015), (166,0xeac6ed0bf05e01fc0a304001fc0f207102f00f8070037), (171,0x1c407f03f014609f04001f80c205a0280104060011), (176,0x38817e0bc03f81f00f0070028c10007f03a018007c038), (178,0x38814107f03f01f00f0051827410007f0388184082020), (190,0xe205f823c0f8051827810007f030816c07c020), (198,0x5e01f00f005c028c13c09904001fc0e807103080e006e01e), (202,0xdda17e0bc03f81f00a304001fc0e407102f00f8070037), (205,0x2fc08003f81cc0bc03e), (209,0x14609e0480184082021), (210,0xe203f81f20a304f82000fc0610280104060011), (211,0x7101fc0f905182000fc0710308104060011), (212,0xe203f81f00a304f82000fc0610280104060011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6330048c1b54012306c30048c12fc012302b90048c0ac4012302b50048c0afc012300910102c07d4040b02d50102c0834040b03070102c0814042b0053039940836055604cc8102c0d4c040b09b900ea407d60da201f5814081b3a03df098300f7c1d8403df015301d4407560fe201d5839280756077201d5815980756002e01d582be80e6a012305210048c0014012301f90048c14940123024d0048c082c012300010048c0744012304ab0048c210c012305790048c126c012304bf0048c0afc0123047f0048c22c4012306330048c0ae4012306c30048c0b64012304910048c1234012306d50048c0bb4012305230048c147c012300db0048c0b1c0123000b0048c024403ab030f00eac0c4403ab02f700eac0bec03ab031300eac0c5403ab042900eac114c03ab018500eac07bc03ab01d900eac05d403ab019100eac1e0403ab068700eac200c03ab07eb02b840246116200918002802460002009180e880246095600918421802460af2009182488024604160091824680246093600918005802460a42009180fc802460a4a0091812680246097e0091815f802460d860091815a8024608fe0091836a802460562009183198024605720091816c8024605da009182fc802460a460091828f8024601b6009182e180246058e009182358024603ea009180ea802460862009180c280246040a009181ae8024606be009181b08024603e2009182148024608a6009180d680246037e009180e0802460ab200918343802460c82009183f5802460e6200918038802460f020091804880836080205728102c148c040b01850102c10c4040b05210102c0014040b01f90102c1494040b024d0102c082c040b00010102c0744040b04ab0102c210c040b05790102c126c040b04bf0102c0afc040b06c30102c0ad4040b08b10102c11fc040b06d50102c0ac4040b06330102c0ae4040b02d90102c0bb4040b051f0102c036c040b089f0102c0764040b00530102c0644040b01af0102c1ccc040b08030102c13ec040b02d50102c2204040b090d0102c07a4040b06d10102c2624040b02dd0102c212c07dd01d9829180766086201d98458807660a4a01d9844f8076608c201d9822f8076608ba01d983fb807660e4601d983f880766110201d9816e80766122601d9825b8076604c201d98135807660e1a01d983d981b0203ab08b100eac148c03ab051f00eac12b403ab04ab00eac12a403ab03f100eac0d8c03ab03f900eac224c03ab01d900eac10bc03ab01d50102c10a4040b08410102c0624040b01750102c2474040b07810102c115c040b09190102c1a1c0a7901f58458807d6000a01f58000807d603a201f58255807d6108601f582bc807d6092201f58105807d6091a01f5824d807d6001601f58290807d603f201f58292807d6049a01f5825f807d6057e01f58361807d6056a01f5823f807d60daa01f58158807d60c6601f5815c807d605da01f582fc807d60a4601f5828f807d601b601f582e1807d6058e01f58235807d6086e01f580c5807d603b201f58218807d603de01f581ae807d606c201f58214807d608a601f580f8807d6035a01f580df807d6038201f582ac807d60e6201f58038807d60f0201f58343807d60c8201f583f5807d6012201f58200815ca03e3076100f8c13ec03e3015300f8c0d6403e301e901a8407be031601ef83eb807be0b2e01ef80d7807be08a601ef845780fba03b3052300ecc147c03b300db00ecc22c403b304ad00ecc12ac03b304a900ecc0fc403b3036300ecc0fe403b3089300ecc10bc03b3042900ecc075403b300d100ecc05d403b301af00ecc139c03b3078100ecc16c403b3076100ecc112c03b3053d048c4075608c601d582308075608be01d5822e807560e4601d583f8807560e4a01d5816e8075607ae01d5815980756002e01d5825b80756074a01d58135813a203a3001d00e8c069c03a3030700e8c0db403a300a500e8c0f1403a301cd00e8c0d4c03a30061000a407360a4201cd823f807360a4a01cd824380736009e0034800ac148c002b0185000ac227c002b0615000ac1464002b0515000ac152c002b050b000ac141c002b0505000ac140c002b0909000ac144c002b0517000ac0db4002b03c1000ac0c94002b051f000ac036c002b0353000ac0114002b0697000ac0054039b05db0440402960a4200a5823f802960a4a00a582388029608d600a58244802960b7600a4800ac04b4002b0523000ac062c002b0045000ac10bc002b051f000ac036c002b0521000ac0b1c002b0463000ac1184002b045f000ac1174002b06a1000ac1964002b0807000ac174c002b00c3000ac0084002b0835000ac00540b1501a782908069e08fe01a782928069e090601a782e28069e043601a781568093a003b0521000ec11fc003b08b1000ec1494003b04af000ec118c003b05f9000ec0934003b01f9000ec082c003b08dd000ec013c003b0493000ec12ec003b0203025f400060a42000180028000608fe000182928000608de000182358000608c20001822e80006102a0001800e8000600fa000180008069e059e01a784988069e124a01a784298069e090a01a7842a8069e0baa01a7835a8069e096201a7814a8069e1106060a803ec24ec00fb03eb003ec074407c90001800e800060a3e0001821280006102a000182918000601aa0001829080006000a0001823f800060a4a00018257800060fde000180738000601d2000180bf80006033a00018000801f607ee007d828e801f607d6007d81f9801f6062e007d8294801f600fa01a7807e8069e108201a780d38073607f601cd80d48073606fe01cd80e380736090e01cd84418073605d601cd831880736079e01cd825a807360e9601cd83a680736018601cd80b580736020a01cd848e80736024a04dc80e3c0dfc038f04af00e3c0fdc038f051d00e3c14a4038f084100e3c166c038f031700e3c01f4038f052300e3c10ac038f051f00e3c0354038f008d00e3c0d94038f00f300e3c219c038f004500e3c04440e5d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1c1010fc1f0c043f021d010fc10a4043f0453010fc18a4043f0687010fc1fac043f0559010fc0b8c043f0141010fc1bec043f039102b94087606f6021d81068087600520736810bc227c042f04c3010bc13ec042f0215010bc20dc042f0371010bc098406e5021584898085604c2090c8106c0e8c041b077301d84082e0b8a020b82928082e0a46020b828f8082e07e2020b81fc8082e074a020b838d8082e0ee6020b81ca8082e0b9603b28102c12b4040b04710102c11bc040b04610102c1e94040b07a7012440056002a03c48048c0014012300010048c0744012305210048c11fc012308b10048c1494012304ab0048c17e40123024d0048c07e4012308430048c082c012305790048c126c0123) (ReplayFast.packedGroup 2 0x20d82e2808360a3e020d844f808360a36020d810b8083602d2020d80b78083606f6020d81d18083607aa020d81068087e0a86021f83b98087e04c2021f833382432042f0523010bc0614042f05c5010bc147c042f00db010bc170c042f02c7010bc11b4042f046b010bc085c043f01b1010fc06fc043f))))
def a13 : List (Nat × Nat) := [(0,0x3880fe078028c120041), (10,0x7101f80c0051827813808003f8100040011), (14,0x3880f9070828c13e099), (62,0x1fc0f0070028c102041), (72,0xe203f81e00e1051827c13809004001fc060020), (82,0x3880fd07c8384146099), (211,0x3880f90708304132040), (227,0x1c40be04782380fe051827813809004001f80c2041), (230,0x3880f9070828c13a099), (232,0x1c407c838414609904802000fe040), (234,0x4701fa0c0051810007802000e8068028011), (236,0x1c408e03841bc0c1051824011e08903e81680ac0400100074034014), (247,0xbf030017c0a304f82000fe07a03b01c408003e), (248,0xbf028c13e09c04782000fe07a03b01c407c01c), (250,0x1fa0e106f03601a00a0), (258,0xfe07e036817c0bc05d828c13c09c), (261,0x1c407e03e01e00e106082e014608003f81f008002c), (262,0x7101f00e106b03501a20c105c028c13c08804001fc0fa07102a013008003c01800b004001a00b0050022004), (266,0x6ae070834409c04c), (270,0x8f03e01c20c105f02e014609e03c010007c02c010006802c011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b82548022e08e2008b82358022e08c6008b804580246090e009182328024611060091810980246006a0091805480246103a009180518024605d600918319802460d92009182468024605ae0091813d802460b760091815980246057600918158802460e220091815f802460122015981878056606220159818980566062a0159817f805660a4e015982148056602d20159804a80566030a015982ed805660b120159816f80566026201598096805660da2015984828056611020159816a80566042a0159829c80566127e05be8048c024402b3052300acc147c02b304af00acc083402b3043100acc0564043f044f010fc05a4043f016f010fc0fbc043f052b010fc0dec043f0529010fc2104043f091d010fc04b4043f0807010fc0164043f0193010fc06c4043f071f010fc1904043f015b027e405660a46015980c2805660a3e0159806d80566095e0159810f8056602b2022181f68088606ee02218293808860bb6022182c4808860a5e02218096808861082090480acc147c02b3042900acc148c02b3018500acc10c402b300db00acc22c402b3022100acc130c02b302df00acc1b4402b302d500acc1c7c02b3017100acc063c02b10221821880886035a022180df8088603820221838f808860c52022180af81902043f04af010fc14ac043f03f5010fc0dec043f0529010fc176c043f0589010fc2104043f012d0482408360a46020d828f8083601b6020d829080836000a020d823f8083607e2020d81fc808361126020d81be808360416020d80b4808361082020d81068087e0362021f831b8087e100e09048106c148c041b051f0106c036c041b05250106c261c041b091d0106c1774041b06370106c04bc041b00cb0106c0164041b00970106c1d1c041b071f0106c056c0db900918291802460a3e0091806d802461162009181b6802460786009181e2802460e0a009180b480246030a0091836d8024605be05888045c0014011700010045c0744011700910045c022c041b01a10106c0344060d01a1829280686091201a182908068608fe01a182e280686055601a1810d8093a01a305250068c122401a3046b0068c148401a300050068c11fc01a304710068c16ec01a305230068c147c01a300db0068c227c01a306150068c146401a305150068c118c01a304610068c117c01a3045d0068c0efc01a3054b0068c242401a303250068c0f0401a3036d0068c0f0c01a303530068c142c01a305130068c011401a304290068c05a401a3042f0068c141c01a305170068c141401a3059b0068c140c01a300d100d0c0754034307e500d0c10640343083700d0c20d40343018b00d0c22040343063700d0c05dc034301b100ca403460b3600d1828f8034602d200d1821480346095e00d18293803460a4600d1806d80346095a00d1825580346095200d180ba80346035e00d183c080346032a00d1829c80346113a00d1849f8034608ae00d18334803460d0e00d18296814ea011700910045c0014011700010045c0744011705230045c147c011700db0045c14940117089f0045c146c0117008b0068c231c01a302fb0068c0c5401a302ff0068c0c1c01a305030068c061401a300450068c120c01a305c50068c141401a306970068c176c01a302050068c141c01a3048f0068c124401a3050b0068c150c01a3050f0068c145c0a25008b82918022e0a3e008b806d8022e0a42008b80028022e08fe008b84588022e0a4a008b841c8022e095e008b82558022e0952008b82358022e002a008b82418022e0b8a008b810d8022e040a008b82478022e05b6008b82488022e0f42008b82bc8022e09b6008b84178022e03fe008b810b8022e011600d181ae803460a8200d181af8034606c600d181b0803460a0a00d1829380346085200d180b4803460a0e00d1804a803460a1600d18287803460a2600d1828b803460b3600d1829c80346127e00d1832a80346037e00d183148034600e200d18171803460f16034c8045c1714011705230045c147c011700db0045c1494011708390045c1404011704af0045c12a40117008b0068c032401a300450068c0dec01a303770068c151c01a303790068c0df401a304290068c05a401a305070068c149c01a3050b0068c143c01a305130068c145c01a3059b0068c025401a305390068c24fc01a306550068c252c01a301bf0068c0da401a3071b002f402560f86009580d081e02011705230045c10bc011700050045c14840117046b0045c1494011704a90045c1e84011704db0045c11fc011704ab0045c15e40117082f0045c07fc011702bb0045c0ae40117051f0045c036c0117089f0045c146c011704af0045c0254011701850045c08340117005d0045c0344011701750045c0644011701af0045c139c011708030045c022c043f03ed010fc0fbc043f0377010fc149c043f0429010fc05a4043f05db010fc21bc0c51008b82918022e030a008b82e28022e0a3e008b806d8022e0a42008b80028022e08fe008b81638022e0f86008b82d88022e02b2008b82278022e02d2008b80b78022e0656008b810e8022e0116057080acc12a402b3052300acc1f0c02b3091900acc147c02b3018500acc036c02b305b100acc12bc02b304ad00acc12ac02b3065500acc053c02b3053d00acc0564043f052b010fc0fd40a5101598291805660a3e015982148056608a6015983148056602b206408106c148c041b01850106c10bc041b051f0106c036c041b08b10106c12bc041b07e50106c1c8c041b07f10106c1c94041b07f70106c0b74041b00170106c12dc041b020d010fc0fb4043f0377010fc149c043f05db010fc14bc043f0841048e402560a4600958217802560a3e0095806d802560b86009581f88025607f2009584498025606fa009581058025608520095842080256002e009583928025609ae0095802e80256012a021f80ba8087e025e021f832c8087e12ce021f848e8087e010a021f822b8087e083e0552810bc11c4042f046f010bc1184042f07a9010bc12940491) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x47f0048c07e4012306d50048c0ac4012306330048c0ae4012308430048c0bb4012300a90048c0b0c012301d10048c148c0123051f0048c0fc4012303630048c0fe4012308930048c082c0123042f0048c007c012304290048c2104012302cb0048c0244041b018b0106c2474041b01590106c1d24041b00f50106c03ec041b03e10106c0f34041b01e90106c077c0dfd015980298056602e2015983bf81d72012308930048c21040123059b0048c0ad4012305230048c147c012300db0048c2334012302cd0048c088c012308cb0048c03d4012304fb0048c06b40e91008b80028022e0002008b80e88022e0a46008b828f8022e01b6008b82908022e08fe008b84588022e0a4a008b844f8022e095e) (ReplayFast.packedGroup 2 0x109c0b0c0427076b0109c07c40427010f0109c06fc0b71020d80c2808360862020d82578083607de020d82958083607ea020d81b080836115e020d829480836003e020d80d7808360382020d8420808360eba020d840180836022a091c8048c1a2c012302b50048c22c4012302c50048c14840123))))
def a14 : List (Nat × Nat) := [(69,0x3880fe078038414609004001fc060020), (72,0x7101f80f0070830414609f04c824011e08003f81f00ac0400180084034011), (74,0x8003f81f40f20760388194076038), (104,0x3880fe07e83e01e00c0051827813808003f8100040011), (172,0x44410007903b015407803800e806802800c), (208,0x3880fd0708304132040), (262,0x7f03f01f00f0051827c13808f04001fc0fa07803b015807c03b0108068028011), (265,0xf8051827c13808f04001fc0f407903b01d00e206002b015008003e01c0084038018), (267,0x6f836c17c0bc05d828c13c09c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57823f8015e1162005782928015e058e005782578015e08d6005782318015e00ae005f82438017e08ca005f84418017e006a005f840e8017e0146005f83198017e0d92005f81758017e091a005f816b8017e04f6005f81598017e0576005f81588017e0e22005f815f8017e00be010f82278043e02d2010f80b78043e07de010f82958043e0656010f81fc8043e06f6010f82948043e0862010f80188043e1082010f84828043e025a010f83a18043e00b2010f80c98043e0362010f83a48043e0f86010f83208043e02b605ce802fc000400bf0005002fc074400bf008b002fc024400bf0057002fc0b1400bf0525002fc121c00bf0465002fc00d400bf027b002fc1c4400bf02bf002fc22c400bf0521002fc11fc00bf06c9002fc0ac400bf0633002fc0aec00bf0463002fc12bc00bf046b002fc207400bf02b3002fc0b5c00bf048d002fc220c00bf02eb002fc028c00bf0523002fc147c00bf00db002fc227c00bf010f002fc082c00bf0185002fc017c044300310110c088c044302df0110c04c40443012d0110c04bc044306d10110c2204044302d50110c0854044307490110c063c0d1d005f828f8017e0852005f82918017e01b6005f80028017e1072005f82808017e095e005f82548017e06ee005f82a38017e06f2005f804a8017e0a0e005f82938017e0a16005f82878017e0a26005f828b8017e0b36005f829c8017e127e005f832a8017e037e005f802f808860fc2022180ef80dba041702b30105c0b14041705230105c147c041700db0105c22c4041705250105c11840417045d0105c0fc4041703c50105c224c0417037d0105c082c044308410110c00c4044302cb0110c166c044306b10110c0b4c044302130110c1d0c044302230110c0164044300970110c06c4044300cb0110c1d24044306dd0110c056c0e8d0213816f8084e02620213810a81b42021f04af0087c14ac021f03f50087c0fe4021f037b0087c14a4021f01850087c00c4021f08410087c088c021f012d0087c04bc1209005782908015e000a0057823f8015e0a4a0057828f8015e0956005782548015e08d6005781068015e0906005782e28015e040a005782478015e0922005783d08015e0af20057826d8015e105e0057815d8015e03fe005781098015e02d2005781148015e021e005781098015e08a60057828f8015e0852005782918015e030a0057806d8015e0a42005780028015e08fe005782368015e08d6005781108015e044a005780308015e00ae022b8411808ae05c6022b80a0808ae0df6034c8114c0d740453006101bb408960a3e022581098089608520225829180896021e022580c28089601b60225841c80896095e0225825480896012a0225811080896006202258030808960a82022581af808960a0a02258293808960a0e02258285808960a1e02258289808960a2e022582cd808960a720225849f8089604460225832a80896043e089c8111c130c044701b103a1408860a460221828f8088608520221804a8088601b60221829080886000a0221823f8088610720221828080886095e022182548088608da02218235808860a8e022181bc808860a0e02218293808860a1602218287808860a260221828b808860b360221829c80886127e0221832a80886037e0221802f808860c520221817181bea0427037b0109c018406c1020d81b68083600c203528087c0d8c021f006101be4024601160091816280246000a009180008024603a200918291802460a3e0091806d802460a420091823f8024611620091829280246113e0091825580246049a009180fc80246108600918054802460c660091836a8024605da009182bc8024609360091815c8024605620091836180246097e0091815a80246057e009180488043e0342010f80fa8043e077e010f81838043e1212010f81e18043e06a6010f84dc8043e05aa010f82898043e0852010f800f8043e0a2e010f83a48043e00a6010f80d68043e02b2010f83ae8043e03de010f8221821d2012300050048c0004012301d10048c12ac012308430048c15e4012302d90048c0bb4012302c30048c022c012302e10048c148c0123051f0048c036c012302bd0048c12bc012304a90048c0244021f030f0087c231c021f03110087c0c4c021f03150087c1d9c021f05030087c149c021f04290087c114c021f010f0106c1414041b00950106c141c041b050b0106c143c041b05130106c145c041b059b0106c14e4041b093f0106c1954041b01bf0106c087c0b71009184588024601160091816280246000a009180008024603a200918255802461086009182bc802460936009182908024601520091823f8024603f2009183198024608ce009182488024600160091829280246049a0091825f80246057e009183618024605b20091815c8024605da00918170802460a460091828f8024601b600918257802460122020d821880836030a020d81068084e08a6021381098088607da022181ae808860a4e0221800f808860a5e0221808a8088610820221848e8088610060221808f808860322075c8109c147c042704290109c148c042701850109c12ac042700050109c210c042705790109c0b64042702ed0109c0b0c042700db0109c0b1c042700950109c084c044304330110c10d40443021f0110c1954044304c30110c13ec044305b10110c053c0443056f03b24087e037e021f80e08087e0efe07c88109c114c0427051f0109c10a4042705230109c0614042704310109c1484042700050109c07e4042705250109c0934042702c50109c12ac042708430109c15e40427049b0109c12fc042702bf0109c1b0c042702b50109c0b64042708b10109c11fc042706d50109c0ac4042706330109c0ae4042702ed0109c02a4042700db0109c0af40427089f0109c084c043f001f010fc0454043f0875010fc087c044301ad0110c06fc044301c10110c1d240443063b0110c057c0c81021f827d8087e1312021f80f482432022b0431008ac0454043f0777010fc06440eb9) (ReplayFast.packedGroup 3 0x4a501244015e0002005782908015e000a0057823f8015e0a4a005782388015e08d6005780458015e01220057802b8017e0912005f82dd8017e0342005f801a8017e041a0306802bc001400af0001002bc074400af0523002bc147c00af00db002bc12bc00af04ad002bc12ac00af04a9002bc015c00bf030f002fc231c00bf0311002fc0c4c00bf0315002fc140c00bf0527002fc10a400bf0169002fc114c00bf0505002fc025400bf0507002fc142c00bf050f002fc144c00bf0517002fc166c00bf0539002fc24fc00bf0655002fc06fc00bf01c1002fc1a1c00bf07eb002fc14b40a75005780488015e0116005781628015e000a005780008015e03a2005782918015e0a3e0057806d8015e0a42))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8b806d8022e113e008b82578022e077a008b81df8022e1212008b81e08022e06a6008b81e28022e01fa008b82898022e0a4e008b80c28022e0236008b828b8022e03de008b82cd8022e0376008b834f8022e11be008b83be8220200bf04af002fc11c400bf046f002fc118c00bf0483002fc082400bf004f002fc124c00bf0203002fc12fc00bf) (ReplayFast.packedGroup 1 0x8b80028022e1086008b81768022e0a42008b84588022e0152008b82928022e049a008b82918022e0a3e))))
def a15 : List (Nat × Nat) := [(43,0x1c407f03c01c20a304802000fe030), (47,0x1f20d606082f81760b8051827c132096), (69,0x1c407f03f01e00e0060028c13e08003f8100040011), (138,0x8003e81d00b603b00e806802800c), (262,0x30014609e04e0100042011), (265,0x6ae07083701b00a003f817c09801f), (271,0x17f04001fc0fa07903b0154076038), (273,0x10007f03d01d80bc03e00f806802c00e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3bd00c9c0efc0327090900c9c0f0c0327035300c9c03f40327051300c9c145c0327011700c9c21d40327011900c9c115c0327010500c9c20fc0327018103ac4045e02460117834c8045e0222011780dd81342018301190060c1064018304570060c0414018307230060c05d4107d008b82928022e0912008b82358022e0a42008b823f8022e08e2008b82dd8022e1162008b82578022e08c6008b82588022e112a008b802d8022e1106008b815c8022e011600c182e280306054e00c1837980306053a00c1824980306054200c1843580306094606aa8045c148c0117051f0045c036c0117089f0045c0ef4011703bf0045c24240117036d0045c0d4c011700fd0045c04ac011705130045c10bc011700450045c145c011701d50045c0174011701350045c06bc011705d30045c2244011704d10045c02e40117011904404009e00ae002782918009e0a3e0027806d8009e0002002780028009e0a4a002782908009e113e002780458009e004e00c18380803060182011782438045e11060117825e8045e091a011780648045e077a011781df8045e1212011781b68045e0786011781e28045e01fa011780958045e0a26011780b48045e0d1a011780c28045e0a2e011782618045e01fe011780e0820b2019305250064c121c019305210064c11fc0193021103e5403060a4200c180028030608fe00c1829280306095600c182548030608d600c1800a80306090600c182e2803060f9600c1810280306091e00c18248803060f4200c182bc8030609b600c180fe820ba004f00010013c015c004f008b0013c1484004f00050013c11fc004f05250013c148c004f089f0013c12bc004f00270060c121c018308830060c013c018302eb0060c024c018303bd0060c0efc018309090060c0f040183036d0060c0f14018300fd0060c04ac018305130060c149c018305e10060c145c018303b90060c166c018308df0060c0304019301930064c07040193019f0064c2244019304d10064c045c110100c181e280306030a00c18218803060c8200c183ba8030605ca00c181cd8030603c607aa8049c1194012705250049c121c012705210049c11fc012708b10049c12bc012704710049c11bc012704630049c1714012702110049c18cc012701fb0049c124c012702010049c0924012704a103884009e00020027802b8009e0116002782908009e000a0027823f8009e0a4a002782918009e0a3e0027844f8009e0a360027841c8009e002a002782418009e0b8a002781028009e009e0027816d8009e0922002780498009e004e00c180b780306018200c980a88032606b600c981ae803260a8200c9807e80326025600c98282803260a0e00c98285803260a1e00c98289803260a2e00c982a180326119200c9808b80326033e04d08060c147c018300570060c00040183008b0060c0054018300270060c05bc018305210060c0304019305250064c1714019304830064c0814019304910064c148c019300db0064c00140193047f0064c227c0193051b0064c20e4019305010064c0d2c019303750064c0ddc019305470064c03f40193011b0064c141c0193050b0064c143c019305130064c145c0193010f0064c150c019300c900cbc2324032f041900cbc0644032f019f00cbc0664032f085f00cbc1344032f08d500cbc06ac032f04c901b54009e0a46002780c28009e0862002782928009e0b8a002782418009e040a002782488009e05b60027828f8009e01b6002780138065e02b6019782ee8065e0bb6019780208065e025e019780d88065e036a019780e08065e008a019783a08065e06ba019780148065e0ca2019781a78065e06a2018981138233a02b7052300adc061402b7043100adc147c02b700db00adc227c02b7051b00adc20e402b7015100adc0d6c02b7054100adc04ac02b7050500adc130c02b7050700adc070402b7050b00adc230c02b7050f00adc150c02b705170289405460a46015180c2805460a420151828f8054610620151834b805460a8a091c8013c1494004f05c50013c120c004f02050013c1244004f05230013c227c004f051b0013c20e4004f05010013c12bc004f034b0013c0dd4004f03770013c151c004f03790013c03f4004f011b0013c141c004f05270013c142c004f050f0013c144c004f05170013c043c004f00c90013c009c02a301bb00a8c1a7c02a3077d02a14009e0b36002782918009e0862002782e28009e0a3e0027806d8009e0952002784778009e004e015180a980546127e015180cb8054611e60151829c805460b5a0151846780546044e08ec8087c046c021f01850087c10c4021f078d0087c1df4021f05430087c2324021f019103fb4024e0a4a009382e28024e0906009381028024e05b6009382918024e0a3e0093806d8024e0a42009381f48024e1126009381be8024e06c6009384208024e0126010f80618043e02de010f84348043e123a010f802e817d2012705250049c1714012704830049c0814012702db0049c0fa4012703630049c043c012708930049c21040127059b0049c145c012705130049c143c0127050b0049c141c012705050049c140c012705230049c0df4012700450049c10bc0127012b0049c0cb4012703f10049c147c012700db0049c0014012705210049c11bc0127046d0049c0244012700cb0049c0624012708ef0049c0b9c012701530049c024c02a308f300a8c0aec02a308bd00a8c183402a3086900a8c0e5402a302b500a8c01640065010f82918043e0a3e010f806d8043e035e010f80d88218a012708930049c0fc4012704ad0049c12ac012704a90049c11bc0127046d0049c0b9c012701510049c054c0127053d0049c20cc012709190049c233c012708bd0049c089c0127060d0049c0e54012703a50049c0ad4012700330049c024c0b59009182318024608c20091822f8024608ba0091841a802460986009180d781f92011705210045c00140117047f0045c14940117024d0045c07e40117008b0048c1ed4012307010048c237400bd) (ReplayFast.packedGroup 3 0x24d000bc07e4002f0843000bc0bb4002f0579000bc12e4002f0193000bc0824002f0717000bc1edc002f0633000bc12fc002f02b1000bc0ad4002f02b9000bc0afc002f0017000cc0fb40033035d000cc149c0033042f000cc14bc00330197000cc21040033059b00794005e056a001782918005e0a3e0017806d8005e0a4a0017800b8006606b60019833c80066035a0019804e800660fa6001980f88006606b2001980658006603d2001981a88006602a60734800bc227c002f042f000bc065c002f02b3000bc0064002f001700ccc03cc0333005500ccc03f40333067900ccc045c0333005300ccc21d40333011903914065e0e4a0197802981cc20327052300c9c147c032700db00c9c227c0327))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x429000cc148c0033042f000cc036c00330019004ec1064013b0457004ec1c94013b017500b0400660852001981ba80066113e001982a280066123a0019842d80066025e001980bb800660bde001983c08031a002f0005000bc0004002f0057000bc009c002f008b000bc1484002f047f000bc22c4002f0525000bc148c002f04af000bc12ac002f) (ReplayFast.packedGroup 0 0x33051f000cc0f9c0033))))
def a16 : List (Nat × Nat) := [(11,0xe203f81e00a304f827012008003f80c0040011), (12,0x38817e07f03e01e00e0051827810007f03b01c40c005a010007403400c), (19,0x7101fc0fc078028c12008003f80c0040011), (69,0xe203f41f20f0070028c13208003f8100040011), (72,0x2c0028c10007f03d01d80bc03e01e00dc04001f00e8068024011), (73,0x3880d4060828c13a099), (96,0xf207603881840aa03c01b808003a01a), (100,0x1c4080030413a099), (135,0xdb46af07e03581a808003f81f40c205001d808003a01a), (139,0x10007f03b01840b605001f00ec04001d), (168,0x7020e203f81c009e04001fc0fa05a02b008003e01d), (173,0xe203f81c00d606a028c13c09c04001fc0fa07602d015804001f), (196,0x3f81e00c105f02bc15a0a3), (203,0x7803001000740340140088038018008)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f81288017e0a3e005f806d8017e113e005f82a28017e07ca005f81ad8017e07ce005f82cd8017e085e005f800f8017e0852005f802f802260eba0089816e802260dda00898044802fe123a00bf80ac802fe023a00bf83a4802fe122600bf807a802fe01f600bf814a802fe07b600bf81e4802fe03d200bf80ef81bfa0113042f0044c227c011305450044c166c011302b50044c062c011301130044c1104011309130044c130c011302950044c06b4011301b70044c0e7c011307490044c139c01130089005fc03d4017f03ab005fc07a407b5005f828f8017e07ce005f82148017e0a46005f806d8017e02ea005f80d7803c2005305210014c11fc005308b10014c149400530029002fc121c00bf00a9002fc013c00bf0093002fc0ef400bf006d01b6400a6003200298013800a6107a002981ad800a600da034a8013c1714004f05210013c11fc004f05250013c07e4004f08dd002f40066077a0019803b80d4a002f0057000bc148c002f051f000bc036c002f0001000bc1484002f0005000bc11fc002f08b1000bc1494002f089f000bc146c002f0471000bc11ac002f0027000bc1224002f05bb000bc022c002f0017000cc119400330883000cc02a400330093000cc0bac003303bd000cc0efc00330909000cc0db4003303c3000cc03f400330513000cc04ac00330429000cc05a40033009d000cc145c00330795000cc03fc0033010b000cc220400330543000cc0edc0033018b000cc07ec00330823000cc1b5c00330141000cc077c0709001780028005e00020017802b8005e004e001780458005e0a4a001782448005e08d6001782908005e08fe001782388005e0b76001782918005e0a3e0017806d8005e095e001782318005e002e0019806880066003200298227800a605da00298061800a602d2002980b7800a6105e002981f3800a60a56002981bd800a606c2002980fd800a60a5200298434800a6092600298420800a600ba0029816d800a60bea091c800cc000400330005000cc015c00330027000cc022c00330017000cc0344003305c5000cc149400330489000cc148c0033051f000cc036c00330521000cc11fc003304af000cc12ac00330471000cc11bc00330461000cc0064005303e50014c0fb4005303290014c0d74005303ef0014c0ddc005305270014c10bc005304290014c01140053012b0014c14bc005308410014c166c005305170014c03cc005305130014c143c0053050b0014c141c005305050014c140c005300910014c0bc40053018b0014c0924005307a50014c1244005305790014c20bc005302bb0014c134c005304d70014c05dc005304230014c10640053086d0014c03fc12390019800080066000a0019802b80066004e0019804580066002e00198068800660b8a0019829280066091200198235800660a420019823f8006608e2001982dd800660a460019828f8006601b60019844f80066107200198257800660032002981ad800a60a82002981af800a60696002981b0800a601fa00298282800a60a4e00298095800a6085200298283800a60a1600298287800a60a260029828b800a60b3600298024800a6013a00298299800a6005200bf815f802fe009a00bf8435814da005308390014c1504005305050014c141c0053050b0014c143c005305130014c145c0053012b0014c148c0053051f0014c036c0053089f0014c00a4017f088d04404027608ae009d808281e52009304290024c05dc009301b100a6400a6122e0029818d800a60b8a00298291800a60a3e0029806d800a60a4200298231800a608c20029822f800a608ba002980c5800a6130e002982c4800a60362002980d9800a6017e0029801f800a60e7e00298010800a60052004982988012606a20049845e801260c96034c800cc005c00330005000cc000400330057000cc009c0033008b000cc14840033047f000cc148c0033051f000cc227c00330839000cc14040033012f000cc0064009300450024c0124013b037b004ec0dd4013b0547004ec10a4013b00fd004ec141c013b050b004ec143c013b0513004ec145c013b0875004ec0464013b0457004ec0414013b018d004ec06040eb10019829280066004e001982448006608e200198237800660002001980028006600ae0019804580066002e00198068800660b8a0019823080066025e00198248800660f4a001981248006605e20019829180066085e0019828f8006601b60019844f80066095e0019800c8027601fa009d808b80276013a012d82cd804b61142012d843a804b61082012d8060804b60a560528804ec148c013b042f004ec147c013b00db004ec20e4013b0501004ec145c013b009d0096c144c025b040f0096c143c025b050b0096c141c025b05050096c151c025b05030096c04ac01210019829180066085e0019828f8006601b60019844f800660a8a001981938006606ea0019800c804b60b36012d80968064e0a2e019380488064e0a26019382818064e0a1e019382828064e0a1605068097c148c025f042f0097c0004025f00050097c015c025f00270097c022c025f00170097c0344025f05c50097c1494025f04890097c11ac025f05210097c11fc025f04710097c16ec025f051f0097c036c025f089f0097c12bc025f04ab0097c118c025f05790097c124c025f082f0097c0b6c025f086b0097c0aec025f02bf0097c0064025f00fd0097c0274025f059b0097c2284025f08410097c14a4025f052b0097c10a4025f00c10097c2204025f00ff0097c049c025f075b0097c06ec025f018100ca402761072009d82808027608de009d8236802760a2e009d8079802760a26009d8287802760a16009d8283802760a8e009d8434802760256009d802c802760362009d83a3802760be6009d81738027602a6009d815a802760c1a0906800cc148c0033042f000cc147c003300db000cc227c00330545000cc0dd4003303e7000cc166c00330429000cc03cc00330019004ec06bc013b01b1004ec06fc013b072f004ec1dfc10b5) (ReplayFast.packedGroup 3 0x63b0068c06fc01a301830068c1f4c01a304d50068c0d6401a301530068c07a406a100bf828f802fe085200bf8291802fe01b600bf8254802fe031600bf8091802fe0d3200bf8411802fe037a00bf822a802fe09aa00bf849f814e2011301410044c04fc0113034d0044c077c06a9005f82918017e0a4a005f82908017e000a005f80fc8017e0002005f802b8017e002e005f800c8017e0b8a005f81628017e0052005f82558017e1086005f82bc8017e0936005f825f8017e048e005f815f8017e05b2005f823f8017e1162005f83198017e08ee005f815c8017e0906005f82358017e08e2005f81278017e0e02005f82dd8017e095e005f82318017e1032005f815a8017e0e2e005f81588017e05da))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x89f001cc20e4007304af001cc12ac00730463001cc07e400730843001cc1c5c00730819001cc0bb400730579001cc0b640073005f001cc01dc007300390068c0d7401a305410068c0d7c01a303610068c141401a305270068c10a401a305070068c142c01a3050f0068c144c01a305170068c166c01a300890068c02fc01a308810068c115c01a3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x483001cc11ac00730521001cc00140073047f001cc11c400730029001cc0b14007305c5001cc093c00730701001cc16ec00730523001cc147c007300db001cc22c40073) (ReplayFast.packedGroup 0 0x1cc149400730001001cc015c00730017001cc00640073))))))
def a17 : List (Nat × Nat) := [(11,0x3880fe078028c12008003f80c0040011), (12,0x3801800a304e0100042011), (19,0x3880f9060828c13e099), (20,0x1c407c83801460990480100042011), (28,0x7101fc0f0051827c13809004001fc060011), (36,0x3ab1bb423e0fe05182000fe079038817807c037), (68,0x51827013208903c81c40d201c), (78,0x8003c81d80c205e02a8140070020), (95,0xeac6ed0e2028c10007f03c81d80e2068030816c0a0030)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5181bf80146008a0051828f8014601b20051821780146095e005181fb801460a3a00518294801461082005182cd801460a2e00518289801460a1e00518292801460906005181f980146095a00518255801460952005181fe80146040a0051808d8014605b60051801280146123a005183fd801460c120051834b80146013e005180a2801460296005180a3801460196005181d38014612320051842a80146044e0051829e801460cfa09068012c2234004b013703be40086095e002181fb800860a3a00218294800861082002182cd800860a2e00218289800860a1e00218285800860a0e00218282800860a060021818b80086078e00218197800860a42002180028008608fe00218458800860a460021828f8008608d6002182318008608c20021822f8008608ba0021810d80086034e002180d08008607f6002181fe800860862002180288008608ca0021801a8008601520021835680086103a002183198008605ae0021813d8008606fe002181588008605660021815d8008609f20021806c80086057e0021805f8008602d60021848e80086030e0021802b800860e3e002183988008605aa0021807b80086004a00218010803460da200d181ec803460a6200d1816f8034603c600d1826980346074e00d1804b80346029600d1820f81d3a017f0523005fc147c017f00d9005fc114c017f0429005fc0b84017f03f7005fc1484017f0005005fc11fc017f02bd005fc22c4017f02c7005fc02fc01a3071f0068c016401a301710068c063c01a304d30068c1e0401a307630068c1a1c01a307e30068c1fac01a3058d0068c15b40e4d00bf816a802fe01f600bf8368802fe079e00bf816f802fe096a00bf8269802fe02ee0628802bc016400af018f002bc134c00af0441042540146000a005181e380146034e005181fd801460342005181fe8014608a6005182918014608620051828f801460852005182578014607ee0051828e801460a5200518420801460b360051828b801460a2600518287801460a1600518283801460a0a00518281801460a4a0051824180146062e0051844380146065e005182908014608fe00518256801460956005182548014608d6005181b28014600a2005781bf8015e040a0057806c8015e008a005782478015e05b6005782488015e0f42005782bc8015e09b6005784178015e0572005780ff8015e10a2005780298015e0c52005783438015e02d60057848e8015e0c12005780a28015e028e0057829e8246200a704630029c118400a7045f0029c117400a701750029c05dc00a7096f0029c1f9400a7065902984014608a6005182918014608620051828f8014608520051800280146034e0051810d801460a420051823f801461162005182558014603f200518421801460e2e005183198014605da005182bc801460936005181588014605720051816c801460f6e0051825f801460b2e0051815a80146057e005180ec80146123a005180298014602ea005180c880146023e00518399801460c52005180af816d2002f0001000bc1484002f0005000bc11fc002f08b1000bc170c002f0525000bc148c002f051f000bc227c002f04af000bc12ac002f04a9000bc036c002f0057000bc005c00a3030d0028c0c3c00a308c70028c0c4400a303070028c140c00a305270028c171400a305050028c141c00a3050b0028c143c00a305130028c145c00a3059b0028c017c00a302fb0028c01b400a3042f0028c0144017f083d005fc0b14017f01f9005fc210c017f0027005fc18cc017f02ed005fc15e4017f049b005fc0c4c017f02b9005fc1edc017f04bf005fc10a4017f02b5005fc0afc017f00bf0068c21d401a304570068c041401a3083f0068c1f7c01a301bf0068c05e401a305610068c112401a307d30068c14e401a3030b0068c24fc01a301e90068c1d8401a303050068c032c0e6900bf828f802fe085200bf8291802fe01b600bf8256802fe095600bf8254802fe031600bf8091802fe0d3200bf83ee802fe036e00bf80df802fe09ce00bf83c0802fe089a00bf829c802fe0a5a00bf829d802fe027600bf833d802fe026600be802fc149400bf0483002fc001400bf0521002fc220c00bf005f0068c12cc0125006d8463801b60a06006d8282801b60a0e006d8285801b60a1e006d8289801b60a2e006d82cd801b60b8a006d8292801b60906006d8257801b60622006d8293801b6061a006d8291801b60a3e006d806d801b60a42006d8002801b608fe006d844f801b60a36006d8238801b608d6006d817d801b6085e006d801c801b60626006d80b4801b600da00d1817f80346106200d1802280346025600d1818a80346018200d18024803460b7600d18434803460ba600d1844680346057600d1815a803460a8600d1844080346105e00d1825c80346031600d184c380346022200d1808b80346093a00d183ee803460f2e00d1816a8034605a200d1812d80c2a00db051f0036c05a400db05230036c10bc00db05c50036c036c00db05210036c001400db047f0036c22c400db089f0036c12ac00db01f90036c210c00db02090036c18cc00db05790036c126c00db02b90036c12fc00db02bf0036c030400db08750036c1a6400db01af034d400e6095e00398188800e6118e00398281800e60a0a00398283800e60a1600398287800e60a260039828b800e60b3600398420800e60a52003982e2800e60a4a00398241800e60a4200398002800e608fe00398458800e60a460039828f800e608c600398177800e6004e00398027800e605fe00398418800e6062a003982e3800e6096200398379800e6053a00398249800e6054200398435800e6094606aa800bc015c002f0001000bc0014002f08b1000bc1484002f0017001cc00a4007300390036c02a400db005f0036c0ef400db006d01b64017e0a4a005f82438017e0a42005f80028017e08fe005f82388017e08d6005f80498017e0192005f82dd81c0200730017001cc015c00730039002fc20f400bf035b002fc01b40695) (ReplayFast.packedGroup 3 0x111005fc0494017f072f005fc04d409a1009f82918027e085e009f80008027e0a42009f80028027e08fe009f84588027e0a4a009f82558027e03f2009f84218027e0f6a009f81048027e0af2009f824d8027e0e02009f83198027e0f6e009f825f8027e01e6009f815c8027e056a009f815f8161a00af0523002bc0d9400af042f002bc0fcc00af00fd002bc12bc00af03f7002bc147400af0529002bc210400af059b002bc149400af0483002bc148400af0005002bc11fc00af08b1002bc009c00af037f002bc011400af0051002bc12c400af0895002bc1eb400af02a7002bc03cc00af02b9002bc0b8c00af06f3002bc1c9400af029d002bc058c00af08d3002bc0b940981005182918014606ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3170010c0004004308870010c0f1c004303f30010c148c0043051f0010c008400a303eb0028c017c00a300fd0028c0d9400a3042f0028c015c00a303fb0028c027c00a3037f0028c014401a300d90068c011401a300f30068c02fc01a300cb0068c247401a301190068c106401a3010502654032e01fe00cb80948032e111a00cb809b81312017f) (ReplayFast.packedGroup 0 0x10c12bc004300170010c0fdc0043051d0010c14a4004308410010c166c0043))))
def a18 : List (Nat × Nat) := [(11,0xe203f81e00a304802000fe030), (16,0xe203f81e00a30480200060020), (18,0x10006102e015c0a003e01b808003e01a), (28,0x7101fc0f9060828c12007f030808003a010), (41,0x5800bc828c07c03c01b808003e01d00d0050024011), (47,0x7101fc0f0070030414609d), (54,0xe203f81c00c1051827012008003f81c4040010), (95,0x10006102d814007802000f807403400c), (101,0xf2071030815c0a003e01b808003e01a)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d8002801b60432006d806a801b60a42006d823f801b61162006d8292801b6095e006d8256801b60956006d8254801b608e2006d8235801b608c6006d80368027e0912009f82dd8027e006a009f803b8027e0116009f80fd8027e0926009f810b8027e03ea009f816a8027e04d2009f81388027e09ca009f835e8027e1366009f84548027e135a009f839c8027e012e009f80a08027e027e0386804bc06e4012f00e9004bc1494012f0523004bc1484012f051f004bc0dec012f05e301ef4022e000a008b80008022e00ee008b82928022e0912008b82358022e0a42008b823f8022e08e2008b82dd8022e006a008b810c8022e1162008b82558022e08de008b82368022e08c2008b81208022e0daa008b81768022e0af2008b824d8022e0922008b80fa8022e0f4a008b81348022e03ee008b81248022e124a008b81788022e135a0760803bc149400ef0489003bc11ac00ef0521003bc11fc00ef0471003bc16ec00ef0219003bc22c400ef01f9003bc12ec00ef06d5003bc1b0c00ef01ed00fa401b600b2006d8000801b6000a006d810c801b60a42006d823f801b61162006d8257801b608d6006d8231801b60e0a006d8036801de08ca0077801a801de103a00778364801de04f6007780f981b6200db00590036c1c1400db01b90036c067400db017f0036c03a400db00010036c001400db02190036c147c00db04250036c148c00db042b0036c035400db05210036c11fc00db08b10036c149400db000b0036c02cc00db05e30036c018400db04730036c1b2400db06330036c076c00db02bb0036c25ec00db00710036c011400db04d30036c0b7c00db06cf0036c1b6c00db02690036c0b7400db03df0036c1f2407c1006182928018612da02048005c1c14001700010005c0014001702190005c14840017047f0005c22c4001704ab0005c17e4001701f90005c210c0017096d0005c18cc001705790005c126c00170467000540166000200598002801660432005982908016608fe00598458801660a3e005982558016609520059802c8018604760061811e801860c660061836a801860f620061823b8018603b60061835d81bc200b30005002cc148400b3047f002cc000400b30219002cc005c00b3004f002cc073400b300a5002cc007400b301b9002cc067400b300e9002cc039c00b30525002cc148c00b3051f002cc081400b30491002cc085c00b3001f002cc13bc00b30269002cc26bc00b30067002cc224400b305e3002cc01a41219001f82388007e08de001f82508007e09460248800bc1484002f047f000bc22c4002f051f000bc12ac002f04a9000bc11cc002f0475000bc1b24002f0633000bc076c002f01dd000bc08fc002f06bb0378400060a42000180028000608fe00018458800060a4a000182578000608e2000182358000608c6000180008005e002e001f817a8007e003e00598241801660b8a005983b88016600b2006181f98018607d6006180e98018603ae006181fe8018607f6006182dd8018609620061837980186053a006182498018605420061843580186094606aa802cc171400b30525002cc120c00b302f5002cc148400b3047f002cc22c400b304af002cc118c00b300590030c0f9400c301cb0030c071400c303ef0030c0fc400c3004f0030c12c400c306f30030c0a7400c304930030c0a8400c3086b0030c128c0d55005982e2801660a4a005982418016605ea005982908016608fe0059845880166095e0059823180166039e005980e4801660386005981f38016607d2005980278016609620059837980166053a005982498016605420059843580166094606aa800fc005c003f0001000fc0014003f03bf000fc0f1c003f093d000fc0724003f01c3000fc0ef4003f03c3000fc02940789001780008005e0a42001780028005e08fe0017800b8007e059e001f84928007e0042001f802b8007e058a001f800f8016607e60059818b80166016203b48010c0084060d005782928015e0906005782e280942003f001f002bc000400af0057002cc0c3c00b30307002cc017c00d90057800f8015e002e005781678015e124a005780008015e0a42005780028015e08fe005782928015e0042005782418015e0b8a005781288015e00be005781048015e00ae005980458016612460059849080166071e0059805580eb200af02cf002bc249400af0525002bc215400af0031002bc02c400af00a701d0400c611e603aa8010c0efc004300b101d44007e002e001f81678007e0002001f82908007e000a001f823f8007e03a2001f8345824c2002f0001000bc005c003f03f3000fc0f1c003f0317000fc0084003f001f0018c0fac0063005f0018c01dc06c9001f81628007e110e001f81e38007e0a42001f80028007e08fe001f84588007e0a46001f828f8007e095e001f82358007e08c6001f80d38007e0342001f81fd8007e07fa001f82148007e0862001f82298007e003e003181bf800c601b2003180188015e00c2005781b28015e08ca0057801a8015e0d5a0057840e8015e0c660057816b8015e04f6005781588015e05660057815d8015e09f20057815f8015e00ae005983a48016600b2009780b88025e0e86009784428025e088a0050802bc13e400af02bf002bc0acc00af02d5002bc03dc00af00fb002bc1b4400af03d9002bc0f3c00af02df002bc078c00af07c1002bc1d0c00af03a7002bc0e5c00af0097002bc052c00af041b03a74014600b2005180c7801460e86005182208212a003f03fb000fc114c003f0523000fc10c4003f051f000fc10a4003f02c5000fc12bc003f03f7000fc1474003f0529000fc2104003f0521000fc0014003f047f000fc22c4003f04ab000fc07e4003f0843000fc02a4003f0717000fc18cc003f02ed000fc15e4003f049b000fc0d94003f02b1000fc0ae4003f02d9000fc1edc003f04bf000fc007c00a302b50028c0afc00a301150028c247400a3011f0028c056400a3075d0028c1d2400a301750028c03ec00a3074b0028c12d4079d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4670038c119400e301db0038c01c4012f009f004bc07d4012f02df004bc18b4012f00970053c26b40bdd009f828f8027e0a46009f83f78027e02ce009f82128027e0856009f806a8027e05aa009f81348027e012e009f84d68027e0e72009f82f58027e027e03868038c016400e301b90038c05fc00e300e90038c039c00e300010038c001400e302190038c147c00e304250038c148c00e3042b0038c22c400e305250038c148400e3089f0038c185400e304af0038c118c00e307050038c02cc00e3097b0038c178c00e30071004fc0114013f07db004fc1fc4013f02dd004fc1b6c013f06d9004fc18b4013f026d047e401b60a3e006d8291801b60fde006d802c801b60372006d80b3801b60002) (ReplayFast.packedGroup 2 0x1b610b20362802cc147c00b30523002cc1fbc00b301b9002cc000400b30005002cc086400b300d5002cc148400b3047f002cc22c400b30525002cc12bc00b30463002cc016400db006d0038c092c00e3024d0038c08ec00e306330038c1b5400e307b10038c0ae400e3))))
def a19 : List (Nat × Nat) := [(0,0x1c407f03c0146090), (5,0x7101fc0fc07c03c01c20c005f028c13e09c), (11,0xe203e41e00bd0518280132091), (15,0x1ba0db05f02f01760a3), (16,0x3c01800ae0518240080031), (24,0x7101fc0fc07002b814609e04e01fc05c020), (40,0x8882000fa07a03c816c07c03c00f806802c00e), (43,0x3880c105c02c0140040), (44,0xe203f81e00e1060028c10007f0388104060020), (48,0x7102000fe07e038417c0bc051828013c09c), (54,0x1c409704781f80ce057028c13c09c03e01b8082030), (59,0xe203f41c20be051827c132091), (69,0x38817e07f03f41f00f007082f814609604001fc0e203e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b005bc027c016f00df005bc059c016f0895005bc0ae4016f04b1005bc0bbc016f0001005bc22c4016f089f005bc1854016f0519005bc1454016f0511005bc20e4016f0501005bc12bc016f0463005bc151c016f0507005bc02c4016f06d5005bc08fc016f01fb005bc1704016f0493005bc0b8c016f02a1005bc007c016f06ed005bc0b94016f073b005bc2094016f02e7005bc26cc0aa100b1841c802c60a0200b182a3802c60a0e00b18285802c60a1e00b18289802c60a2e00b182cd802c6095e00b181bc802c60a4e00b181ba802c60a3e00b18212802c60a4600b18215802c60a4200b18002802c608fe00b180ed802c603ba00b181b3802c606de00b1807c8238200cf000b0033c01b400cf051f0033c109400cf05230033c10ac00cf00d50033c000400cf00050033c22c400cf05210033c1c1c00cf002f0033c027c00cf00ab0033c019c01bd00ab823f802ae047600ab811e802ae0de600ab823b802ae0dae00ab80f0818ca013f009f0055c0d6c0157006f01a54027e00f2009f803180dd200db02ef0036c000400db05210036c001400db047f0036c22c400db051f0036c12ac00db04a90036c119400db020f0036c1b2400db06330036c076c00db01dd0036c08fc00db06bb02e04019e000a006780008019e0016006783838019e005e006782908019e08fe0067815e8019e11620067828f8019e00ce006d823a801b60c0e006d811f81bca00cf01b90033c067400cf00e90033c148c00cf042b0033c148400cf00050033c11fc00cf05250033c147c00cf02c70033c013c00cf02050033c0b6c00cf04910033c016400cf00670036c0d2c00db035f0036c0c6c00db03630036c04ac00db08910036c056c00db08c30036c1f0c00db04fd0036c05b400db014f02b84019e0372006780ce8019e01ce006782918019e0a420067828f8019e00ce006d84188219200b301b9002cc03a400b3089f002cc0fa400b3035b002cc0dd400b3089100a8400be0a42002f823f800be1162002f8255800be0952002f80fc800be040e002f8319800be0daa002f823b800be03b6002f80ee800be0d7606cc8005c147c001704250005c148c0017042b0005c0354001700010005c1484001700050005c11fc001708b10005c1494001704af0005c11c40017046b0005c118c001702190005c002c005f00590017c24c4005f03ef0017c1fbc005f01690017c039c005f00e90017c05fc005f019d0017c06e4005f006d0017c1224005f05bb0017c00d4005f035d0017c01dc005f03770017c0114005f00630017c027c005f01f50017c0b7c005f062d0017c1cfc005f00a70017c0f74005f002f0055c092c075900a782928029e0a4200a782578029e08c600a7825c8029e042e0492804fc09b4013f0271004fc0f4c013f03cb004fc1fc4013f042303f1401de0a4a00778290801de049a00768036c147c00db03ef0036c05a400db00010036c001400db02190036c22c400db05230036c1c1400db03f10036c1f2400db07d50036c0b7400db02df036d40166095e005981f6801660a4e005982978016610820059828f80166084a005982918016608560059806a801660a4a0059800e80166014a005980e68016606ee005981f88016606ba0059802280166030a00598031801660cbe005982ed8016601be0059848e8016601ce005980ce817f2001705210005c00140017047f0005c14940017000b002cc0b3c00b30931002cc02bc00b300b7002cc249400b300a5002cc21540731000b80008002e000a000b810c8002e0a3e000b82128002e0a46000b82158002e01aa000b82908002e08fe000b84588002e0a4a000b82578002e08c6000b83f78002e02fe000b80dc8002e00b2000b80368002e0016009f81258027e049a009f811d8027e0486009f81228027e0c66009f836a8027e08ee009f82338027e08ca009f80ed8027e0116009f804f8029e03ea00a7816f8029e0c5a00a780cd8029e032a00a784d68029e0b3600a782f78029e121a00a781bd8029e076200a782f680e4a013f04ad004fc12a4013f046f004fc11ac013f026d004fc07dc013f01f3004fc1754013f06af004fc1bb4013f0289038e4022e0166008b8031801c20017006d0005c01640017051f0005c148c001707ef0005c06e4001701670005c0004001700050005c0864001704250005c10ac001700d50005c14840017047f0005c22c4001705250005c12bc001704ad0005c12ac001704a90005c11c40017046b0005c118c0017000b0045c1224011705bb0045c01dc0117008b004fc00d4013f01fb004fc13b4013f0493004fc0a84013f0217004fc07d4013f02d5004fc09a4013f0271004fc1394013f06bd004fc26cc013f08a9004fc26b4013f05e9004fc1ce4013f02e5004fc1bb4013f0477004fc1b24013f0097004fc018c013f008901b04025e109a037a8005c0004001700050005c0864001705210005c11fc001708b10005c12bc0017046b0005c118c001707050005c002c012f00b3004bc018c012f0071004bc1194012f0035004bc2074012f06c9004bc09ec012f01f3036c401c60a3e00718212801c60a4600718215801c601aa007181b0801c606c6007180c2825c2001700050005c22c4001705210005c02a40015006d8000801b6000a006d810c801b60a42006d823f801b61162006d828f801b60956006d8254801b600da0071811d801c6047a00718319801c60daa007183d8801c608ee007180ed801c60d7606f08036c001400db00010036c086400db00170036c073400db00a50036c007400db051f0036c148c00db07ef0036c06e400db01670036c03bc00db00e90036c109400db042b0036c035400db05210036c11fc00db05250036c0b1c00db04ad0036c12ac00db02050036c085c00db001f0036c13bc00db02d50036c09b400db02690036c09c400db04e50036c26cc00db09ad0036c167400db05e90036c1ce400db02e30036c111c00db08a90036c01b400e301850038c051400e301490038c16c400e3081f0038c050c0711) (ReplayFast.packedGroup 3 0xd1828d80346095e00d1825680346095600d182368034608c600d1822f80346048200d1836a8034605da00d1814e8034603ba00d184c380346092600d1827880346054200d18435803460dda00d182538034605ca00d180688036601b200ef8381803be10c200ef812e803be0b9a00ef82a18243201b304ad006cc12ac01b308cf006cc26cc01b301eb006cc096c09c900d1828f80346084a00d1829180346085600d1806a80346000200d1816a8034603ee00d180f6803460bd200d184928034605ce00d1812c826b2016f051f005bc148c016f00d5005bc10ac016f0425005bc002c016f006d005bc1484016f0005005bc11fc016f0067005bc1494016f0489005bc11ac016f0471005bc16ec016f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd180028034608fe00d1803380346112a00d1815c803460a4600d180058034600da00d182448034608d600d18238803460b7600d1802d80346013e00d1828f8034601aa00d1821580346084a00d1806f8034601ce00d1805b803460fb600d1816e80346037200d18074803460bc600d1844880346014e00d1825880346000200d1845880346113e) (ReplayFast.packedGroup 0 0xd18292803460a42))))
def a20 : List (Nat × Nat) := [(5,0x1c407f03c01c20c005182000fe041), (23,0xe204001f20f0051827c132091), (44,0x1c40a083f81f80e0051827813808003f81800b4020), (51,0x7101fc0fc07c83c01800a304001fc0e2041), (54,0x1c407f03e41e00e0060028c13a080), (56,0x7102820fe07e03e014609c03f81c408201c), (59,0x7101fa0e1051827c132091), (69,0x1c40a083f81f80f8078028c13c09c03f81c4082021), (75,0x3e01e00a805182780d201e), (79,0x1c00a304f0270082021), (83,0x1c406f835017c0bc05c028c13c09c), (85,0x8003e41b00bf05b8264122037), (88,0x1c40a083f81f20e0060028c13c09104482000fe07102080c003c014), (91,0x3880fe07c83c01800be051828010007f038810406001e), (104,0x7101fc0f9078030017c0a3050025810007f038810406001d)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6782918019e07e2006782fe8236a008f000b0023c0004008f05210023c0014008f047f0023c22c4008f05250023c148c008f051f0023c02bc008f00670023c1fbc008f00e70023c03a4008f01390023c05fc008f01b90023c011c00df006f0038c093400e3023b0038c01c400eb0465003ac083c0c65006f8292801be0912006f8235801be0a42006f8002801be08fe006f8238801be0b76006f8057801be0002006f8458801be095e006f8231801be00de00758038801d608ca00758107801d60c66007580fd801d6092600758100821aa00e3051f0038c109400e305230038c035400e308390038c027c00e30071003ac224400eb00750040c05f40103012b0040c066c010301950040c166c0103091d0040c145c010305f50040c144c010305410040c143c010305050040c142c0a0d0075804f801d60a3e00758212801d60a460075806a801d606b6007581f3801d602c200758022801d602d20075822b801d6130e085a8038c147c00e304250038c148c00e300d50038c148400e300050038c11fc00e3037b0038c0dd400e301690038c1e0400e3018d0038c115c00e309790038c03fc00e301270038c203c00e3075b0038c05740bdd006f828f801be084a006f8291801be01aa006f8290801be000a006f823f801be1162006f844f801be0c2a006f8257801be08c6006f80fc801be1086006f8103801be1032006f8176801be01e2006f836a801be056a006f80f3801be03ca006f83e9801be03b6006f8413801be0716006f82ca80f7a008f01b90023c0674008f051f0023c148c008f00d50023c0014008f05250023c1484008f00810023c02cc008f00470037c121c00df08830037c0bac00df00750037c01bc02c9004780408011e011600478023801c2010301b90040c05fc0103051f0040c1094010305230040c0354010300050040c22c4010305210040c210c010300a90040c03c4010300710040c01e4008d006780578019e00160067828f8019e084a006782918019e08560067806a8019e0002006782908019e000a0067823f8019e1162006782928019e08e2006782358019e05de006780368019e00ce00818244802060b760081825880206112a0081802d8020605720081804f8020601be008180738020601d2008180b380206037200818040802c6049600b1811d802c6047a00b18122802c60b8200b18171802c6016200bb8448802ee017600cd81ad8033606a200cd80958033602a600cd83a280336133600cd80668134a0177089f005dc1f6c017702dd005dc1bb4017702e5005dc2094017703ab005dc241c0177069b005dc17340177050f005dc2204017705170289402de095600b78254802de03b600b780ee81aea016301670058c03ac016305250058c1484016300050058c11fc016308950058c0ae4016304890058c11ac016304710058c16ec0163005b0058c147c016308390058c14040163046d0058c0dd4016305470058c02c4016f036b005bc054c016f0739005bc16dc016f00f9005bc0dc4016f036f005bc264c016f08e3005bc2044016f080d01b4402be000200af8290802be000a00af823f802be08da00af8235802be059e00af8057802de017600b78492802de070600b780ed81afa0103051f0040c148c010300d50040c10ac010304250040c002c0103006d0040c1484010300050040c11fc010300670040c1494010304890040c11ac010304710040c16ec0103005b0040c027c010300df0040c2254010302b90040c12c4010302ef0040c0004010302b70040c12bc0103046d0040c118c010300b70040c07f4010302410040c0bb40103029d0040c124c010302db0040c0a840103086b0040c007c010302bf0040c13ac0103029f0040c22a4010300810068c034401b3035b006cc04ac01b3062b006cc0b9c01b30153006cc26cc06a100d1829080346013e00d18292803460a4600d1828f8034601aa00d1821580346084a00d1806f80346037200d18074803460bc600d184488034601ce00d183ce803460e4a00d183f880346056600d18068803660b9a00d980958036610d200d980cd803660ba600d9831580366081e00d9801f803660ace00d982048036602a607688068c03a401a3051f0068c109401a305230068c10ac01a300d50068c170c01a3085b0068c015401a3038d0068c10f401a3041b02aa4020601da008180758020601ce0081804f8020605e60081828f80206084a00818291802060856008182e180206113e0081830a802060a320081828a802060a2200818286802060a1200818163802060696008181ba802060a92008181bc80206063a008181b3802060f3a00818392802060fe200818281802060232008181b88020611c6008181b480206109e0081820d80206010200d182aa80346101600d18336803460fe60574805bc147c016f0523005bc0354016f042b005bc1094016f000b005bc01b4016f0521005bc0014016f047f005bc019c016f0525005bc1224016f046b005bc11c4016f05bb005bc016c016f009f005bc037c016f00e9005bc2254016f02b9005bc0004016f08b1005bc12bc016f0463005bc02dc01a300d1006cc0d6c01b3012b006cc036401df06d50077c0aec01df01fb0077c134c01df04930077c0afc10d500d9841c803660a8200d98282803660a0e00d98285803660a1e00d98289803660a2e00d982cd80366095e00d981af803660a4e00d981ad803660a3e00d98212803660a4600d98215803660a4200d980028036608fe00d980ed8036603ba00d981a68036606aa00d9807c8238201a305210068c002c01a3006d0068c001401a3047f0068c019c01a305250068c122401a3046b0068c11c401a305bb0068c016c01a3009f0068c148c01a3051f0068c035401a3042b0068c109401a300df0068c06e401a300e90068c02dc01a305e30068c039c01a308950068c0ae401a300010068c011401a307250068c1fc401a302b30068c034401b302bb006cc07fc01b30869006cc1cdc01b303db006cc0f4401b302b5006cc098c0da5) (ReplayFast.packedGroup 3 0x6f823f801be08e2006f82dd801be095e006f81f6801be0a4e006f8297801be1082006f81f2801be1162006f8231801be049a006f80fc801be1086006f8103801be10f2006f840c801be0daa006f829a801be03ce006f80ee801be1216006f81ee801be0796006f8082815fa00cf00470033c12bc00cf03ed0033c149c00cf052f0033c210400cf000b0033c0f9400cf051f0033c109400cf05230033c10ac00cf00d50033c148400cf00050033c11fc00cf05250033c11c400cf046b0033c01b400cf035d0033c01e400cf00df0033c039c00cf00e90033c067400cf01b90033c019c00df04890037c16ec00df08950037c016c00df02b90037c0ddc00df05cd0037c1a6c00df0891048e4019e06ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7181ae801c608ca00718441801c6041e00718175801c60d92007183f1801c603ba03ca8037c148c00df03e50037c06e400df051f0037c035400df01690037c1a6400df019d0037c031400df01390037c12bc00df03ed0037c149c00df052f0037c210400df00790037c01bc00e303770038c011410e1006f8292801be0912006f8235801be0a42) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb823f8002e1162000b82928002e0016004780238019e00ce006f8498801be07de006f83f7801be02d2006f80bf801be033a006f80dc801be018a006f8244801be00de) (ReplayFast.packedGroup 0 0x2e0a3e000b82128002e0a46000b806a8002e0002000b82908002e000a))))))
def a21 : List (Nat × Nat) := [(5,0xe203f81e00c005182000fe041), (91,0x1e00e90518264122089)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1db002ec0ea400bb05cb01c2401360a4a004d82448013608d6004d829080136000a004d823f8013608e2004d82dd801360a46004d828f80136078e004d806d801361162004d82578013608c6004d810c8013600ee004d801a8013606da004d8026801760bde005d80de8017600ba006380fa8018e0c5a006380538018e0776006381258018e0476006381d48018e0f62006381db8018e027e04d8802ec0b5400bb0271002ec1ce400bb013f01db4013605be004d80988013603ea004d813480eea008f05250023c005c008f04890023c11ac008f05210023c0014008f047f0023c11c4008f05bb0023c002c008f002f0023c2424008f05130023c145c008f03c70023c227c008f00a50023c2254008f005b0023c0ef4008f006d0023c0ae4008f036d0023c0d4c008f004500234005e0016001780178005e1212001782898005e0a2e001782cd8005e0a460017828f8005e078e0017806d8005e095e001781e08005e0a4e001781df8005e095a001782558005e0952001781e28005e002e004d81e1801360852004d80b48013608a6004d832a80136012a004d80df801360382004d829c801360d0e004d83f5801360a5a053a8017c0f1c005f03bf0017c0004005f05250017c1484005f01530017c00bc009b024b01d4401160a46004580228013600ca004d828f8013601b6004d80d7801360362004d82fa801360d36004d831b82202008f012b0023c0194008f05230023c147c008f00db0023c1484008f07450023c1d1c008f018b0023c030c008f016f0023c21a4008f08810023c01740be9002f81e3800be077e002f8173800be02a6002f84d980ea2002f000b000bc0004002f0005000bc005c005f006d0017c1c1c005f03530017c00bc0083084701b64005e0016001781e28005e078e001781df8005e0002001782908005e000a0017823f8005e1162001782918005e0a3e0017810c8005e003a001780e68005e002e004181b68010606a60041802780106008200478023801360476004d811e801360c66004d836a8013608ee004d805b81bc2008f00010023c0014008f02190023c1484008f047f0023c1494008f00a70023c0814008f001f027740106030a004181368010604d2004181dc80106077600418090801060292004183ec80106038206ee801fc148c007f0045001fc0614007f051f001fc036c007f0521001fc11fc007f08b1001fc227c007f051b001fc176c007f0697001fc150c007f0881001fc2274007f01fb001fc1a84007f0807001fc174c007f0633001fc163c007f02b9001fc06bc0fad000b80008002e0a42000b80028002e08fe000b84588002e0a4a000b82918002e0a3e000b82578002e08e2000b82358002e0856000b82128002e0016003f81fb800fe0a3a003f81f9800fe0a52003f848f800fe0fde003f8073800fe01d2003f8075800fe02fe003f80ce800fe0082003f81fd800fe008e003f81fe800fe0912003f82dd800fe00c6003f81f5800fe007e004d8232801361106004d81078013605d6004d8364801360c62004d80ee80f3a007f03eb001fc12bc007f03f7001fc1474007f0529001fc2104007f059b001fc145c007f0513001fc143c007f050b001fc141c007f0505001fc140c007f032f001fc148c007f042b001fc147c007f00d5001fc20e4007f0501001fc118c007f0461001fc117c007f045d001fc1504007f0079001fc019c007f0867001fc151c007f004d001fc0444007f0125001fc1a6c007f04dd001fc1cbc007f05d3001fc105c007f003f0035c10240a610067828f8019e084a006782918019e08560067806a8019e0a42006780028019e08fe006784588019e0a4a006782578019e08c6006781268019e03f2006784218019e040e0067840c8019e0daa006780f38019e03ca006780ee8019e07c6006781da8019e0ba203ce8031c0fcc00c7091f0031c000400c705210031c001400c7047f0031c22c400c705250031c147c00c702190031c018c00cf024b0033c08ec00cf03b50033c1ec400cf06d50033c0f3c00cf02b10033c076c00cf013f0033c0e5c00cf007f03744018e1072006382808018e095e006381fb8018e0a3a006382948018e1082006382cd8018e0a2e006382898018e0a1e006382858018e0a0e006380028018e00020063803b8018e0a8e006382828018e0a4a006382448018e08d6006382908018e08fe006382388018e0b760063801a8018e0a82006380318019e0432006781f98019e0a3e006782128019e0a46006782158019e01aa006784588019e095a006782558019e014e006780fa8019e04d2006781388019e07c6006782728019e079e006784d98019e0ba203b48023c2104008f05230023c147c008f04ad0023c12ac008f04a90023c114c008f06870023c1fac008f053d0023c2464008f05a50023c051c008f07810023c04f4008f01870023c16d4008f016b0023c1d34008f0439048e40106095e004180058010607ee0041828e801060a5200418420801060b360041828b801060a2600418287801060a1600418283801060a0a0041828f801060a46004181f980106123e004183f780106033a004180748010601ce00418000801060a42004180028010608fe00418458801061072004180208011e07d6004780368011e0a820047803c8011e00d6004781038011e0f8e004780178011e009e0047802d81c1a008304af0020c002c008303f70020c1474008305290020c21040083059b0020c145c008305130020c143c0083050b0020c141c008305050020c147c008305230020c0fcc0083091f0020c1fbc0083019d0020c03a4008300e70020c10ac008300d50020c0004008305210020c00140083047f0020c1494008308390020c1404008302190020c0074008300a50020c0734008300170020c151c008303fd0020c15040083004f0020c0114008300630020c197c008305fd0020c242c0083091d0020c14d4008300410023c134c008f04e10023c0b7c008f03e30023c09a4008f04ef0023c09d4008f03d90023c05240c89) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6d6802ec148400bb047f002ec22c400bb0525002ec148c00bb051f002ec12bc00bb0463002ec093400bb01f9002ec210c00bb0207002ec206400bb06d5002ec079400bb) (ReplayFast.packedGroup 0 0x6380228018e10d20063815c8018e021a0063815d8018e03c2))))
def a22 : List (Nat × Nat) := [(5,0x7101fc0f0060028c100041), (11,0x7101fc0fc0780300146080), (23,0x7101fc0f0060028c0de040), (31,0xd5e1c406a028c14009e04e026410007f03e808003e01d), (32,0x1c407f03f01c00c0051827808001d), (34,0x1c08d5e1c40bf827813807f030807c03a014), (35,0x7101fc0f90780300146080), (38,0x1c407f03f41c20c0051824410007903881b8080030), (46,0x1c407003501800a304f826412208003f81e40e2040), (49,0x70235787102fe11e07f03801b00b8051827813809904881fc0c203e01d808003e01d)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1292 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1292 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 7, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1292 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<135) : outRef i%2≠0 → outRef i/2<1292 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<135 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<135 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<135 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<135 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<135 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<135 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<135 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<135 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<135 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<135 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<135 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<135 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<135 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<135 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<135 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<135 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<135 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<135 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<135 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<135 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 12, newAt (1280+i.val)<135 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1292) : newAt i<135 → wantedMask (newAt i)=get4 s23 i := by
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
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<7646 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<7646 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 7, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<7646 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<135) : outRef i%2=0 → outRef i/2<7646 ∧ wantedMask i=rootMask (outRef i/2) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H1_R2_H2_R2_H1_R2_H1_R2.H1 := by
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
