import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x7679d9075e5d5c30c4c2804f413c309449b12c048f12ec49212add8f0d0c85a75ddd5a215c23f217023c216023a2155d5904e46a504d869b04d069813781bb06f833a0cd832f0ce03310cc011c046c220087c21e0ab82a70aa00ad02b021106fc1c7070000102900a30288111044010f else 0x4a20808204128a145451a1451de275903280cb432c0d6c25677012854821205079923047fc149051814448bc0d74824eaa3f28a773a9ddde774ddbe219cd472185ddd76f46741accc371aa8c363f104e813c04f77745dbc7681d9275edd5e0d45dbb767dd7a7574d40092cd3b0924d37) else (if page < 3 then 0x76add9d7615d69504de4877e1de6776ddc576a9d9c7611d6850090c042fd0c23f88fe7792de33755ceba3adcec44d98eb83b193683810e0878c5d743420d09778ddd87709d997605d652c51e302a30a964d64a984d6ca992a2d35c2a553ce2a5d3f44d6897d4ee897c4fc8809201c80e else 0x70515c87029c096719b10654d0cb43150ca43258d93fbcff23fb0ff63fc5a9c5b45ac75b3dac25871a7c5869a745861a6f64498c55b259625b1595d5b0d95959e18c159d98e563bd60c639960a638977558056b85c955a55abd6ad59e559857d94537959e4978b5df977c5de77771dc6)) else (if page < 6 then (if page < 5 then 0x25fc86d20606b9196851f0d9c2d107ac14a0379ce46e95cc46d79b646cedb3d6d11c996d09d0a6c79c8a6bddc7571e1cff6ad9c4d73b1cf567499d3675199766659986515948710d94a7115c6c70edc664d0d32d4cc933071b57345cc9c525b4dc5171416885a29c07588961e7089c21 else 0x1da47661d947631ccc7241c446fe1ba46cf45e85cb45d45ca1735158171d14c17185c438d85a3360c5961620b8215e48f415a055770111fc555d52154714ff53e94f053814b552a549d524148351cd41a50213fa4fa93c34e652fc4ad12974904f1e3b30e0a3530d1330f0bf62c5ca9b) else (if page < 7 then 0x44e513844d913344c8e3538d0e3938c8e3038bce2d3608d813614d7f35f4d7c35e8d4f3238c8d3244c8b3224c883218c573108b812e00b832df4b7c2de8b592d2cb3d27d49f427e49f227c09ef27b09bf26b099b26288f323c88f623c08ee23b48eb22f88ab226888b21d476d1db0771 else (if page < 8 then 0x21a93f11add3cf1ad923b19613b617cd3f817993d317953be4ee509f25b4df31ff07ff33f86592fd46512fc40d12fb80cf2fa8be82d1cb392ce00c3193c64a0300648158854f15382210868215083c138047811202bde9b7a59e8f45d117c45a517945a11574559154452d14a4521146 else 0x745dd167175ad2741da1a73c5cee73a9c5965b9cc772c1c2d72b98cf6345ca560e98ac72c5ca672891f86641aec6d598b7634da606325bc569655c169555c063195b163095b0630161057e55f0570959c4f0147153954e4352549651ecbaa526cba3520547e2e8946f51ad4674ac086b)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x13c0ec49e54e2538dbe04d09b91423db533ee154854dde9c7a51e917a39e8d7a31e8a7a1de867a15e847a0de8179f9e7b79e1e7479bc03b3f4110649e10a320755eb05ec83a5d555d66c81b7a698dc3c55f1561199cae123a9823301cacb2b7510a443c767635955d72adcf26d2dd18 else 0x36482fb0cf828209e46660975a07576c0526861b3063515bc2b58533005cb31005453e14e000b00ac02a00a40280094024007001a006463518b462b18d8628435cf223478bc33a40dd7336d1b32608b362cd544b4e853c84f25346250c7c4518147a51954644fbd3b34ec854d5475494) else (if page < 12 then 0x5d65753382c95d6df004d257d098255811a00d847b4f11c7b74696f34cbd17f425c0eb00d47ef0b6c05f4d90dd609f93562965d1937e0a6e56e8f32337da7351e145f039c83d20cc67a068082f3461113596818606156f50b6026319842dd7a40a854d8cebc19c083803a42de18840e8 else (if page < 13 then 0x3818bd03ab433534581303361c013aa0231623525f2978ea62ff003c438423004b10a60130bcf125c0bc6a7895312e509b20a58af68547f6560da12086db4d2938172670157b1220885061c2dc2be42d71fdd5560b5431612a84e66ac5a48727945e7a4922633849451f195e069a5a9f else 0x593564b69a9a4f5c19708700d6a46ae97a25c1d7055c25b7d6de5b756ddd3fb655590807e41a25d25a656cd1c906cb59b10a6165359596376cb9b7655656395e7974c5d195d369156ff5bf9a4b6d85103504819605942ed12fc05e2b8c28c1fc8fd62edc0ee428585d1fe18ae3474296))) else (if page < 16 then (if page < 15 then 0x3a90a01848602184565757b82761b301b00390e50284924206c41ae445111243890df0c540472b813822b88ade2ef8bcc0a4019d0664294055910b44302ee0be430f0c6c167055028a098417505cc26e09d015c30f5b6d03d5b6f59518bb62cd6ed05e97955badb055e595d55649649 else 0x20002451fb818f42c909606248271f7539e4f14954251ceab0c694194e95b0b5cf95b43398df425e44ad20781a40604cd506780bd1efcbbb02e425f0414c1318f069334c44b2186461f6ab19ed5859702593193607c82975d1176a4e042ff2ae41832b24eec207c8aa345c18268507cd) else (if page < 17 then 0x298c4d64ccc04a51615b856dc498428939f4c00c4d37984eb43413a64cd1a0c2b351082948ac42b0db6c43990954c9932506a90944d4c15b0a2c304338cad719a866c0c1861c0c150b442e510e64502d41f7c1c34d414494e911b449e93473764cdd51293f046d4fb73a493a24fac4e5 else (if page < 18 then 0x17f8c4c069cfdd53c400c591012d7a61af360b9a1c1355ab74cadb1460b55d04d0533c1348c2c121d0d14245105424d79f4c9182b4ca0cf36da10dc6ba44f16aad0b14cd9c3413bc4ee13b55c61384ed41325a1660bc49655e94574ce0ce95d413294ca84d86a744f260a04ec62c8650 else 0x1e9f1480511131c4c6099850912381ee5638eeb1264505144994c5a958b4607d70a01a9ae408bd64f683933a665814e647486e059974d4cd40690cdcc3f69a022e04b804330200b71301827)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0x206d4006801706020ad40aa813b017e0714081813d00a601fc00281b100b203bc066803f038203b410580eb02920024016810b0026004402780cb01b203ec020823701f203c406f803d01e6032401c8045020a035c00a8259024601240258319000e003c4aa810f005604bc0058047016a006c00c801f else 0xdb81a1041200bc1d2816106c6008419c8023006a00ec0ca804d004a036c0728107053604840b3812d0336033c0a280ff029e0384093817b023e072c08481df024a075412b80fd037a0dc400e834105c6009c13482c1058602640388003)
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xc807201c807201c807201c804101c807201c807201c807201c807201c807201c802f01c807200cc0720084064003400e001001401c801d00b0018019801501c806701c807201b8025001c072011806301a006a0000049000800100f0011008c022002803d0014026002c031010003f else 0x16004c007801b01c8072005c01a00b802a00a007201c806101c80560064072018801f004807201c8072016802d008001601c807201c807200dc07201c807201c800301c807201c807201c807201c807201c807201c807201c804201c807201c807201c807201c807201c807201c8072) else (if page < 3 then 0x1c8072015007201c807201c807201c807201c8072017407201c806c01c807201c807201c803901c8072015c07201c802701c805901c807201c803400e007201c807201c8072001805c01c8072015404f003c05e014c07201c807201c807201c807200200720090051018001300d4072 else 0x1c807201c807201c807201c807201c807201c807201c807201c8072014007201c807201c804e01c807201c8072014807201c803601c802b01c804b01c807201c403e01c803001c807201c807201c807201c807001c8072016c07201c806501c807201c807201c807201c807201c8072)) else (if page < 6 then (if page < 5 then 0x1c807201c807201c807201c807201c807201c804501c807201c807201c807201c8010013407201c807201c807201c807201c807201c807201c807201c8072007007201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807200a406f01c807201c8072 else 0x1c807201c807201c807201c807201c807201c807201c8072011c07201c807201c807201c807201c807201c807201c807201c8072010c04401c807201c807201c803a01c807201c807201c807201c807201c807201c8072017c07201c807201c807201c807201c807201c807201c8072) else (if page < 7 then 0x1c807201c807201c807201c804a01c807201c807201c807201ac07201c807201c807201c807201c807201c807201c807201c807201c804801c807201c806901c807201c807201c807201c807201c807201c807201c807201c800c01c807201c807201c807201c807201c807201c803b else (if page < 8 then 0x1c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c806d01c807201c807201c807201c807201c807201c807201c807201c807201c8072 else 0x1c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c8072)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x1c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c8072 else 0x1c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c8072) else (if page < 12 then 0x1c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c8072 else (if page < 13 then 0x1c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c8072 else 0x1c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c8072))) else (if page < 16 then (if page < 15 then 0x1c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c8072 else 0x1c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c8072) else (if page < 17 then 0x1c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c8072 else (if page < 18 then 0x1c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c8072 else 0x1c800901c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c807201c8072)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x94847e5211d94846652111ce037017809f380dc052027dc052027003de029013801f701780a404f84042019008e1010807402308074032011c202100f8046100f80640230807c03a0118f8476f807c03600fbe02100f806e3a1198e8446e808403a01bb603b00d802ed80ec03e01bec03e01b005db01d8074037d807403600bec03e01d00dc642235c06e017003d701b807c02fb807c02e007ae03700c805f700c805c00fb807c032017c205101080468804401a009a201100780268813c02200fc405e011007c201f008803e780bc02200f9e01f008803ef00f804401f7804401e007f804401e0079e011007802ef008803c017f008803c017880b402200d8403a011006da01d0088036d008803400bd008803400b6804401a00b84032011004c9014804401324032011004d2019008802648044012005a4022009002e4022009002c9008802400f48044012007c8044012007,0xa9c0a860a700a5a0a440a1609e809bb098e09610933090508d808aa087d0850083a080c07de07c807b207840756072806fb06cd06a00673065d062f060105d405a60579054c051e04f004c204940467043a040c03de03b103840358032a02fd02d102a40277024a021d01f101c401970169013b010e00e000b300870059002c0000) else (0x3081640aa049b20570248067081640ae019c205902b812708144092011c205102780468813c092011a784be9e111a701b80bc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00ede04f023803f5813c09600ba484a7481640a2049d2059024811748144092045b20490238026c8144092047d204902381173815c08e007ce049023801e7812408e007ce04f024811f14092045002e28194092045fe03f01b80bff80fc076037fc07603700ffe03b01b80be7612f9d84b676129bb03d80ec0377607b01d80aeec07602b00dcdc25f37094cd80ec03e01c00dc06402600b5b81dc06e017b703b80dc04f6e037013805edc07e037013db81dc072037c405a029008e202f0148047101780b40232f096cbc2532f08fcbc23b2f08ccbc223bc05e02b007cb42532d08fcb42332d088eb01d80bc057d80bc05600bd603b01680afb01680ac017d80bc05a02b,0xaaa0a7c0a4e0a2009f209c4099609680952093c08d80874081007e207b4079e07700742071406e606b8068a065c062e060005d205a305740546051804eb04be04a80492047c044d041e03ef03d903c3035f0330030102d202a302740247021a01ed01d701c101ab0195017f0169013b0125010f00f900e300b50088005a002d0000)) else (if page < 3 then (0xbf847efe11dbf8466fe111fe077037817efa161be84eefa12fbe84b6fa129be847efa11dbe8466fa111fa0750368177f81ec0d603bfa07b03580eff81f40f603bfe07702b80dff81dc0ce037b785a6de151b7843ff81bc09e02fde06702780bff81bc0ce02ffe06f033813f781ac09e02ffe06f03580bff81bc0d604ffa06d03280b7e81b40d602db48546d2117d206502480a74819c092029b084bec212db084a6c211db08466c2111c205f02e8086be151fe05f027807ff817c0ae01ffe05f02b813ff817c0b601ffe05f02d813ff81840be01fc205f027807ff81840be04fc205f02b807ff81840be057c205f02d807ff81840be05bc205f02d813fe81840ba01dfa06102e8157e81740b601dfa06102e816f08164092019b20550248067081640aa019,0x928091208fc08e608d008a2088c08760860084a0834081e080807f207dc07ae07800752072406f606c806b2069c06860658062a05fc05ce05a005720544051604e804d204bc048e0460044a0434041e040803f203dc03ae0398036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (0x3941aa0cd062e6832418a085e5066832418baa0cd0648316fc1760b704fdf82ec16e0affa05f02f01760b2055026bec1760ab01ddd82ac13603bbf05d82ac0777a0bb05580efd817c0b805b82c814c096f705b825c06fee0b705380dedc14e09701bfb82fc16e037bf05b829c06fe20b105782a7ac1760ab045f582ec15e0abbb05782ac117d60bb05682af9c16e0a7043f382dc15e0a7b7057829c10fce0b7054829edc1520a7043db82bc1520a7a104f8274133ba0a104e82576c17609b045ed82ec13e09bbb04f826c117b60bb04e826eec13a09b045dd827c13a09bd90508264113b20a104c825764132097044ec8284132097d705b827c12f6e09f04b821f5c16e09904bdb826412e087b704f826412f9e0af04f823f3c13e08f043e7827c11e08bcd056827411b9a09d04682173415a08d045e6827411a08bc9054826411352099044821724132089043c081fc0fa061bf85f6fe161bf853efe13bbf84defe12fbf84b6fe129,0xb460b170ae80ab90a8a0a5b0a2c09d609a709780949091a08c4089508660837080807d907aa077b074c071d06ee06bf069006610632060305d405a505760547051804e904ba048b045c042d03fe03cf03a003710342031302e402b502860257022801f901ca019b016c013d010e00df00b0009a0084006e00580042002c00160000))) else (if page < 6 then (if page < 5 then (0x4e80766c037320199700bca8056440231e00f8d006c480261c00f0a0058083e41e20e1fb075836c1770107c83dc1b3f20f706b82dfe41ee0e705bf883a41a20b1f107783441630107883bc163e20ef0748347c41de0ed058c041e20ef076f883bc19e0aff1077839c19fe20ed06682b7c41da0e5066f883b41d60cd8083e41e20e9f907883a4153f20f10748327e41e20e9072fc83c41d20e7df06b833c13fbe0db067827f841be0cf04fee835419a09de106e833413bba0db0668277e41b20c904cfc83641aa099f906c8354193f20d906b8267e41b20d7064f883841a20cdf10688334193e20d10678337b81bc0d0067832818c04eee068033c1940c6047013bb81bc0d0067832811c04eee06f034019e0c6047013bc41da0d1066ee833418a08dcd065831411bd60db066832f3c19a0cb045f5833c19a0cbdb0678334197b20c90628227641920c7044ec832418e0c5e7067831c10f9e0c9063821f9c19e0c9063eb833c1920c7,0xb430b2e0b190b040aef0ada0ac50ab00a9b0a860a710a5c0a2c09fd09cd099e096f0940091108e108b208830853082407f507c6079707680738070906da06ab067c064d061e05ef05c0059105620533050404d504a604770448041903ea0394033e02e8029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x6002600e604000c7003001300600200063381800980270100031900c004c0120080018c0057026008002e00c6002b013004001600630015009802000a003180098020008c0318009e04c010003c018c004e026008001c00c7f030012607e0207f03000fc040009fe030012607c0207e03000f8040009f98300080013e0060024c0c0040e00600180080013ce060024c09c040ce0600138080013c80600120080013c0057024c08002ec0057010005c013c0056024c08002cc00560100058013c00540100050013c004981000478009e02000780278009c04981000398009c0200070027800980200060027c506271408901040fd81efe40f3ee077f503af981cfc40e3de06fed036f581afa40d3ce067e5032ef817f740bbb605bd902cea8157440a39a04dcb025e481271c08f62031af017d680b6ac05752029a7013d28096840433e01f,0xa2309e7099e0955090c08c3087a083107f507ac0763072706eb06af06730644060805cc05900554051804dc04a00464042803ec03bd03810345030902cd02b702a1028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)) else (if page < 7 then (0xfe06403000fc0480207e032018007c0240103201800730240103801900c003001200819c0c80600138090040fe06002b80fc0400177e030015c07c02000bbcc1800ae02000bb0015c07302000bb801800ae030010005d9c0c0057013808002ec806002b80900400177f030015807e02000b3f01800ac03e0100059e60c00560100059800ac0398100059c00c0056018008002cce06002b009c04001664030015804802000b30015c0ac02000b8059fc0c005401f8080028fc06002a00f80400147983001500400146002a00e604001470030015006002000a3381800a80270100051900c00540120080028c005702a008002e0146002b015004001600a3f818007e020008ff018007c020008fcc180040011f003000c0040011e7030009c040011e40300090040011e002b808002e011e002b008002c011e002a0080028011ff030013c07e020007bf018009e03e010003de60c004f010003d8009e039810003dc00c004f018008001ece060027809c04000f64030013c048020007b0015c09e02000b803d800ac04f010005801ec0054027808002800f60027808002300f7f030013807e0200073f018009c03e0100039e60c004e01000398009c0398100039c00c004e018008001cce060027009c04000e64030013804802000730015c09c02000b8039800ac04e010005801cc0054027008002800e60027008002300e60027813804000f0073f818009803f0100031f80c004c01f0080018f30600260080018,0x110810bf1076103a0ff10fa80f5f0f160eda0e9e0e550e0c0dc30d7a0d310cf50cb90c700c270bde0b950b4c0b030ac70a8b0a4209f909b00967091e08e208a60877083b07ff07c30787074b070f06c6067d0641060505bc0573052a04e10498044f041303ca03810345030902c00277022e01e5019c0153011700ce0085003c0000) else (if page < 8 then (0x2e816c0377c0ba05bbe05700bf702f815ec815c02f640ae047ba05500add02c81579804f9816eb804f9815ea804f98156d8157e80f4077e80ec03be80ec05bc80a4033c80dc033c80dc053d402bd404b28057d012e50128017280b404b6809400b94052025b4052025ac0473808e5011d500a8016a807402b54032015c805400bd00c80576013b804ea013d803c0172c01a00bd8034017e00d005ce017003dc01e007b802400f50068017a01cb78b1c0f611abff81f80c003f01f0081fc0f306001f8081fc0c003f01cc081f80f306001f0081f80c003e01cc081fc0e006001f80c0040fc07003000f80600207003000e60600207f033818007e0270103f019c0c003e01380819c0c00398138081c00ce060018009c040,0x8b60895087408530832081107f007cf07ae079a07860772075e074a07360722070106e106c106a106810661064d06390626061305f205d105b105900570055d054a0537051604f504d404b5049604840472046004410420040103e303c303a403850366034e0336031e02d50299025d022101e5019c0153011700ce008500490000) else (0xf7079fa83cfec1d60cbef07582afec1de0ebf207503981c80a2f3072f583979c1cbbe0db065ee836c137be0dd06dfb83641afb20d7063ef83641afaa0c504aec835412bea0d906af903681ac0d404979824f6c1afb60d5d706af203501900c50420112f417609dbd05d82b7e41720b7f405e02e01640a404a7a8257d414b4a095f505ef282b414b5a0a5042f282a414b520a5042ea827412b3a095042ea826412b32095042ce826412b8e097043e3822410f1e089043e2829410b8a089042fd03a8157e81d40cbdc0e7d40e7b40d602bde06d035ef034819f9808f981af3808f9819f5819f2808f981975819738197d816c0977c0b601b,0x7b807a3078e076c074a072806ec06d706c206ad068b066906470625060305e105bf059d057b053f052a0515050004eb04a20480045e043c03f303de03c903b4039f037d035b0339031702f502d302b1028f026d024b0229020701e501c301a20181016d01590138011700f600e200ce00ba00a60092007e006a0056004200210000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0xaa808a0420028009550114086005001b441974190048ed474107901cbab83c80e5c506703038a0c0027710175c401d71016dc401b76b07f01fbb583f00f9d58e5fc08db7b60d63ac0d13ab8d0fa20cbfa18cbb8d8bf78d0bf37e8ba77e0ba3740b53698aff3009332608bb17086b0d07f3fc0f46aa02181080060025f810007f03e81b80bc03b01bdf810007f03d01d809e03ef30640122fc08003f81f40dc05e01f00eef811c03f81f40c203b0100074035cc0d6064031c10d1802a812407001900b00227407a01f00f007602a00d7702f81600af053023b3813c090047822810d0007883b01d00d0057c001f20f60788394171ea0e805802a414dc506683273c15e0a2049023c109760a204f826c10c0848f017807c02000f806802d6004001840bc05c02800836418009c04c81e009004000e79037c1a80cf04f824a5c06e01f00c005e02a0134001fc0f407603081780b005001f0082c006102f01700b00500105f80fe07a03b01b80bc03ebf02000fe07a03b017807df20d906483000c004000c6f02f814009f04d025a8812408a0430213e41ea0d5f907a8397cc167f60f3,0xd0c0ccd0c8e0c5c0c2a0c050be20bbf0ba90b930b7d0b670b420b1d0b050aed0ad50abd0aa50a8d0a750a5d0a450a2d0a1509fd09e509cd09b5099d0985096e092f08cb0874085207ee077d074106ea0693064a060105b7056d0531050e04c5047c042503ce036b032202cb024e01f701a0014900f300aa006e004c002a00150000) else (0xb601c00da06a03201300595c07a01f00f007603001780a804c01a0075f816e08003f81e807c03700f805c01f5807a01f00ec06002d015008003a01a0065601b00bc03e01d80c005a02000f807402c00c8003f81e80ec05e01f008003e01a00b56024009203c01800b4054024010004401c00cf2073039019a0bc05d82c015a0a40516682b4144092046821aaa0440120084028012406002d010004401c004f207883bc1c80cf0517c83c41dc0ec06802c36017009f04e826412db80cd05e0274134085b0038010007f030816009e0490107203501980c805a02b0150044012e406a033019004401200500180096d03901a80cc0640117202d01580a8022009002800c0049881c80b405602a004a1e07202d01580a80129402a008803801800a80480140060025bc04401200500180096d01100480140060025a404401200500180095f011004801400600254404401200500180094b011004801400600246c04401200500180090f011004801400600243404401200500180097d03a00f007003201200525e07401e00e006402400a4a40e803c01c00c8048014bf81d007803801900900291903a00f00700320120053d01d282f817803e01e74837905c02c8070032de069a0b005500c0055a602981480260126362fc82b805d7e8ba20ac0165fa2e882a0051978c6a0c00205d22d3828813c02200f5d22d48288045740b4e0a201170237683800c1b68d5e0d606a01580a9b68d620d602b6d836183580adac0d0e0ce0275a82bf82700396a0afe09800c72e38183981c806603272c38b83980cdcb0e060e403271637683900c9c08db20da02d6da35883500a9b60d5e0d402a57e2aa82480253042000fa04001ebab1cb41d406a,0x13a8135112c7124911bf112810ab10140f970f4e0eb40e6b0e220dd90d900d1f0cb00c410bf70b880b3e0af40a770a2d09e30999094f090508bb0871082707dd0786072f06d80681062a05df05940549050b04d904a70475044303f703c503930361031502e302b1027f024d021b01cf019d016b0139010700d500a3007100320000)) else (if page < 12 then (0x7702f81600af055023bb817c0af055029811dc407982f405b6007002000fa06102f016004001d8003e41e60e805c7202d015006e02200c805c014004be04e81f808003e81e80e803e01e00ec05402100edf01f808003e81d00c205b01e00eef811c04e02000fa05b01e00ec04001d9700f806e03001780a801c007aa800a00300123006102480e0032014008e870e283cc0abfc0e006f83681ac0ced620f3dc05e028013a09a04677037819e0cd063023809dc5079830010a040be03f010007d03601840b603c01dd54042802800d55010800a00300138010007d03d01840aa05001e0080033c009004001840bc050027812406002000c804401d55010804f008803c009c0c1e607f037819009f7e01e60ac0164001f40c205e02800f003a0190066af07981fc0be054027dd0079827803dc08d5e0f3ce01e80b7f80fe07d03b01b809e03e01800bc04c01fdc05e028013a09a042f100675c06e03600f807803701800bc05a02a014f903a81c80b7054829fd81dc0e8073833c1920b7054819bab1c0c0d40660327202d015804401900a8048014006b704001fc0dc06b01f00f007603701800bc0356e08003f81e80dc03e01e00ec06e03001780a80350007f03d01b80ce03e01b80c80520168c82a010007d03d01b007803801800a404c008f406c01f00ec06002d01500900357f04001f40f406c01e00c005a02abf02000fe07303700fb241520a20490228113c40be82a00d003801800a404001900471023e0a803400e00600290100064011aa0cd05e028013a08cae04801b80a003e01b80c005e029010006402200eae03700f807803b01800bc05a0240070032300f907b03a017009803c01d407002000c805ab812006e02800f807603001780b404001d008803b761abf8019a0be05c02b813c09c030010003fd58e060e403f81bc0c804fe80717037813c05f5007603400f806e03201800a404c02400b7e02000fa07a03a01b007c03c01d80a8035c80d40660168094044012005001a200900278124060029010004401d5007403400f007003201800a404c02400a7203501980520250110048014006,0x183717ee17a51775170416c7165815b3154214c41460142e13d713a5135c134412fb12a5126811f711c511861109106510190fcd0f9b0f2b0edf0ead0e880e660ddc0d930d7d0cf30caa0c3a0bfb0b8c0af50a5109d4093c08cd085c081207c9074b06cd068405e0055604be041a04020385032c02ed026301d9016a00f9006f0000) else (if page < 13 then (0xeac70303e81b40cc02d8003e81d00d603b01800b40497e07f02000fe07d03b01ac07c03b017f1025812801800bc05a029008803e580ac03e819407803001680aa5c03e01b80c005e02a008801f880f107202b4126028e806c03401920c60625f81fc08003f81e80ce03e01b80be5c0ae01f00ec06002f0130044017c407c839415a093b401e00e00690330190091c405702000fe07d02780c005e02000fdf810007f03e819c07c03b01b80bef812805402000fa07a03280f0070030014809a50072035019006e03001680a402400a0040012f808003e81cc0b803c9600f0076030016809002200b8f00f806e02000f8068022007bf03f810007f03e81d80dc03e01df2035019006e02901380480140049601f40d603c01d80c005a0248c02600b005701b80a4040019008ca015003801800a404c011002f8839416e0af054df02380fc05d827010007d02e00f00760250100076c008003f81840b0049010007c0237c07e02000fe07d03a01b007803b8f02780fe05701f00dc04001f00d6c02e014009904b0252000f907903c41dc0e406803341600a29402a00ce04901c00c005202400cf9035019e0be051028013e09d0490213c81e20ef07202bc1455c090037014007c03001780b4040011007002f880b3f206a033c17c0a004f826812408e00f554088024010805002781140600200088023c419e0be05782a814c09fcf051027c12408f04247813c06102780f804001f00b0047801b80c005d8274130094048023004001ca482a00d005801800a40400190045402400d006102480e006002900c804401d8009e04c02400c2040010d402400d005001c00c0052024010006402200e9403801900a804801a00c003801800a4048019e2024c1033c05e02c00f806e029010007c0320110074b807c03701800bc0540290075601e807c03b01800b405402000f8074023c40b082b815003001780b40520118003c41dc0ec06802a7c41d00b705782a4149c08d5e0da06b0353a01bb40d4066032702358f1018a0459701b807c03701800bc054029b4c09c00e5a604c00635813c09804b821bb81d00e706b833c16e0a6f107682dc15e0a9,0x1890184417e1176316f2168e162a15e01597152614b51478142113a31332129a120211b8115410f0107f10100fac0f3b0ed70e9b0df60d850d140ca30c5a0bdc0b6b0aee0aa50a0e09f8097b08ee0898084f07de075406e306590603056c04d404b1042703c3033902c8027e023501f601b7019f017c011800f300ce0092003c0000) else (0x7402e01600a90530223a01700b00548290111ec0ee074039c18c0a6f407603a01ca0c405276034019a0ca0620233b01b80d00668310119d80dc06803341940c4ca055026811c08c045fd03b81d80eb06502ab001620ae05602a0121d80dc066832818808cdc06803341940c40467603701a00cd0650232000f907b03d01d00b88003e41ec0f406c02e3e41ec0f407403601710007c83d81d00d805c5f010007d03d01b00b9f40de06e036c19409ae006c83581a80c804c5280b404e026012c0152803400c00520260046f02f813e09a04b023bb817c0b005782a814d0007883b81d80e80584001e20ee07603a01a1e20ee07603a01a00b0fe070037c1b40d604f4b00d803001680a8019d00d80680324188088e806c03401920c60446c02e013209604a0222000f107603a01a00b08003e41e80e806c02e3201300900448218109b00b80500264128088e0060028413c09c0486f02f814009f04b023af814009f04d025811d900a804c0240112086e805c02c01520a60527602f01600ad0520233b01780ad0550290119d80bc05802b41540a4f907983c41b00b7bf03f810007f03e81ac0bc04f01f6b106a81fc0c205f8c01d40b002000c80222009002800b404001100700223c09e02f00ec04001f00b003aa0120068027812407003001780a4048020008d5400f804401e004e2030012607d02f0082c20bb04e02000fa06101d808003a00ce2024c040019bf02000fe07a030815c07c037e060f2011d7e049807402200d0035f810007f03b01840b603e01df1013a093fc04001f40f406c02a80f0070032012006758824ff810007f03d019c07c03701800bc055fc0a804001fc0f406701f00f006e03001680a805200c,0x138f134612fd12b4126b122211d91190114710fe10b5106c10230fda0f900f460efd0eb30e690e200dd70d8d0d430cfa0cb10c670c1d0bd40b8b0b410af80aaf0a660a1c09d20989094008f708ae0865081c07d3078a074106f806bc064b060c05c2055e04fa0463042403da035c032c02c802a3025701f301d00146012e00b10000)))) else (if page < 16 then (if page < 15 then (0x7202d015804401d00a802800d7e03f81d80dc05b02780f807718034812408a03801000640291802480e004001900b00523006102b80dc04001900a7c839c1b00d006783241119e0c9053025811c088043c700fa061010007402800ce0050827c0c004000e00629006802c014009204400443809c02e00f003c014006b701c00de06a033013805d5e030017c0b4056027007aa0070030014409c04c0245200d0058028012408c008a401a00a004902301100117e04001fc0f407603700fafc08003f81e80d206701f5f010007d03d01d00b803cbe01f40f407403601700792e03700f806002f013003a1804c016007001a00a00258010006102f01600a0020b002000c205e02e01600a16004001840bc05c02c0082c008003081700b00500104a00d003801800a404c0249601b007803001680a80492c01e00c005a02a01200325006801c00c00520240044a007003001480980480089601b007803001680900191002800c002200e0060022fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017807c02000f805801d1e02f00f804001f00d003a5c03e01800bc0540260074b80dc03e01800bc05400e880140060020008803801110018008002200e00600223805c01e008003a01a0064400a0030010004401c00c8c016007002000c80500111801c008003201600a00223803c01000740340140064700b803c010007402800c880140060020008803001130038010006202e01600a3e41ec0e506c03241711602b00780300170034001f20f607a0324171d00d8066832418c088f406e03601aa0c404a6e02f014009d04d02537017809d04d02501191802c008003201600470030014209c04c0242f014009d04d0250119fc0ef075039819c0aee0060028413c09804857027812008f045021b10148094046022010bd00b80548298148088,0x151314b1144d13e91392133b12e5128f123811e2118b113410dd1086102f0fd80f810f2a0ed30e7c0e250dce0d770d200cc90c720c1b0bc40b6d0b160abf0a680a1109ba0963090c08b5085e080707b00759070206ab065405fd05a6054f04f804a1044a040103b7036d032402db0292024901ff01b6016d012400db009200490000) else (0x8003f81e80c205702300f806e019be81e807c03c01d80c005a024005c001fc0f406102b814007c0370100067811abc23006102d00dc0400190045f010007f03e81840aa03bbe02000fe07d030815407803be204a023005801800a40400190044780c205701f00dc04001f00d4600b005501b808003e019e046af02d01580a9c08d860d502d015b800fe07d03d01840b005701f00dc04001dfe05b82780fe07d03080ec06e02000f8076fc08003f81d80bc04f01b80be5c07f03580f806002f015003b43838019c09303f817f57824c0fe06102f8152000f1076034019e0b0057fb83c81c00d405f028013e096049023b141700a004c825810b2805401a006e02f01680a6f808003e81e80ca03c016df01f808003e81e80aa01de202b805e02d00f80740231c03e815407802000e806a5003701800bc05a0290044600b0037010007c032008f906482a414c0a404400a25003701800b40520260044b007803001680a8022005b7054828013a09904380625004901c00c005202601247007802000e8068022005880124060020008803801929023009802c00e004001e5207603701a00ce0460134bc0e805c02c0154088014bf81d80bc05802b811802d7d03d01b80d806b02500aac007f03e818409e01d008c700b803b010007c03a0148e01f40b603b01000740290007c83d01b00c9054fc83841bc0dc0680283a01700b0054829010fca0cd05e02b415408ce706482dc1520a40447101f20c905802a41331a02d007803801b0054b007602f01680a4019c406f027c12608edf04c025c11fc4067813ff01760ae04001f40f406102f014007c03b01800bc04c02000e803bf81c007f03e81b80c205e02e01400760370104a02300b705401a006e0300148080032008fc04001f40f407403081700b005001e0082000f107703a01a00c005702a0120030b083f010007d03d017007802000e806bb01b80bb05802b413a08c01d80b00392f07e02000fa07a03600f006002d0154bc15005801c00c005202601000640110007c83c41d00d806802e01600a28f017807c037010007c034019,0x17e817781707168a161715c0155c14eb1487143013f113b21328129e123a11d6118a113e10e7106a10210fca0f730f1c0ec50e6e0e170dc00d6a0d130cbc0c660c0f0bb80b610b0a0ab30a5c0a0509ae0957090008a9085f081607cd0784073b06f106a7065d062005f105ce04f6045f03d4034a02cc024e01d1015300d500640000)) else (if page < 17 then (0x38817e08f02000fe06102d80f804001fb002000c205c02a81240400118083e41e40f1070035019e0cd06483001520a204f824812004e9401e00e407003501980c804801800a404c0220090044014004ed46af03901a80cc064f9074034019a0c904c8217a01b00d00668324132085e046af08c01840b40370148080032011bf03e41e40e8067832416e09f04902000fe06102d80f8077ac40b405602a5a607703781a00cf06682f81760a204f82480fa06102e813afc03c41d00cd05d82e014409201600a2f812c04001f40d603c01d80c005b7c09403f010007f03e81c80e006a033013009203c01d80e006e03001780a40237402fc17c06f034019e0cd05f02ec14409f04902000fe07d039818409c03e01e6b103f81840be0548083e41e40f1070037819e0cd06483001520a204f824812004e8083e41e40f1077833c19a0c9054828bab9abc2fc16007c83c417008003f81f40c205e02b015007c020eae6b10bf02000fe06102b015007d74014409e049007b811abc2fc17c0b003f01f20e805c02000fe07d03081580a803e01d80838b1abc2fc17c0b003f01f20c905c02000fe07d03081580a803e01d8083e41ec0e806a8324171d58e2e17c07603a01a00cf06683241760b805902b410a08003e81e80d406601e75635785f01f80f1076833410007d03d01a80c205602a00f0077dc0de068033c19a0c905f02ec14409f049021009ddc0de068033c19a0be051027c134092042013a5010007c836017007501c00c0052008fc04001f40e806102f016c0b005001e00ef811abc0c205f02a013e2004f018008002200c0044700b803c01d808003e01d0064780c205b01f00ec04001f0076e03600ec06e03001780b40536004001f40c205502801240410007d030816c0a003e01d808003e0168f01840b603e01d808003e016e203f813c08003f81e80ae02000f803a7010007f03b01840b603e01d808003a014e203f813c08003f81e80bc057010007c01dc08d5e17c07e02000fe07d03a01840ac03bbe02000fe07d03601700777e04001fc0e605e01f6c02dc13e09d04cf1015009001800b405201d00c804401dc408f01fc0b602000f8066fc03c41b00d00648318032011004eaf07003500fe05f02e815009fac41c00da06b018358835c0b4054c6e0c002065f064012344833809d7e015802cbf00a80146db07001836d83680b5970180040c680b601b63405700bb5883581a805602a6d907003680c005ae205fc07c03001780b4052011,0x1c4e1bd01b6c1aa019d41988193218dc185c179d176b16aa162a15b914b913b7137812ac122e116010ed10ae0fc60ede0e950d930cc50c210b8a0b0c0a820a3609df097b091708b5085107d4077006f2066805dd055004f904af047303f5039e032b02c502860254022f020a01e501c0019b01760151012c010700e200a300640000) else (if page < 18 then (0x3811abc0277e8ba20f106683241760b80510248058028be04a01e40f1073033c19a0bb057828810007d03280f00700300148023e41e40f1074036019e0cd06482ec16e0af051024811c08b02700df811abc0e76a0aaa1c409b03e41e40ee07403801a00cd064830015e0a20490240110070034819009003e01c0098044018009002800c004e203e41e40f107783a019c0cd06482bc14408888014009e0300148080022007ed4703f907603a01ca0cd06482b7e41dc0ec074039c1b00d006783341920bb05b82b4144092f907903c41d40e90516b10b002000fe07d03081780a80490100046000f907983c4153dc0ec06d834019e0cd062023809df20f1073833c1920b7057f903c419a0bb05b82bc15a0a20497c83c41ca0cd042fc83d01dc0e806b833c19a0be05b82c81620af0277c83b81d00d7068033c19a0ca06482bc1440920277102200f907903c415e0a905100c0040011eac7030bf05f010007f03e81e80d404f01f00f005a0278f017809e03e010007c02c011bf05f02000f907402e010007f03e81e80d804f01f00f2fc17c08003f01f20e805c02000fe07d036013c07c03c01ddf810007f039813c07d7c07e02000fe07d032811407803be203f01f20f207883ac1c80e006783341900c005702a0144090ee06f034019e0ca0570288124090046821009df20f207703b01d00e4068033c19a0cb05b82a4144092ee06f034019e0ca043813afc17c09403f816e08003f81f40d605c02480f807803b01c00dc060029f907b03a01aa0c505c7102f80fc07c83c81e20ee074039c1c00cf066831015a0a204902000fa07a02700f3880f907b03b01d00d506803341880b1056ca00ce04901b80c0052011f9078839419a0c9054fc83c81dc0ec07583a01b00d4068033c1940c905d82dc1640b1054828812408402700eff01f20f207883a01cc0e4070033c19a0c906002b81500a2049024009dc407883bc1d60e406e03501a00cd0644b80fe04f01f00dc06002f01480465c06e02780f806e03001780a402355025c12808003c41d00d006002b807c03b01c00dc06002f0148047b018a0bc05682a810b2803401240600290130046fc10007f03e41e20e806783341800b805702a014409004001fc0fa03e01d80c25011007702f815e0aa034014009203001480800230007c83c41d00d8067833416e0a28003e41e20e806c03341760b705782881252808c02dc15007701c00dc06002901000640235e0a204f824811e084e060e403901a80cc064f907903b81d00de06a034019e0cd06482bc144099049013afc12807c83c81d00d0067832416e09204001fc0c205b01f00ec06e03001680a7880f907b83c81dc0e4057828811df20f207703a01a80d0067833416e0a204f824811c04ef207703501a00cf066832413e092047013ac008003f81840ae0490100047e41e20ee06802dc15e0a994019409203801800a4023e20cd06482ec1700ad054828812555025c128057019407c03b01c00dc06002f0148047880f9074032415209904a58010006102f0154040015,0x22a2227d21f0210a2032200d1e7c1de41d801d681d121c541c0b1b7e1b411ad11a7b1a0b19cf192b188717fc174816e416321573152914b813ec135512a4124e1168111f10120f870f300ee70dce0ce90c6b0bfa0b890aae0a650a0e090e086907f8076d06d5068c0640058204820411036002d60272021c01c5015500ae00570000) else (0x5540e204601e60e106002a0142058024810006e03001480980320110057f03f01f20f2078838419a0c00510047880fc0600278126040008f101800ac04f02700d005e027812408003e01800a4040011fe04f02480f806e02f01480800236009e030014808003201400880330015c0ac0540100062011c806002b01500680278120080038018008003a019008d540e2046015004901800a404c02000e806402200ae203901a80c80628212000fe07c83c41ca0d0067030015c0a804800c3880fe064030015c0a804001fc0fa04f024010006002000c80478812e064030015c0a803f813c0900400180047f81f80f907883341800a20208046000fe07c83cc1c2099bb050027412808c045e682ec14009f04e8253c81a80cd05d82dc15e0a2050027c13a092f1075837019e0cd046554088014009e03001680a40400110027c83c41dc0d006682bc15b2c01e00c005e02d01200440170007c83c81d40e8073839016e0a90447101e60f106682bc15a0a2f207703501a00cf066832415e09f049013be41aa0cd06482762003001780b40400110058023880f9074032415209d04cdd22bf83e41e40ee068033c19a0c9051024811c04e0110078039c08dda11007c83c81e20cf06682dc1520a20490138092030010004401c008be05b827c13a09a04c823b880fc07c83c81e20e906783341900c005702a0144092048013b811bb4aa812e08803e41e20e8068030015c0a802480f807603001780980400110025d007c83c81dc0e807203801a00cf06683241800bb05b82a4144092042013806e02f008803efd03f01f20f2078839819e0cd06483001760b705902b81500a2049024009c03701800b0051f20ee074039c19e0c905b829a2005002780c005a020008802e2004f02480c0040011003d5409603a01700a901e00ec06002d013804401200497013c07c03b01800bc05a026880140060020008803800b55025c110057013c09203e01d80c005e0260100047c81e20e806682ec1700b705682a4144092,0x16f3160b158e153714781409139a1344129311ec11a2110a103e0fa60f360eec0ea30e5a0dd00d870d070cb10c4d0bcf0b780aee0ab20a4e09f70929083407de0712060304da03b1034e02ea029301ec01880131008a0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1195 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<7839 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank) i else 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000010000000008000200000001000001020000000000000000010002010081024002020400
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7840 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7840 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7840 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7840 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7840 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7840 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7840 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7840 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7840 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7840 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7840 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7840 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7840 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7840 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7840 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7840 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7840 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7840 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 43, refAt (1152+i.val)<7840 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1195) : refAt i<7840 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<7840, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1195) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7840, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1195
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29f0072c03d401cb06bd0072c110401c9023b8277808ee09d6023b81b6808ee06e6023b8187808ee0232023b807a808ee021a0792811bc0034046f03d9011bc01bc046f078504564032e09d600cb81ec8032e04f600cb82778032e00e200cb849d8032e04ea00cb8065808de05d202378274808de068a023781ab808de06ea023781c6808de06fe02378477808de001a02378037808de018602378082808de0c1e023783c2808de09be02378336808de09b602378294808de09aa02378268808de0a4602378266808de0a0a023784aa808de009202378481808de045203868065c09ec019700710065c24ec019702750065c032c046f00cd011bc08a4046f00d701a6408a609da02298225808a60c7202298278808a6044a0229848b808a61142022983c6808a60ad602298242808a6049a02298254808a60d7e02298233808a60dda0229836c808a6089a0229821f808a608be04488076c091401db02270076c093401db06bf0076c23b40dd900df813a8037e01be00ed8113803b6048a00ed83c6803b6056200ed8277803b609d600ed8063803b600e200ed849d803b60f2e00ed84a0803b601de00ed814f803b601da022981aa808a6069e022980c8808a602320229807a808a60972022980c681d4a01db02750076c089c01db02450076c1e3401db00ef0076c13c401db044f0076c03b401c900ef8278803be089e00ef8276803be089600ef83c1803be0d7a00ef836f803be0dda00ef812b803be088a00ef8130803be033e00ef8355803be03aa04748076c003401db09230076c13bc01db04eb0076c031c01db027f0076c0f6401db027b0076c13c401db02750076c0a7c01db022b0076c116c01db02350076c03b401df07f30077c1ca401df00790077c09dc01df08410077c09c40c5900ed807a803b6023200ed804b803b6025e00ed8457803b60ea600ed80c880dca01cb000d0072c13bc01cb04eb0072c031c01cb03d90072c13b401cb044b0072c13c401cb036d0072c01bc01cb08af0072c025401cb009d0072c1e1401cb08410072c1f1c01cb07430072c0a7c01cb02710072c0d7c01cb02850072c1b7c01cb024f0072c1aac01cb02610072c075408e900df813d8037e00e200df849d8037e04ea00df80658037e019a00df806f8039601ae034c806fc245c01bf0225006fc13b401bf08a1006fc09fc01bf044b006fc13c401bf078d006fc15ac01bf024d006fc12a401bf06bf006fc119c01bf06ed006fc1b6401bf019f006fc08e401bf043703164035e09de00d782758035e018e00d781ec8035e09da00d784058035e09b200d781c08035e0a3200d781c28035e01ee00d780c88035e020a00d781f08035e02ba00d782ea8035e10c200d783a98035e092a00d780978035e0266089c8066c09d4019b00f30066c033401af0355006bc0d2401af034f006bc00bc01af0191006bc04640ba500cd80798033609de00cd827580336018e00cd81ec8033609da00cd84a68033606da00cd81b980336032200cd808280336023200cd80ae803360ac600cd824a80336025e00cd809982272019704ef0065c13ac019700c70065c13b40197044b0065c01c40197093b0065c09d4019703790065c0df40197034b0065c06440197000d0065c24fc019703770065c245c019708a10065c22940197029f0065c05ec0197018103f9401c6127600718405801c609b20071826e801c604d200718114801c612a60071822c801c60bc6007181a0801c605c6007181ca801c60722007182e2801c611ca0071849c801c609be007181a9801c606020071826d801c60a520071826a801c609a200718291801c6099a00718282801c608fa00718160801c6058600718279801c609ea007182ee801c6094a007182f3801c60b920071825d801c6019a00718065801c60b9e0071806b801c600e200df81488037e014600df80528037e06e200df81b18037e049e07dc806bc0a0c01af0065006bc01a401af032f006bc0c6401af023b006bc08dc0f51007182e8801c601e6007182f1801c609be0071826d801c60a520071826a801c606a600718006801c607b600718405801c609b20071826e801c60b8a0071815a801c608e60071813a801c60c6a00718024801c600f200718077801c600e200d781b88035e04a600d784968035e0b9a00d781e28035e0e8a00d783208035e0f8200d7806f8035e01ae00e5844c803960e1e00e580768039601ca03a581d2817aa00e300f30038c003400e302750038c18d400e300ef0038c01e400e300490038c174400e303db0038c0ad400e304730038c11fc00e303d10038c1a6c00e306410038c1f0400e300d70038c226400e300710240c03b4090300e502eb411fe001a047f81ed811fe0ef6047f8394811fe114e047f814f811fe00de047f83538202208fb02e3023ec116408fb0341023ec178c08fb04df023ec136c08fb0529023ec135408fb04d1023ec148c08fb04cd023ec141408fb0269023ec239408fb0353023ec003408fb03db023ec11fc08fb047d0240c08a4090304eb0240c13b4090304ef0240c13c40903044b0240c1a9c090303e10240c17dc090307190240c0a7c090302ab0240c12ec090305c70240c249c090301f50240c1734090300a50240c17ec090303c50240c1d140903007b0240c02440903065d0240c2514090309550240c01a4090303190240c08dc090304810241c0194090701b90197412060906048182408255e03e6095782f08255e05160957813881d1a12ab072904aac1c3c12ab03b704aac00fc0bd5094582768251609d6094581a982516001a094581418251612aa0945805581c3a0b8f04eb02e3c13bc0b8f00c702e3c178c0b8f04df02e3c136c0b8f052902e3c13540b8f04d102e3c0d4c0b8f000d02e3c202c0b8f04d902e3c201c0b8f00a302e3c01bc0b8f06d502e3c01ec0b8f009d02e3c22bc0b8f066d02e3c14640b8f095502e3c25140b8f031902e3c08dc0b8f07a902e3c08ec0b8f05c704abc01940f95094580348251212ab04eb04aac255406a5) (ReplayFast.packedGroup 3 0xef011dc0a7c04770785011dc19b4047708ab011dc01ec12a900e581a68039606d600e584058039609b200e5828c8039609de00e5827580396018e00e5827680396089600e5818980396076a00e58072808ee053e023b8080808ee01f6023b836f808ee10da023b815c820c201cb000d0072c13ac01cb006f0072c0f6401cb04ef0072c1e1401cb07290072c01ec115500df813a8037e019600df81138037e048a00df83c68037e056200df80768037e09de00df82758037e00e200df849d8037e01be00e5811d8039601ca025781aa8095e069e025781858095e02320257807a8095e021a07928072c00bc01cb04ef0072c13ac01cb00c70072c13b401cb044b0072c09d401cb02370072c166c01cb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x275006fc032c01bf00ed006fc089c01bf0245006fc1e3401bf056b006fc13ac01bf03d9006fc13bc01bf0071006fc24ec01bf00c7006fc037c01cb03810072c0dac01cb08150072c0d3401cb033d0072c0e1401cb02db0072c01bc01cb04db0072c003401cb01910072c14a401cb04d50072c134401cb05230072c133401cb05050072c03940477) (ReplayFast.packedGroup 0 0x1bf))))
def a0 : List (Nat × Nat) := [(56,0xfe07e03e41e20e10668300144011), (101,0x38810007f03f01f20f207883341900c005702a01440920180080032011), (102,0x3880fc070030015c0a803f813c0920400180080032011), (107,0x7101f80e0067030015007f02701240800300148080032011), (111,0x38810007f03f01f20f207883341800ae054028812407f0180080032011), (118,0x2000f9078839419a0c906002b8150090), (119,0x1c408003e41e40f107783a01c80d806803341800ae054028813a090), (276,0x7102000fc07c83c81e20e006783341900c005702a0144098049024009c030), (283,0x5401b80b004f01f00dc06002f0148080032011), (1194,0x55408c01600700370100064014008)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd981af8036607c200d981e2803660e8a00d9803d80366012200d9832e80366065600d9801e803660f9600d98411803660ef200d9807e803660b6600d980138036600e600d983dd8036601b2062480f1c094c03c701a500f1c18cc03c7021f00f1c088403c701cf00f1c08fc096900d7806b80dda038b04ef00e2c13ac038b00c700e2c13c4038b04ed00e2c032c038b08df00e2c01c4038b093b00e2c071403c7035500f1c0d4403c7081100f1c0d3c03c7034700f1c0f8403c7015d00f1c064403c704f700f1c135403c7011900f1c03d403c705d500f1c1fec03c7052900f1c136c03c704df00f1c183c03c7086d00f1c041c03c7079300f1c127403c7014b00f1c051403c7017500f1c1f540b6901c582768071609e201c580658071603ea01c5813d80716089601c5831c80716001a01c580e28078e044e01e381228078e095601e3844f8078e049a01e381258078e053e01e381158078e0c7a01e3823a8078e03a201e381308078e0e3201e380f48078e0df601e382228078e088e01e3813c8078e085a01e381048078e041601e383878078e0c0a01e380248078e108201e381388078e0e0601e3844d8078e091201e380eb817f2038b000d00e2c13b4038b04f100e2c032c038b01f500e2c237c038b007100e2c24ec038b01c500f1c0a6c03c700e500f1c0a7c03c7089f00f1c0aac03c708e900f1c096403c7025f00f1c076403c705ff00f1c1b4403c7027300f1c0a1c03c7073100f1c01e40da900e580068039609d600e581ec80396101600e5826c8039609ba00e580728078e03c60257808c8095e0476025781a18095e09ce025781c78095e05ca025781be8095e06ca025784778095e0c1e0257826f8095e09b6025782948095e09aa025782688095e0a46025782668095e0a0a0257812b809a600f60269803c809a6121a0954812bc003404af04ef012bc13ac04af00c7012bc0f6404af04ed012bc222404af07f3012bc22e404af07c7012bc05ec04af0877012bc02b404af0145012bc05840921023b8277808ee09d6023b8063808ee07b2023b8276808ee02ba023b80c8808ee0ea6023b824a808ee025e023b80998227203c7000d00f1c13ac03c703d900f1c13bc03c7080b00f1c136403c704dd00f1c164c03c7038b00f1c0b7c03c7038900f1c0cfc03c7052100f1c0de403c7035f00f1c0f8403c704f700f1c0f1403c701e3011dc2224047707f3011dc22e40477008d011dc19540b6901e382778078e02ba01e381f08078e04fe01e382758078e018e01e381ec8078e04f601e382788078e09da01e3813a8078e00f601e380c08078e00f201e380b68078e0e5201e383508078e0e1e01e383908078e121601e384868078e04ee01e380f1808ee015e023b8138808ee0c5a023b8248808ee0546023b80a5808ee0cfe075880f1c047c03c7012302d94039609de00e5827580396018e00e581ec8039609da00e580728078e023201e380f1808ee04760257818d8095e02ba025780c88095e0ac60257824a8095e025e0257809982272047703b5011dc17a40477094b011dc04bc0477001b011dc1ec406c901e381be8078e06b601e381888078e07c201e380c88078e003605ca80e2c0034038b04ed00e2c13c4038b00cb00e2c07d4038b08df00e2c13ac038b03d900e2c09ec038b044b00e2c13bc038b007100e2c24ec038b080b00e2c037c038b02ab00e2c090c038b08e900e2c1684038b063d00e2c092c038b01d900e2c08ec038b01c500f1c046403c700f500f1c078c04af0105012bc040404af00fb012bc0df404af037b012bc13ec04af035b012bc0f8404af015d012bc064404af04f7012bc137c04af07d5012bc183c04af086d012bc163c04af010703c94078e04fe01e380068078e04f601e3813a8078e03c6025783148095e04e6025782fe8095e050e025784538095e00f60257803c8095e0266025782f48095e0e42025782498095e04ee025781388095e0546062c80f1c0df403c7035b00f1c064403c703c500f1c1d4c03c7013303a24071609e201c582278071603b201c580068071609d601c581ec807160b4201c582768071603ea01c5831c8071609de01c584058071609b201c5826e807160b2601c5813a80716071601c581c4807160a4201c581bc8071606be01c581f08071602ba01c5827b8071601e601c581e2807160c4601c583128071600f201c580718071604e601c58016807160e4201c582fe80716065601c5813880716039e01c580f180716037201c583598071603e601c5823d807160dce01c58378807160dee01c5815180716038a025782448095e0c1a025782138095e0ec2025782248095e019e0257815b8095e0cfe0758811dc0034047704ef011dc13ac047700c7011dc13b4047704f1011dc07d4047703d9011dc09ec0477044b011dc09d40477070d011dc08ec04af02570134c03cc04d30269015ac0414056b0119015ac18a4056b062b015ac253c056b0273015ac1db4056b0893015ac17f4056b060d015ac1b8c056b0287015ac073c056b01e3015ac1114056b0447015ac229c056b06b1015ac1acc056b0079015ac1284056b0721015ac09c40e0502698006809a604ea0269818a809a606be026981e2809a6003602698311809a600f20720812bc09ec04af0275012bc1c3404af0797012bc13bc04af04eb012bc031c04af04ed012bc13c404af01f5012bc0f6404af029f012bc039404af0119012bc18a404af094f012bc09cc04af05fd012bc078c04af06b5012bc1acc04af0463012bc07040bc9023b84a380c4201cb03150072c0d7c01cb03b50072c006c129500df82768037e089600df82788037e095600df844f8037e049a00df81258037e0c7a00df823a8037e03a200df81308037e0df600df83728037e08ca00df822e81b62019704ef0065c13ac019700710065c24ec019702750065c032c01bf0227006fc091401bf00ed006fc1e3401bf02b1006fc15ac01bf00df0072c0d5c01cb03750072c0e3401cb03870072c030c01cb002f0072c03d40b35) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd981e28036602ba00d980c880366052600d98343803660ffe0804806bc003401af04ed006bc13c401af01f5006bc237c01af04eb006bc0f6401af027b006bc202c01af00d7006cc089401b30253006cc037c01b302ab006cc090401b308e9006cc167c01b30211006cc076401b301e3006cc0364041702090105c0414041701010105c03ec041704fb0105c0c9c041704df0105c208c10d9020980068082607b20209813a808260c56020981048082e01ee020b83148082e0ec6020b81398082e052602208104c0f640413035b0104c0c9c041303c50104c1f2c0413007b03a240366001a00d982758036607b200d982cf8036609de00d9813a80366071600d9816f80366071200d9819f8036606f2) (ReplayFast.packedGroup 2 0x35e09de00d782758035e018e00d782788035e09da00d7846f8035e07b200d782de8035e101600d7826c8035e01ae00d9811380366048a00d9825580366113e00d9815780366049a00d9812580366045e00d98115803660c7a00d9823a8036611c200d980e88036604c200d981ae803660a3200d981c080366070a00d9837d803660b86))))
def a1 : List (Nat × Nat) := [(101,0x1c408003f81f80f907903c419a0c005702a01440920180080032011), (107,0x1c408003f01f20f2078838019a0c005782a014409203f81380800300148080032011), (111,0x38810007c83c81e20e8070034019a0c80578288130092), (114,0xe203f01e40e006403001580a805102480fe058028013c0800300148080032011), (226,0x38810007f03f01f20f207883341800a805102480fe04f0180080032011), (241,0x7883981a00cf065032017c0b705782a813e04e), (260,0x77034019e0ca06403001580a804f01a00c2058027010006e0300148080032011), (285,0x1c405401fc0fa06102f01600a00300148080032011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2098387808260156090680e2c13c4038b00cb00e2c13b4038b044b00e2c091c038b090100e2c0a24038b063900e2c13ac038b01c50104c0824041b08b70106c083404b3029f012cc1af404b306df012cc110404b30445012cc121c04b301e5012cc078404b30261012cc098c04b307c9012cc11d404b3045b012cc168c04b30267012cc076c04b301c300f940836048e020d8278808360196020d8276808360896020d848080836038a020d810480836116e020d81138083601ea020d808c8083609de020d827580836018e020d83cb8083604f6020d84058083609b2020d826e8083604ea020d812b8083604b2020d82738083606e6020d847780836005e020d80a8808360102020d8307808360b2a020d83998083609be020d818d80836012a020d809b8083601e2020d826d808360e56020d82498083601d2020d8075808360a52020d8138808360546020d814980836052e020d826a808360c5a020d8374808360dce020d8398808361042020d822180836041a02698125809a60f460474812cc1e5c04b305c3012cc046404b304ef012cc13ac04b300c7012cc0f6404b3027b012cc13b404b3044b012cc0aec04b3015d012cc064404b307fb012cc1d4c04b30495012cc04bc04b3018d012cc05d404b3041f012cc0ae404b30159012cc02bc04b308cf012cc13dc04b30597012cc19fc10590257808c8095e06ca025781ac8095e0322025780a88095e0ea6025780c6812e2041304ed0104c112c0413080b0104c077c0413029f0104c0414041301010104c03ec041306bd0104c1b7c041304fb0104c121c041302630104c201409bd01df807a8077e09de01df82758077e018e01df80ef80826001e020981048095e047e025781b98095e005e025780a88095e0102025783998095e012a00d6811fc0464047f04ef011fc13ac047f00c7011fc13b4047f015d011fc0644047f0563011fc1254047f012f011fc02bc0e1d0209807a8082602320209813a8082606ca020981ac808260322020980178174a03bf00f500efc046403bf037d00efc0da403bf035b00efc064403bf002f00efc054403bf008100efc1d4c03bf013703994071609de01c5827580716018e01c5827880716019601c5827680716089601c5812380716120201c58144807160c7201c584058071609b201c5826e807160b2601c581c580716071201c582908071606be01c581b68071607c201c580ae8071609ee01c5804080716005e01c580a8807160e6601c5804a80716013e01c58060807160cee01c582588071604fa01c5806b8071606f201c5845b807160a1e01c580e28077e053e01df835e8077e0dbe01df82208077e088a01df82438077e03ca01df80f08077e04c201df81318077e0f9201df823a8077e08b601df82d18077e04ce01df80ed807ca038b036d00e2c00bc038b015100e2c13bc038b04eb00e2c031c038b008100e2c1ccc038b009500e2c035c038b037900e2c0574038b03e100e2c0304038b04b100e2c027c038b07c500e2c0614038b009700e2c0cfc038b038900e2c0b7c038b03d900e2c13b4038b01c500efc248403bf072900efc1c3c03bf03b900efc00fc03bf004100efc02bc03bf077d02ad40716044e01c5813e8071606da01c5827780716010201c581f0807160e6601c5804f807160f8a01c5804b80716101e01c5819f8071605be01c580658071609d601c5813780716000201c580e28077e003601df800a8077e062a01df82f58077e0a8e01df84918077e0a0a01df82668077e0a4601df82688077e09aa01df82948077e09b601df826f8077e0a1201df81f18077e0fde079e80e2c13bc038b008100e2c1ccc038b009f00e2c0f84038b028900e2c13b4038b044b00e2c18e4038b04f100e2c13ac038b059900e2c1b1c038b028500e2c0abc038b014100e2c1f24038b061700e2c1404038b01e500e2c077c038b047900e2c11dc038b071900e2c110403e500d780078035e01e607308065c1a24019702e10065c1a4c0197006b01644004e09da001382258004e09e2001382778004e09d6001380388004e1276001380658004e0506001380328004e002600d780348035e00da00d781958035e062a00d781c68035e069e00d780fb8035e089e00d780dc8035e126a00d780638035e088e00d7821a8035e086e00d784998035e0c7e00d781b68035e070200d780378035e115e00d7804e8035e0f9a00d7836a8035e06be00d781558035e033e00d783728035e0d7a00d782f08035e08ce00d7811a8116a019704f10065c13b4019700710065c24ec019700cb006bc237c01af00d700e2c0ba4038b04e900e2c0d14038b035700e2c0e34038b036700e2c23bc038b060f00e2c137c038b04db00e2c14a4038b04d500e2c1344038b052300e2c1334038b050500e2c0714041303870104c089404130209011fc0914047f08e1011fc12ac047f024d011fc092c08e9020981ab80826071a020982788082609da0209846f8082606ce0209817480826068a020982748082611de020983078082609be0209826d808260a520209826a8082609a20209829180826099a0209828280826038a020981c38082604a6020981128082603ea0209813d8082609d6020981bf8082601be02098082808260556020981208082611d2020981088082603b2020980f180822038b000d00e2c13c4038b04ed00e2c13ac038b00f500e2c082c038b004900e2c01e4038b01c5011fc1e44047f029f011fc0aac113d020b84978082e0032084080e2c0034038b04eb00e2c0f64038b07f300e2c2554038b007904864035e019600d782768035e00e200d7849d8035e038a00d7806b8082e06aa020b84088082e069a020b81a78082e09aa020b81128082e0a52020b826d8082e09be020b806c8082e0696020b81228082e11c2020b82558082e049a020b8125811d201b30191006cc13bc01b3015d006cc0f8401b304eb006cc031c01b3000f006cc03dc01b30105006cc175401b307fb006cc218401b3086d006cc239c01b30845006cc04bc0d41) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4eb00e2c202c038b04d900e2c1374038b059300e2c0714041302e90104c13a4041303970104c0d14041303930104c0dd40413038d0104c0d9c041308ef0104c13e4041303e10104c030c0413002f0104c0204041300f50104c183c041304df0104c136c041305290104c1354041304d10104c148c041304cd0104c1414041302090106c13ec041b08b70106c0004041b07310106c022c041b00950106c19dc041b07330106c16340a19000782758001e07b2000782778001e0e52000784aa8001e07a2065c8000c0004000f00070106c17ac041b090d0106c022c041b00950106c2424120d020980178082609de020982758082601860209827680826001e020980828082601ae0209802480826012a) (ReplayFast.packedGroup 2 0x41b02470106c2284041b02250106c112c041b056b0106c1b34041b024b0106c11d4041b05b90106c0984041b06030106c1b94041b045d036c408260c9e020980ee808260c020209831e81b3a038b04f100e2c24ec038b007100e2c032c038b001300e2c13b4038b044b00e2c091c038b090100e2c13bc038b))))
def a2 : List (Nat × Nat) := [(0,0x2aa03a01700a9028013c07c03c01d80c005e02d0100064022009), (3,0x2aa071025811802c00f006002d0100064022008), (9,0x7102000fe07e03e41e40f106683001500a204900c0032011), (101,0x7101c00c00498100032011), (107,0x88013c092030010006402200e), (108,0x1ac43880fc07001fc0fa0610248080032011), (226,0xe204001fc0fc07c83c81e20cd06002b814404f0180080032011), (239,0xe203f01c00c806002b815807f030816009e0400180080032011), (260,0x8003c81e20e805b82bc1520a2), (261,0xaa8110028013c06002d0148080022008), (262,0x10007c83c81e20e4070033c19a0c805b82a4144098), (287,0xe203800fe07d03081600a004f0248080032008), (299,0x1f80c005702b00fe06102c014009e04001f00ec058020)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52300b0c133402c3050500b0c082c02c3017900b0c01e402c308b900b0c222402c307c700b0c21dc02c300ad00b0c051402c30161024840a6e0232029b827780a6e09d6029b806380a6e09da029b822580a6e1016029b826c80a6e09ba029b81f080a6e02ba029b80c880a6e0ea6029b824a80a6e031a029b809980a6e02ea029b820f80a6e0572029b80ac80a6e02b6029b805380a6e015a029b835280a6e11a2029b827b80a6e0952029b837280a6e056e029b841680a6e1132029b833f80a6e0cc603468134c13c404d304ed0134c237c04d3080b0134c136404d304dd0134c164c04d3034f0134c0e2c04d303890134c148404d302fd0134c0d7c04d304f70134c09a40537089f014dc091405370379014dc03cc05370011014dc071405370731014dc1c840537002d014dc006c0537032b014dc209c0629026981c4809a609ee0269817e809a610160269826c809a609ba026982c9809a60a4202698278809a609da02698246809a60462026981bc809a601e602698008809a6038a02698398809a60e4202698016809a6003602698195809a6062a026983b7824ca038b03c500e2c13bc038b03e100e2c13ac038b03d700e2c01e4038b008b00e2c2224038b08b900e2c19540b6900c982758032600e200c9849d8032604ea00c980648071604d201c5815580716048a01c580e280a6e06ae029b81ba80a6e06fe029b803780a6e005e029b82c280a6e00f208a680e2c13bc038b04eb00e2c031c038b01c5014dc00bc05370151014dc0a6c056b0355015ac253406f9029b808c80a6e09de029b827580a6e018e029b807a80a6e0f2e029b80c880a6e0972029b80bc80a6e030a029b80c580a6e031a029b839880a6e127a029b807480a6e01b6056280e2c0464038b04ed00e2c112c038b04ef00e2c13ac038b037300e2c0d24038b080700e2c0dbc038b036900e2c0f84038b019100e2c0f5c038b052900e2c0044038b04db00e2c137c038b060f00e2c07140537029f014dc03fc053700f9014dc239c0537086d014dc04cc05370175014dc211c0be102698064809a601ea02698009809a609da02698225809a609de02698275809a6127602698405809a609b20269826e809a604ea0269813480a6e05d2029b827480a6e068a029b81c980a6e06ae029b81ba80a6e060a029b847780a6e0186029b801780a6e0c1e029b826f80a6e09b6029b829480a6e09aa029b826880a6e0a46029b826680a6e0a0a029b814b80a6e09f6029b811380a6e0466029b83c680a6e0d7a029b836f80a6e0562029b822380a6e03ce029b845680a6e0d82029b804a80a6e04de0730814bc00bc052f04ef014bc13ac052f00c3014bc0f5c052f0275014bc1614052f0079014bc0254052f0885014bc22e4052f08ad014bc052410ed0269807a809a6002602698276809a6089602698277809a609d602698038809a612760269813a809a6018e0269813480a5e044e0297807680a5e052e029b81aa80a6e0606029b81b980a6e0466029b801780a6e115e029b835e80a6e0dbe029b804a80a6e088e029b80f380a6e0e62029b813781b02052f0275014bc1e34052f02b1014bc0464052f04ef014bc13ac052f00c7014bc03d4052f0191014bc1e4c052f04b9014bc0434052f0185014bc0634052f0753014bc0a7c052f00ef014bc0c3c052f08af0185409a609de02698275809a6018e0269813480a5e06aa029781b980a5e129a037c8134c046404d304ef0134c13ac04d300c70134c03d404d307970134c064404d30269014bc00bc052f0151014bc12e4052f0179014bc0614052f018b014bc0634052f0731014bc24f4052f00e9014bc036c0ea5026980c8809a609de026981f0809a6023202698276809a60896026981a4809a6100e026981b7809a606d202698294809a609b60269826f809a60c1e026980e2809a6053e0269807f809a601f20269835e809a611ce02698436809a6056e026980ba817c2038b04eb00e2c0f5c038b019100e2c13bc038b015d00e2c0464038b00c700e2c03d4038b04ed00e2c112c038b075300e2c1254038b018d00e2c04cc038b02b900e2c0564038b06a500e2c2224038b04a9044c40326002600c9827680326089600c9831c8032609e200c982778032609d600c9803880326127600c9813a80326071a00c981a780326071600c981b68032605fa00c980638032600de00c980a880326129a00c981bc80326044e00c9812280326046600c98076803260d7a00c9836f803260f0600c9822080326090e00c9815c8032603c200c981308032604c600c98376803260b8200c9823a8032608b600c981958032603aa00c9813380326038201f28009c13b40027044b0009c13c4002704ef0009c13ac002700710009c24ec0027027b0009c032c002700130064c091c019309010064c08240193020d0064c0324038b01c50134c0a0c04d300650134c01a404d3006d0134c0cac04d303150134c0e3404d3038b0134c0d7c04d3036d0134c07dc04d301b90134c24d404d300c70134c057404d3002f0134c054404d300810134c111c04d307330134c1b9404d301850134c0ae404d301e70134c124404d302a5024540326019600c982758032607b200c982de8032609de00c984058032609b200c981b580326070200c9840a80326067a00c981c28032605b600c981c180326070e00c9828c8032606ba00c98064809a601020269826d809a607c2026980ae809a603220269827b809a60c1e02698294809a60d060269826a809a60cfe02698268809a60f0e026982d3809a60a460269833a809a60d2202698266809a60a0a0269812c809a60bd6026981e4809a60f8a02698343809a602de026982ed821b204b3067f012cc008c04b30015012cc1f8c04b306c7012cc16d404b3016f03ea40836048e020d811280836041a0259845b809660ad6025983668096604960259823a809660b72090e8106c091c041b08a10106c112c041b020d012cc121404b3024d012cc10ec04b304a9012cc1be404b30467012cc07fc0db1) (ReplayFast.packedGroup 3 0x305014dc0a6c06050161807a8058609de016182758058610160161826c8058609ba016180b080ad605d202b5827480ad6072e02b581a280ad6072602b581ab80ad606fe02b581b380ad611de02b581f080ad607ae02b5800880ad6078a02b5830780ad609be02b5826d80ad60a5202b5826a80ad609a202b5829180ad6099a02b5828280ad6041602b5803c80ad6011602b5845c80ad6111202b5832a821da02c300f500b0c13bc02c304ed00b0c13ac02c3080b00b0c136402c304dd00b0c031c02c3011900b0c0a6c02c3034300b0c139c02c3038f00b0c0d5402c302e500b0c0df402c3036500b0c23bc02c303d700b0c004402c3060f00b0c137c02c304db00b0c14a402c304d500b0c134402c3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x35b0105c13dc041705290105c137c041703c50105c13540417060f0105c1344041705230105c1334041705050105c0024041701790105c01e4041701650105c23540e9500098105800260012092e80b0c24ec02c3007100b0c004c02c300c900b0c09a402c300f500b0c13c402c304ed00b0c237c02c3089f00b0c0a7c02c30161014dc08cc0537) (ReplayFast.packedGroup 0 0x417080b0105c0b640417037b0105c205c041704fb0105c0cec0417))))
def a3 : List (Nat × Nat) := [(4,0x554088014009e03001680a4040011), (9,0x1c408003f81f80f907903c419a0c005100c0032011), (100,0x1c408003f81f80f907903c419a0c005702a014409202780c0040011), (176,0x1c408003f81f80f907903c41d00cd06002a014409202780c0040011), (226,0xeac7030e204440fa04901800b4052011), (261,0x3c81900c0056028812408003f81f40f406a034014009e04802000f807803801800a4040011), (262,0x4001f20f2078838019e0cd05b82a4144098), (300,0x3ab1c0c25c08003f81f40f406601f00f006002f01680a802200b), (308,0xe204001f80f907903c41c00cd06002bc1500a2049018009e0400180080030011), (331,0x76a35795503880ae039013c09203001780a4040011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21b82758086e071a021b81c58086e06da021b817e8086e06be021b80638086e02a2021b81f08086e02ba021b80178086e0102021b83998086e0182021b82588086e04fa021b810d8097e06f2025f82468097e0f56025f82238220a0437036d010dc00bc043704ef010dc020404370733010dc0254043704ed010dc112c043704f1010dc09d4043700f3010dc1ef404370595010dc09c404370315010dc10bc0437044f010dc1c4404370239010dc08d40437045b010dc0ce404370263036f40326002600c982788032609da00c9803880326127600c980648086e0506021b812f8086e065e021b80358086e00ce021b801d8086e0586021b81718086e0682021b81c88086e04360395813480e56048a039581198227a0723031b01c8c0cc40723042f049a4086e0022021b808c8086e09de021b82758086e018e021b81eb8086e09e2021b82768086e11be021b82258086e1016021b826c8086e09ba021b81f08086e02ba021b80c88086e04360391844f80e4605560391812180e4606e2039181e280e460e8a039180c080e4602da0391825f80e46119a0391824780e460d22039183ea80e4609ee0391815c80e460b1e0391837180e46056e082c81b8c0c3406e3082701914086e0322021b82778086e02ba021b81f08086e0022021b82758086e018e021b82788086e09da021b846f8086e0896021b84058086e09b2021b826e8086e0462021b819c8086e0542021b81a98086e06c6021b818b8086e060e021b827b8086e0436037180bc80dc602ca037180e280dc60d22037183fa81fb206c7042f01b1c113c06c701bd01b1c08d40e25021b80fa8086e034e021b80e08086e0d66021b82458086e04e6021b844d8086e08da021b82348086e0e7e021b83ec8086e04e2021b83748086e043606ea81a9c13c406a704ed01a9c0c3406a70933019140d0609e20341827680d0605de0341817680d06126a0341821b824ca065f093b0197c01c4065f00130197c0324065f025f0197c13c4065f04ed0197c0e34065f034f0197c0e2c065f02fd0197c0cbc0683037901a0c09140683048d044f40cbe09e2032f827680cbe11be032f81af80cbe078a032f81c480cbe09ee032f827780cbe07c2032f827580cbe07ae032f840580cbe09b2032f826e80cbe0b26032f829080cbe03ea032f814180cbe0896032f807980cbe0022032f80e280cbe065e0341819c80d06113e0341815580d060486034183a280d0601220341806780d060e820341813880d06003a0341818a80d06085e0341822780d060b3a0341832280d060356045a8067c050c019f067f0067c163c019f01590067c01d4019f00cf03dc40ce60462033981168116a065f02830197c13c4065f03190197c0c54065f042f0197c113c065f02350197c06f40e250319814180c6609e20319827680c6600c60319800e80c6606560319839f80c66034e031980e080c6604e606b2812fc0a0c04bf04f1012fc0a6404bf025f018cc01ac06330067018cc00ec063302c1018cc0b0c063302e3018cc034406330269018cc091406330301018cc0c0c0633023300b040c060232030180c880ad205c703050171c0c7405c703330171c10bc126902c3817980b0e061602c3819080b0e085e09348068c054401a301190068c00bc01a304ef0068c13ac01a300c30068c1e5c01a303d70068c004401a308af0068c01bc01a300950068c027401a300f10068c194401a307c10068c1cfc01a307cd0068c03ac01a300e90068c0efc01a303ab0068c0344058707550161c150c058702e50161c0644056902c1817b80b06061e02c1819280b06085e0934815ac13bc056b04eb015ac031c056b0151015ac22bc056b0185025c40a6e1032029b819c80a6e0a5e029b82688148a04d302f90134c0c4404d303270134c10bc1269025f81418097e09de025f82758097e071a025f81a78097e06da025f817e8097e018e025f84578097e012a025f804e8097e01ce025f81bc8097e091a025f81228058609da016182258058609d60161835e805860dbe016182238058603ce06448073c00bc01cf04eb0073c01bc01cf03d70073c0a0c01cf04f10073c13bc01cf00f30073c004401cf07c10073c1f3401cf073f0073c0a1401cf035f0073c09c401cf001d0073c093c01cf044d0073c1aac01cf03150073c07bc01cf042f038540326002600c982788032609da00c982758032600e200c9849d80326019200e7846f8039e04d200e7807a8039e02c200e781558039e048a00e781218039e11d200e7831e8039e055a00e781258039e03b200e7812f8039e01ce029b817480a6e09d2029b81a280a6e06ae029b81bf80a6e06ce029b847780a6e07ae029b800880a6e078a029b830780a6e0e8a029b826f80a6e00f2029b826d80a6e0012029b829480a6e0a0a029b826a80a6e099a029b82688148a04bf0343012fc139c04bf0355012fc0b9404bf037d012fc0d9404bf08ef012fc0f5c04bf0011012fc0f1404bf060f012fc1d1404bf04df012fc01e404bf04db012fc002404bf0529012fc141404bf04d5012fc133404bf04d102914039e023200e7807a8039e09e200e782768039e11be00e7840c8039e09ae00e780c88039e01ce025f819a8097e059e025f84088097e0a56025f81a58097e068e025f826a8097e0a46025f82948097e099a025f826d8097e0a0a025f826f8097e0416025f80968097e107208e68105c242c0417090d0105c17ac0417000b0105c00640e4100e780c88039e09de00e780ae8039e07c200e7808c8039e09d600e780638039e055600e7807a8039e09e200e782768039e11be00e781eb8039e041600e780738097e02f2025f803c8097e091e025f80568229a01cf00110073c064401cf01190073c13bc01cf04eb0073c031c01cf02ab0073c03d401cf04ed0073c13c401cf01f50073c09d401cf05850073c1c8401cf08a30073c09cc01cf02710073c060401cf00e30073c04cc01cf05ff0073c12e401cf049d0073c097c01cf00e7014dc0a8c05370761014dc18340de9) (ReplayFast.packedGroup 3 0x19580bc80656031a0195813780656032a03a5812580e96042a03a5824e80e960e4203a584a180e96054603a5813881baa072b019101cac13bc072b015d01cac0f84072b011901cac13ac072b00c701cac202c072b04d901cac1374072b029f01cac0ce4072b075301cac1254072b025701cac0a84072b018d01cac05d4072b041f01cac0564072b015b01cac1a94072b07d501cac1fd4072b04f701cac16d40fd9032f808c80cbe0606032f817b80cbe05ea032f80c880cbe005e032f80a880cbe0102032f825c80cbe030a0732812fc13bc04bf04eb012fc0da404bf037f012fc0d6c04bf037d012fc030c04bf002f012fc046404bf0151012fc020404bf0191012fc1ccc04bf0185025c4086e09de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1958277806560026019582788065601920195827680656089601958123806561202019581048065600e20195810d8065609d60195806380656065e0195808c8065601ea019580ae806560322019581ca806560d7a0195836f80656088a0195824280656090e0195815c8065603ca019581308065604c60195825e806560e020195823a8065608b6) (ReplayFast.packedGroup 0 0x6561276))))
def a4 : List (Nat × Nat) := [(100,0x7102000fe07e03e41e40f106683001500a2049013c060011), (103,0x75638184a41c807f03e81b40d004f02480dc05a029), (104,0xe203f01800a803f81840a004f026012408003001780a4038011), (115,0x1c409404401e20e00668300132060027812408003001780a4042011), (176,0x7102000f90740360140099), (202,0x38810007f03f01f20f207883341900c005102480fe07d02780c0040011), (261,0x554088014009e04901800b4040011), (269,0x1c408003f81f80f907903a01c00cd06002b81580a9049018009e0400180080030011), (303,0x1c407f03f01900c005702b00c204f0240100060011), (308,0x19a0c806002ec1400480200078038018), (333,0xb4e0c0057028808002e), (346,0x38808003f81f40bc04f01800bc052011), (352,0x19a0c005d82b81400400170078038018), (353,0x19a0c005d82a01400400140078038018), (369,0x1fc0cd06002ec14007e0200078038018), (384,0x1c403f81f40c204f01800bc052011), (396,0x7102200e006d830017c09903001400800300108074022008), (407,0x1f80c005702b013007f030813c08003e01d80c0030011), (412,0x1f20f206d0364132092), (416,0x1c407903341800af05102801300920200078038018), (425,0x3880f206a03341800af056028814009202000b003c01c), (433,0x1b60cd05d828013a099), (440,0xd806002dc15809902000b003c01c), (456,0x1f80cd06002ec14009903e010003c01c), (458,0x3880fe07e03e41e40d906002b815809904901fc0fa061028013c080020)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x44d01f1c012c07c700f701f1c064407c704ef01f1c057407c703e101f1c0a8407c7029f01f1c13ac07c700c701f1c032407c704ed01f1c112c07c7063901f1c01c407c7093b01f1c09d407c703db01f1c089407c708a501f1c1e3407c7018d01f1c15ac07c7075301f1c1d3407c7048501f1c192c07c704a901f1c10fc07c702a501f1c043407c701e101f1c079c07c7044901f1c0c1c07c701b501f1c0704091503db80c880f6e101603db826c80f6e0a3203db818980f6e021a03db83f480f6e0f1e03db8211821b2045304ef0114c13ac045300c70114c13b40453044b0114c09d40453034b0114c0da4045303770114c0b64045308170114c0cec045303d70114c0894045308a50114c14a4045301810114c0614045304d50114c22ac045304d10114c14140453052302664042609da0109817d80426044a01098106804260452010981228042601da010982b581e32009700c90025c004c009704ed0025c112c009704f10025c13bc009704eb0025c01c40097093b0025c0e34009702e10025c0e2c009703890025c0cfc009703810025c0bf4009700c70025c0f840097015d0025c0894009703db0025c237c009701f50025c094c0097035f0025c222c0097034f0025c0f5c009703c50025c0f8c009702ab0025c0914009702430025c0904009708e90025c0de40097024b0025c0844009701d90025c0044009701e30025c1bbc009707450025c0cac009702670025c01f40097007f0025c0244009703390025c1974009704250025c0c540097001b0025c012c0213083f0084c1c94021306470084c196c0213010903bf4109609e2042581258109604a6042581088109603b2042583778109604ce042582768109603ea042582128109e0332042780ce8109e0946042782448109e039e05fc8212c10bc084b02110212c092c084b02250212c13b4084b09310212c1bdc084b02390212c250c084b045b0212c1094084f01ab036040f8e09da03e3844580f8e069e03e3827880f8e05c203e3846f80f8e06be03e380fa80f8e071203e3827b80f8e05fa03e3840580f8e09b203e3826e80f8e0b2603e3829080f8e089603e3831c80f8e09de03e3844f80f8e095603e3824680f8e067203e3812680f8e049603e381bc80f8e08ea03e380e280f8e03a203e3813080f8e03d203e380d380f8e036203e3819580f8e06c603e3818a80f8e003603e3830d80f8e0f7a03e3814580f8e04e605fc81edc13bc07b7038b01edc0f8407b702fd01edc0e0407b702e101edc13b407b7044b01edc13c407b7027501edc0db407b7021b01edc091c07b7090101edc0e9407b708a101edc0d7c07b7037901edc0ce407b7008101edc0f6c07c7036301f1c0c5407c7001b01f1c1f4407c7057901f1c0cac07c7027d01f1c07dc07c701a701f1c08f4091503db81af80f6e05fa03db817080f6e04ea03db80db80f6e036a03db80d880f6e07b603e3818a80f8e0ede03e3822780f8e037a03e3811a80f8e065603e382b280f8e0e2203e3801580f8e04e203e380cc80f8e0ae603e3824480f8e050a03e380e581c0207b7027501edc09fc07b7001b01edc1adc07b701f701edc08f407b701c101edc1b4c07b7027301edc18c407b707bd01edc10e407b7009501edc1c0407b70287039a4086e0702021b81708086e043603db81228245a04370225010dc0b84043704ed010dc112c04370639010dc13c4043704eb010dc22840437078d010dc08c40437056b010dc12140437024d010dc2374043704a9010dc1afc043701e1010dc079c043706ed010dc11340437043f010dc11240437042f010dc06d404370195010dc164406550195831881f6a019300710064c24ec0193080b0064c1364019307970064c0324032b068900cac0b9c032b02eb00cac0b84032b07e100cac0b24032b006b034b40326002600c9827680326089600c982788032609de00c982758032600e200c9849d803260192019581238065612020195810480656032a021b81418086e043603db803580f6e00ce03db816080f6e05c603db806180f6e005e03db80a880f6e023203db819780f6e02c203db81c880f6e067203db80c880f6e06c603db825c80f6e061a03db80c280f6e01020732810dc0a0c043704f1010dc13bc043704ed010dc13ac0437080b010dc1364043704dd010dc164c0437038d010dc0e2c04370389010dc14840437036d010dc0bf40437035f010dc031c043703e1010dc0574043704f7010dc00bc04370151010dc020404370161010dc1ccc04370339010dc06140437009f010dc030404370363010dc12c404370315010dc09f404370063010dc00740437032b010dc1b1c043701f7010dc069c0437048b010dc19fc043702a5010dc0564092101958276806560192019581238065604120195827880656089601958480806560026019582778065609d6019580388065612760195810d80656032a03db81d280f6e060a03db806380cba074b04ed01d2c112c074b023301d2c220c074b0447035e406561276019580388065600260195806480656048e019582788065609da01958225806561202019581048065604360195807a8065609de019582758065610160195826c8065609ba019582c98065604be019580ca80e9605d203a5827480e96072e03a581a280e96072603a581ba80e9606ce03a5847780e9609f203a581f080e96018603a5801780e96010203a5830780e9609be03a5826d80e960a5203a5826a80e9609a203a5829180e96099a03a5828280e96041603a5804580e96012a03a5833b80e960e6603a580a780e960292061080cac24ec032b04f100cac0324032b04ed00cac112c032b024700cac2404032b020900cac01c4032b001300cac086c032b025f00cac03d4032b04ef00cac13ac032b00c700cac0654074b034301d2c139c074b02e501d2c0dcc074b036501d2c23bc074b002f01d2c0544074b008101d2c183c074b073301d2c137c074b009501d2c136c074b020b01d2c14a4074b050501d2c1354074b04cd01d2c13440a45) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2b101f1c15ac07c7044d01f1c136c07c7048501f1c237407c704a901f1c10fc07c7052901f1c078407c701e701f1c112407c704d501f1c06d407c704d101f1c065407c7085701f1c00ac07c7073101f1c02540ead0229813a808a6127602298038808a6002602298064808a602120229819c808a605420229814f808a609de02298275808a6018e02298025808a609e2022981f0808a602ba022980c8808a6045203e3807b80f8e07c60459837681166084e045981b581166069a045981ae8116607b60459830c8116606c6045980e3811660c9603288213c0894084f078d0213c1afc084f024d02b540f8e09e203e3822680f8e07c6042782178109e037a0427811a8109e033e071081f1c13c407c7) (ReplayFast.packedGroup 2 0x114c13bc045304eb0114c031c045302750114c24ec045300710114c004c045300c90114c04240453004b0114c13b40453044b0114c18e4045304f10114c08c40453022901f1c139c07c7035501f1c0e1407c7037301f1c0df407c708ef01f1c01bc07c7001101f1c089407c7042701f1c03dc07c7060f01f1c1e3407c706ed01f1c137c07c7))))
def a5 : List (Nat × Nat) := [(37,0x38810007f03f01f20f207883341800a203000c0040011), (100,0x1c408003f81f80f907903c419a0c0051013c060011), (132,0x38810007e03e41e40f107003341800ae05102601240900270100060018), (202,0x7b83c81c00d406782f81440a004f8258124084), (269,0x38810007e03e41e40f107003341800ae05402881320900300138080030), (276,0xe204001fc0fc07c83c81e20e806c83341900c005702a014409203f80c0040011), (466,0x7102000f90740324152099), (493,0x1f80e0067030013807f03e81e80c205a02c014009c04001f00f006e020), (530,0x7101e40f107583901b00cf06683201700af0510274132092), (531,0x10007903c41d00cf06683001600ae0540288120030)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b58388806d604e2072080d9c13b4036704f100d9c07d40367044b00d9c18e4036704ef00d9c13ac0367037700d9c0894036704ab00d9c09340367024b00d9c11d4036701d100d9c0984036701e900d9c069c036701b100d9c0c9c0367036300d9c1f9c062100df817d8037e044a00de802cc012c00b300c9002cc13ac00b3093b002cc202c00b304d9002cc09d400b3005900d9c0aac0367024700d9c09140367091700d9c0dac0367034d00d9c0e140367038700d9c14640367037700d9c01bc036708a700d9c0644036700f700d9c04cc036708390077c218411cd0059802580166019200598276801660896005982788016609de00598275801661276005984058016609b20059802c803be120200ef8077806ce114201b3835e806ce0dbe01b381b5806ce070a01b381c1806ce070e01b3828c806ce06ba01b38242806ce04c201b38061806ce07c201b3827b806ce02ba01b380c8806ce0c1e01b38040806ce09ca01b38341806ce0a2601b3833b806ce02de07d48077c09d401df093b0077c01c401df00130077c032401df01090077c016401df03a50077c13c401df04ed0077c112c01df09010077c13bc01df03390077c06d401df03e10077c06cc01df03750077c0dfc01df03670077c020401df00ef00dbc10bc036f044f00dbc0d8c036f01bd00dbc08d4036f01c700dbc06dc0397056500e5c1c440397033300e5c09c40397019900e5c00ac0397048900e5c15cc039701cb00eac0a140e0100ef8278803be09da00ef8225803be120200ef81b3803be070e00ef81ba803be067200ef813a803be063a00ef8077807560fa201d581998075603ee01d580d380756038201d5811e8122a036b033900dac13c4036b04ed00dac112c036b090100dac13bc036b027500dac0dcc036b037d00dac0d94036b03dd00dac0204036b01b500eac10bc03ab044f00eac0d8c03ab01bd00eac08d403ab01c700eac06dc03ab056500eac1c4403ab033100eac09c403ab019900eac00ac03ab048900eac15cc03ab01cb00eac0a140e0101b58278806d609da01b58225806d6120201b581b2806d606e601b581c2806d6067201b5813a806d6063601b58077806d60fa201b58198806d603ee01b580d3806d6038201b5811e8122a036704ef00d9c13ac036700c700d9c09d40367093b00d9c01c40367001300d9c03240367010900d9c0ce4036702a100d9c0a7c0367005900d9c0e94036704f100d9c13b40367044b00d9c24040367004b00d9c05740367019100d9c03b4036700f700d9c06cc036b042f00dac113c036b036300dac06f4036b023500dac06dc036b056500dac1c44036b019900dac1224036b01cb00dac1c04036b044500dac10ec036b06e500dac0ae4036b026100dac1254036b047500dac0a94036b021500dac099c0db501b3807b806ce032201b38277806ce02ba01b381f0806ce09d601b38063806ce067201b38150806ce046201b3814f806ce074a01b38278806ce09da01b38225806ce120201b3813a806ce07b601b38112806ce01de01b380d9806d6049a01b5821d806d611ba01b58254806d60c2e01b5815c806d603ca01b580f0806d603ce01b58158806d6092a01b58380806d6032a01b583af806d6023a01b58137806d602f201b58191806d6060e01b5800d81c820367022500d9c03dc0367019100d9c13bc0367015d00d9c0f840367029f00d9c13b40367044b00d9c18e4036704f100d9c15ac0367061700d9c0abc0367024b00d9c11d4036705b900d9c24a40367026100d9c06cc036b06e500dac07a4036b02b700dac07dc036b064900dac1e3c036b017500dac0434036b064b0183403be067200ef8107803be044a00ef8116803be09da00ef8225803be09e200ef80db803be036200ef835b803be03ee00ef80e0803be047a00ef8369803be0c6200ef80d1803be087200ef846e803be0e0200ef82b5803be039a00ef825a8088a01db01910076c13bc01db015d0076c0f8401db04eb0076c031c01db080b0076c0da401db02d90076c0dec01db08170076c13ec01db033b0076c0d6c01db04f70076c14a401db04df0076c020401db04d50076c183c01db06830076c134401db067f0076c148c01db07870076c169c01db04cd0076c19d401db02590076c1a4401db05050076c17ac01db086d0076c1f1401db016f03fb4016604ea0059849d8016600e200598009801660192005980848016609da00598225801660c72005982788016609d60059802c803b6044e00ed8076803be046600ef83c6803be0d7a00ef836f803be02c200ef8077806d6088201b58243806d603c201b58130806d604c601b5835b806d608ea01b5822d806d6038201b58133806d608f201f2802cc09d400b3093b002cc01c400b30013002cc032400b30109002cc012c00b304ed002cc112c00b30639002cc13c400b304ef002cc13ac00b301d5002cc0e5c00b30357002cc0dd400b30387002cc0dfc00b30011002cc089400b308a1002cc109c00b300f7002cc1e3400b30231002cc1bb400b3056b002cc113400b30485002cc237400b304a9002cc10fc00b301e1002cc079c00b30449002cc09dc00b3042f002cc06d400b3031d002cc065400b3010d002cc0ccc00b307af002cc00ac00b30059039840756009601d580648075609da01d58225807560c7201d582de8075609e201d582778075609d601d5849d8075604ea01d5806380756045201d58450807560d7a01d5836f8075606d601d581a680756070a01d5822080756088a01d5824280756090e01d580f28075603c201d581308075604c601d581eb8075600de01d581f08075602ba01d580c88075608ea01d5822d80756049601d58133807560a0601d5826580756099201d5826380756098a01d58261807560a6e01d5829a8075603aa025d83768097606ba025d8367809760102025d81e28097608f2025d8299814c203ab04f100eac11d403ab026700eac085403ab024b00eac18e403ab057100eac075404bb06ef012ec07cc04bb025d01f1c11ac1161) (ReplayFast.packedGroup 4 0xd9c0164036704f100d9c13b40367089f00d9c24ec0367007100d9c004c036700c900d9c06d4036700df00d9c0ce4036701f500d9c237c0367004b00d9c112c0367063900d9c13bc036704eb00d9c031c036701b300dbc0d0c036f04e700dbc0e14036f036500dbc23bc036f022500dbc183c036f04ab00dbc137c036f02af00dbc0934036f024b00dbc136c036f047500dbc14a4036f01d100dbc0984036f04d500dbc07a4036f04d100dbc09e4036f01a700dbc06c4036f052300dbc215c036f036300dbc1824036f011d00dbc006c0aed01b58113806d6046601b58255806d605f601b58126806d6049601b58470811d20367004b00d9c0644036704ef00d9c0574036703e100d9c0164036704f100d9c13b40367089f00d9c0a7c0367020900d9c07d4036708df00d9c03240367001300d9c112c0367063900d9c01c40367093b00d9c037c0367033900d9c06cc036b00f700dac06d4036f022500dbc12ac036f02af00dbc0934036f024b00dbc11d4036f01d100dbc0984036f06e500dbc07a4036f02b700dbc069c036f01b100dbc1924036f078f00dbc0d8c036f017500dbc0434036f064b0183406d601ee01b58150806d609de01b580ae806d607c201b58275806d6018e01b58278806d6101601b5826c806d6069a01b581c1806d60a3201b581ae806d607b601b58008806d609ee01b58307806d6085e01b58227806d6037a01b5811a806d6038a))
def a6 : List (Nat × Nat) := [(44,0x7102000fe07e03e41e40f1066830015c0a204900c0040011), (111,0x1c408003e41e40f1074038019a0c806002bc1440980490138080018), (118,0x3880fe07e03c81900c005702b014409203f81f40c205a0240100060011), (119,0xd6216004001fc0fa06102a0124040011), (217,0xe204001fc0fc07c83c81e20e8066830014409203f80c0040011), (218,0x4001f20f207883a01b20cd064830016e0af0510138080018)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10983ea804260ff6010982c781fb201bf0119006fc03d401bf0753006fc04dc01bf04ef006fc13ac01bf00c7006fc037c021303550084c22bc06e500df808c8037e01ea00df83a98037e031a00df82778037e09d600df80638037e047600df825c8037e02a203488066c13c4019b04ed0066c13ac019b00df0066c0334021301050084c0df40213025f0084c2404127d00df807a8037e101600df826c8037e09ba00df813a8037e09d200df81ba8037e06fe00df84778037e005e00df80078037e01ae00df82e98037e009200df808781fe2019b00f50066c13c4019b04ed0066c0464019b01df0066c1d4c019b09010066c04dc019b00cd049e4012e0026004b81248012e057e004b82768012e0896004b82788012e09de004b82758012e00e2004b849d8012e1016004b826c8012e09ba004b82c98012e071a004b81c58012e0712004b82908012e06da004b80638012e02ba004b81f08012e0cce004b827b8012e005e004b80a88012e0656004b80648012e06be004b80258037e120200df817e8037e069e00df84a68037e115e00df815a8037e06f200df80c28037e02e200df82468037e097a00df84138037e057200df818a8037e10a200df83708037e0fa600df815b8037e103e075a8025c0e2c009704ef0025c0574009704eb0025c031c0097036d0025c13c4009704ed0025c0f640097004b006fc0de401bf0887006fc0d3c01bf08af006fc025c01bf0185006fc027401bf089d025e4032609de00c981f08032602ba00c9827580326018e00c98040803260d0600c98399803260cfe07868025c0db4009701510025c00bc009704ef0025c13ac009700c70025c13c4009704ed0025c0334009700d70025c2404009700950025c0d7c0097008103994004e00e20013849d8004e0026004b80648012e009600df806f804260d12010981708042600d602c8806fc13b401bf044b006fc13c401bf0275006fc042401bf01f5006fc037c0367024500d9c090c0367024100d9c23a40367063d00d9c092c036701d900d9c06dc036701b300dac0ce4036b01b500e0c01ac0383006700e0c06f40383022500e0c10940383021100e0c078c060d01bd8189806f6104e032880dac13c4036b01d900dac13b4036b01f500dac0e04036b022500dac1094036b021100dac078c036b031500dac018c065501b3817e806ce05f601b38313806ce044a01b381088078a01bf04f1006fc13b401bf089f006fc06d401bf00df00d9c06c40671010981418042609da0109813a80426021201b380d8806ce067201b380b0806ce048e01b38122806ce043601b3848b806ce00d601b38033806ce062601b3841380ca20363028300d8c13c4036304ed00d8c0d8c0363005900d8c01ac0363006700d8c0c4c0363030700d8c07dc036301a700d8c07040363023d0245401660506005982788016609da005981c080166062a00598031801660656005980fb80166034e005980e080166047a048a8025c0324009704f10025c13bc009704eb0025c24ec0097080b0025c1364009704dd0025c012c00b3005900d8c1a140363068900d8c0b9c036302eb00d8c18840363095100d8c0b740363069700d8c137c036302c900d8c0f84036300c700d8c0a94036307df00d8c136c0363079b00d8c1fdc036303bb00d8c14a40363027300d8c06940363016900d8c05c40363077100d8c201c036307cf00d8c006c036300b700d8c0b4c0363061d00d8c19ac0ce500598025801660192005980098016609da005982258016609e2005982778016609d60059849d8016600b201b1846f806c603ea01b180d8806ce055601b38123806ce048a01b38121806ce048201b38474806ce0c7a01b38125806ce03b201b380d9806f6036e01bd819c806f603c201bd81f0806f6037a01f381ab807ce070e01f381bf807ce06ce01f381eb807ce002201f381e2807ce044a01f38108807ce084a01f383a2807ce03c601f3818e807ce00fa01f38199807ce003601f38086820fa03c304f100f0c13b403c308df00f0c13ac03c3035500f0c0e1403c3037d00f0c0d9403c303d700f0c004403c303c500f0c109403c300f700f0c1d1403c3031b00f0c01e403c3001b0390406f609e201bd80ec806f609da01bd80fa806f611be01bd8277806f609d601bd840c806f609ae01bd8269806f6037a01e1811280786042201e182128078603c601e180e58078601ee01e180ea8078603c201f383f3807ce061601f38184807ce058e01f381eb807ce002201f381e2807ce0a4a01f383a2807ce0a2e01f3803c807ce0a0a01f38398807ce0e4201f3800c81a6203c3032100f0c0c1c03c303d700f0c004403c303c500f0c006c03c3074500f0c01e40e4101d582778075609da01d5827580756061a01d583f380c8a039704ef00e5c13b4039704eb00e5c0c44039707e70193406f6032201bd8405806f609b201bd81a6806f60a3201bd81bb806f606ba01bd81eb806f6002201bd807b806f6078a01bd83a2806f6026601bd841c803ba036f021500dbc099c0ddd01b38278806ce03b201b38276806ce03ea01b38275806ce103201b3826b806ce09a601b38162806ce05e201b3817d806ce05ea01b38179806ce05f201b38292806ce044a01b38108806ce078a01b381eb806ce002201b383a2806ce01ee01b3828a806ce03c601b3803c806ce0a0a01b38177806ce0e6201b38390806ce0032069880d8c13b4036304f100d8c0164036301f500d8c237c0363004b00d8c03240363001300d8c112c0363063900d8c13bc0363007100d8c24ec0363020900d8c227c036301b500d8c037c0363033900d8c06cc036304e900d8c0e5c0363034500d8c0d5c0363038700d8c0dfc0363036700d8c23bc036303e100d8c00440363022500d8c03dc036303c500d8c183c036304ab00d8c137c036302af00d8c09340363024b00d8c136c0363047500d8c14a4036301d100d8c0984036304d500d8c07a4036304d100d8c06c4036f052300dbc0d8c036f060900dbc006c036f072100dbc022c0e81) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7100dac24ec036b028d00dac093c036b08ed00dac06cc036b052900dac136c036b04df00dac183c036b086d00dac0fb4036b010700dac13dc036b049d00dac1e4c036b017500dac163c036b042102f8406ce09e201b3826a806ce100e01b38180821a2021f01190087c13bc021f04eb0087c031c021f00f50087c13b4021f044b0087c13c4021f080b0087c1364021f04dd0087c0a7c021f022f0087c08ac021f07530087c116c021f018d0087c04dc021f01750087c0a84021f08cd0087c13dc021f00df0087c2404021f08b70087c095c021f01090087c0dcc021f002f0087c0544021f00810399404260f2e010982e1804260232010982778042609d6010980638042602ba0109825c804260fea) (ReplayFast.packedGroup 2 0x24c13bc009304eb0024c031c009303d90024c13b4009303490024c0b540093029b0024c1334009305050024c00240093004900efc05e403bf007900efc2274097901c181ac807060602034680dac13bc036b03e100dac012c036b011900dac03d4036b001300dac0924036b02bf00dac13b4036b044b00dac13ac036b))))
def a7 : List (Nat × Nat) := [(9,0xe204001fc0fc07c83c81e20cd0600288060011), (36,0x3880c005702a014409204001fc0f4050027810006002e0168080032011), (37,0xe203f81f80f907903c419a0c0057028812406002780c0040011), (44,0x7101c00db06002701320600270100042011), (100,0x75638187101fc0fc04001fc0fa06e01800bc05a00e), (102,0x3880fe07e03c81e20e807003341900c005c02b8144092040018409e0400180080032011), (111,0x7101f80c005702a010007f030816009e0400180080032011), (132,0x3ab1abc38817e0be039010007f03e81840b405002780b4040019), (135,0x3880fc07c83c81e20e806c83341920c0057028812408003f818409e0400180080032011), (216,0x3880e006d83341800990270100042011), (217,0x31a07101e20e806682e015c0a204901fc0fa06102780c0058011), (218,0x1c407f03f01f20f207883341920c005702b414409203f81f40ac05402780c0040011), (219,0x3b81d80eb06d83341760aa), (222,0xd8067030016e099027010003c01c), (224,0x1c406002b81580a803f81f40c204f02000c0058011), (229,0xe203f81900c004f02700fe07d0308120080020), (234,0xe203f81800ac04f02700fe07d0308100058020)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f10075c241401d7072b0075c03ac021f03ab02f54037e09d600df81eb8037e09de00df80618037e072e00df81f08037e09d200df84778037e09e200df82768037e101600df826c8037e09ba00df808d8037e108600df81998037e084600df80858037e104e00df83048037e077600df804c8037e0c3a00df805b8037e017200df83e78037e02d2075a804cc13bc013303e1004cc16f4013304f1004cc026401bf0171006fc19340a7d00db849d8036e09da00db82258036e002600db81248036e009600db80008036e009200db807a8036e0f2e00db815f8036e09e200db82778036e09d600db84058036e04ea00db80638036e023200db80878036e120200db806f8036e09ce00db81b98036e06ca00db84778036e005e00db80a88036e010200db82ca8036e0c1e00db83998036e063600db826f8036e012a00db809b8036e01e200db848f8036e09f600db83988036e0ea600db806d803a201bf04f1006fc004c01bf0249006fc13b401bf044b006fc043c01bf0901006fc012c01bf0119006fc13bc01bf04eb006fc031c01bf093b006fc000401bf0049006fc03d401bf02bf006fc01c401bf0395006fc037c0367002f00d9c05440367066700d9c12fc0367079300d9c06140367010d00d9c1ccc0367008101b84037e127600df82788037e002600df81248037e09da00df82258037e021e00df84808037e009600df80008037e009200df807a8037e072a00df82778037e057e00df808c8037e03be00df80388037e100e00df816a8037e053600df81ac8037e01be01b38294806ce099a01b3845b806ce09b601b38282806ce04be01b3826f806ce041601b38096803ba021f004b0087c0464021f04ef0087c13ac021f00c70087c03d4021f07970087c004c021f02bf0087c24ec021f080b0087c1364021f04dd0087c043c036704e700d9c0d540367037300d9c23bc036708af00d9c00bc0367015100d9c06140367013700d9c03c40367073d00d9c1cec0367075300d9c1274036700eb00d9c056c0367040300d9c0fc40fd9010f80258043e0232010f82778043e09d6010f80638043e1276010f82768043e0896010f80098043e0492010f80008043e0092010f807a8043e0f2e010f815f8043e00e2010f813a8043e0366010f81ca8043e0dda010f80e08043e036a010f82948043e09b6010f826f8043e03c2010f840b8043e044e010f80f18043e01be010f80178043e02a2010f80408043e097e010f80c281cca01bf04ef006fc03d401bf0119006fc077c01bf010f006f4078e08de01e382388078e049a01e38384815a2036b04d500dac201c036b03010408406ce09de01b38009806ce057e01b38025806ce01ea01b3808c806ce03be01b380ae806ce09d601b38063806ce127601b38276806ce089601b38124806ce000201b38024806ce0f2e01b38038806ce051a01b380d9806d60a5201b5826d806d609be01b580f0806d6102e01b58119806d6036a01e383488078e02b601e380878078e031601e3824a8078e005e01e380a88078e07ea00e880f0c046403c300f500f0c033403c3015100f0c0d2403c3036f00f0c13dc01f501df83fb8077e021601df80ba81272021f04ef0087c0574021f01190087c13ac021f00c70087c03d4021f04ed0087c1a44021f015b0087c05fc021f018d0087c1254021f07b10087c0fdc021f030f0087c234c021f08270192403ee09d600fb81eb803ee0c1e00fb808c803ee01ea00fb8066803ee029600fb80a2803ee0b6a00fb8444803ee026600fb841c803ba019b04ef0066c13ac019b04bf0066c1e4c019b018d0066c042c01dd004982788012609de004982768012609d60049840c8012609ae00498182801260c0e004981818012605e20049817b80126018e0049829180126060200498197801261202052a8000c012c000300f50000c004c000302490000c0afc000304ed0000c112c000304f10000c13bc000304eb0000c24ec0003080b0000c1364000304dd0000c164c000300490000c0ba4000304e90000c0e5c000303450000c0e4c000303750000c23bc000304f90000c0f84000300c30000c00bc0003060f0000c137c000304db0000c14a4000304d50000c1344000305230000c1334000305050000c0334000303570000c21a4000309010000c020400030001007dc1cc401f7008b007dc025401f70165007dc19dc01f70733007dc219c01f7014f030840336005e00cd82778033609d600cd80618033607b200cd813a80336001a00cd82cd803360e6200cd80a780336029200cd803c80336012a00cd8442818420093093b0024c01c4009304ed0024c112c009300130024c0afc009302490024c012c009300cd0024c089c009300f50024c1e5c009304f10024c13bc009304eb0024c202c009304d90024c1374009300c70024c04640093010f0024c012401f70901007dc22dc01f700fb00efc139c03bf037300efc0d9403bf08ef00efc00bc03bf015100efc020403bf073300efc061403bf013700efc03c403bf073b00efc1f9403bf075300efc03ac03bf040300efc056c03bf010103f6403ee023200fb8277803ee09d600fb8063803ee01ea00fb83cb803ee07c200fb80ae803ee0baa00fb83fd803ee01be00fb8017803ee02a200fb825f803ee02f200fb80c5803ee0e6200fb8074803ee04de00fb814981b0a01bf04ef006fc057401bf03e1006fc046401bf04eb006fc201c01bf036f006fc0d6401bf0529006fc13dc01bf04db006fc137c01bf060f006fc21b401bf0107006fc127401bf0793006fc05d401bf07d502c74012609de0049827580126018e004980258012601ea0049849d8012604ea004980248037e06aa00df81b98037e005e00df80a88166a0093004b0024c24ec009300130024c0afc009300df0024c03ec009301010024c0464009304ef0024c13ac009300c70024c01c4009304ed0024c112c009302490024c0334009300f50024c0574009301b50024c07040093004900efc00bc03bf015100efc020403bf04bf00efc06140e65) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x182258000609e2000182778000609d60001849d8000610160001826c8000609ba000182c98000600960001807a800060002004980248036e01b600df81748037e09d200df81cb8037e068a00df81c98037e06ea00df84778037e09f200df80618037e005e00df83078037e09be00df826d8037e0a5200df826a8037e09a200df82918037e099a00df82828037e01be00f181ab803c610d200f18480803c601e2010f83958043e0416010f800d8043e06fe010f848f80c7201e300810078c0f8401e3008b0078c025401e301650078c19dc01e307330078c219c01e3014f03084037e06ea00df80178037e09de00df82758037e018600df81cb8037e07c200df81c98037e068a00df82748037e05d200df807a8037e0f2e00df82768037e089600df82de8037e101600df826c8037e09ba00df82c98037e07ae00df814b8037e06fe00df81138037e046600df84398037e01be00f18075803c6029e00f180a4803c60c2200f18210803c6078e00f18087803c6110a00f180788046e0266011b8440814f2021f00950087c14fc021f08f10087c1cc4021f09050087c09dc021f04c10087c09bc021f01a90360403c6078e00f18210803c609d600f18037803c607ae00f18017803c609de00f18061803c607c200f1807a803c60b7a00f18278803c60c3a00f18336803c6110a00f1805c803c600f200f1829e803c60f2a00f18478803c6120a00f1813b8155201d7002f0075c22b401d700950075c03c401d7) (ReplayFast.packedGroup 0 0x180098000604920001815f8000609da))))
def a8 : List (Nat × Nat) := [(0,0x7101fc0fc07c83c81e20cd06002b814409202780c0040011), (76,0xe204bc1f809c04001f40e805c01c008003a014), (102,0xd621c407f038010007f03e81b80c205e0280124040011), (117,0x55406701b80bc05002780f806e03001780a4040011), (125,0x1d58d621c407f038010007f03e818409e04901800a4040011), (218,0xc681c405702a00fe07d030813c060011), (239,0x8003f81f40c205e02a8140076020)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53b0091c05e40247018d0091c09dc024708f10091c2434024708410091c1ec40247001902aa4047e01ea011f808c8047e09de011f80ae8047e078a011f807e8047e01f2011f814f8047e0022011f82758047e07ae011f81f08047e018e011f827b8047e021e011f825e8047e02f2011f80c08047e0306011f84868047e1082011f84448047e0caa011f800c81982021f03c50087c13ac021f03d70087c13bc021f03e10087c13b4021f044b0087c0ae4021f01590087c02b4021f06e10087c1f04021f02b70087c05b4021f06490087c19fc105900fd8275803f607ae00fd8277803f6018e00fd8276803f60ea600fd824a803f6026600fd805681f0201f70119007dc03d401f7080b007dc205c01f704fb007dc0cec01f702d9007dc14a401f704df007dc135401f704d1007dc148c01f704cd007dc141401f70009007dc05e401f7012d007dc1a4401f7049d007dc041c10d9004181b0801061026004181ad8010609ee0041826a8010601f6004182948010609be04da8007c03d4001f00410007c0bcc001f034b0007c003c00930105011f401060082004983038012605fe004981788012605f2004982918012609ee0049807d8012609a20049826f8012609aa0049826d814a2008304ef0020c03d4008301190020c077c0083015d0020c13ac008300c70020c202c008307fb0020c08ec008301050020c205c008304fb0020c0cec008302d90020c0d6c008305290020c137c008304d50020c21b4008304d10020c041c008305230020c1274008304cd0020c04b40083050500044009604ea002582768009609e20025822580096002600258124800960f2e0025800080096006a0025815f8009600e20025849d80096004a038c801ac07d4006b064f001ac0774006b0615001ac0724006b063d001ac12bc006b06ff001ac10e4006b06d1001ac226c006b0429001ac075c09590025840c8009609ae0025826980096067e002582928009607120025827b8009609de002581c58009602ba002581f08009609d6002580638009609e2002582768009611be002581af8009610160025826c8009609ba002582c9800960a420025816f8009603ea002583cb80096069e002581e28009600920025801a80096004a0041813d80106046600418087801060236004180a580106028a004182da801060cfe004183ea8010602d6004180c78010602ca004180b780106097a00418004801060e8200418057801060a0a0041800d8010611a60041828b80106104e032a8012c0d3c004b03c50012c13ac004b03d70012c13bc004b015d0012c0f84004b00c70012c202c004b04d90012c1374004b05930012c1484004b080f0012c0e24004b02df0012c0bf4004b00410012c0034004b00df0012c009401fb00e5007ec03c401fb00fd008fc0ae4023f04bd008fc05e4023f0181008fc060c023f018f008fc2104023f0743008fc1954023f07d5008fc00640cad00f18117803c201cb03990072c047c01cb01230072c0394024f04530093c1154024f0803028d400d609e200358276800d611be003581af800d6069e003581e2800d610320035826b800d609a60035819f800d60a4a003581c4800d609ee00358277800d602ba003581f0800d609d600358063800d610160035826c800d609ba003582c9800d60a420035816f800d60f2e0035801a8049e00820127813d8049e021e0127808d8049e0296012780a28049e0b6a0127833f8049e0faa012780c78049e02da012780b78049e097a012783a08049e015a0127801c81f1a02370227008dc0a54023703c5008dc13ac023703d7008dc13bc0237015d008dc0f84023700c7008dc16f4023702b3008dc09d4023704bf008dc060402370183008dc061c0237018f008dc19540237065d008dc1f54023705b5008dc01d4023705ad008dc1f1c02370651008dc1d2c023703a1008dc09bc023705eb008dc23cc11e9010f81138043e0466010f84398043e09da010f82788043e03ea010f83cb8043e09de010f81528043e024e010f81958043e034e010f844d8043e0da6010f80f78043e0942010f80e78043e0326010f8479817f20083034f0020c0f14008304eb0020c0f5c008304ef0020c0574008300c70020c202c008304d90020c1374008305930020c14840083080f0020c0e24008302df0020c13b4008302750020c0bf40083000d0020c2094008303150020c248c008300df0020c0394008300f10020c03f4008302b90020c098c008304bd0020c147c0083017b0020c03cc008300410087c0f540e4d00fd8006803f609de00fd80ae803f607c200fd8275803f6018e00fd8276803f6089600fd8370803f60e3a00fd815b803f601e600fd825f803f6097a00fd82c7803f6015a00fd83ea803f602da07c68079c13bc01e703c50079c19f401e7000d0079c13ac01e703d70079c0f8401e705bd0079c060401e701830079c063c01e7053b0079c1d0c01e7065d0079c1f5401e703b7032b403c6001a00f18275803c607ae00f18277803c602ba00f181f0803c6018e00f182de803c6053e00f18025803c602b600f18329803c602f604bc8072c047c01cb0123006d4037e09d600df81eb8037e09de00df80ae8037e07c200df80638037e0b7a00df82768037e084600df81dc8037e0a7600df829e8037e0a7200df844e812f201b7080f006dc147c01b70507006dc115c1005004b814f8012e0456004b828f8012e0846004b81dc8012e0a7207288024c0d3c009303890024c13dc0093035f0024c202c009304d90024c1374009305930024c14840093080f0024c0cfc009302df0024c0e2c009304f10024c13b4009302750024c0de4009300f30024c0044009301c50024c2104009305850024c23c4009300090024c2434009300190024c006c009302730024c00b4009305050024c0c540093032b0024c1334009301b90024c2464009305230024c0bf4009304d10024c0394009304d50024c040c009300fd0024c14a40093055b0024c136c009302a10024c137c0093081d0024c114c0a11) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x41007cc0cd401f302cf007cc204401f3052b007cc0d1c01f3034b007cc135401f30523007cc14a401f304cd007cc136c01f30505007cc137c01f3020b007cc04b401dd0041813d8010609de0041807a801060232004180ef8010602ba0041827580106018e004182768010610160041826c8010609ba00418020803e6078a00f9807d803e6002200f9807e803e6053e00f9807c8047e023e012381d88048e0766012381f78048e11fe0123827b8048e038a012380878048e1082012382ba8048e0036012381658048e104e02c6808fc0044023f03c5008fc13ac023f03d7008fc13bc023f00f5008fc0464023f01df008fc0f84023f00c7008fc16f4023f011f0091c10540247041d0091c20a40247) (ReplayFast.packedGroup 2 0x10609d6004181eb8010609de0041807a801060232004180ef8010602ba004180638010609da004183fd8010610da0041808380106093a0041809780106031a0041809980106113a04bc8007c13bc001f00f50007c0464001f01df0007c2064001f04d70007c003c0083))))
def a9 : List (Nat × Nat) := [(7,0x3880fe07e03e41e40e807003201800ac054028812408003f81f40c204f02000c0040011), (18,0x7101fc0fc07c83c81e20cd060028812406002780c0040011), (26,0x7903c41d00ce05d82e016e0af0548288124090), (32,0x6b10e202a010007f03e818409e0300148080032011), (36,0x7101c007f03e81840a004f0248080032008), (37,0x1b68d5e0f906c835019207d02b00f00700320120080032008), (109,0x1abc1c00d403001680ac054), (111,0x1c405402000fe07d02a813c0600290120080032011), (114,0x1abc1c007f030017c0a804f), (120,0x36d1abc3880f906c832413008003f81f409e0290120080032011), (121,0x1c40bf82000fa07a03a01c806002d0148064024011), (126,0x1c404001fc0f406102f01600a004901800a4048020), (135,0x75635787101f80f9074036010007f03e81dc0c205602480c005a029), (141,0x75638196a03880f907903c41d00e006703341920c005782a014409204001fc0fa06e02f00c005a0290110060024011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10380638040e09da010382258040e0c72010384058040e09b20103826e8040e0572010380bb8040e07f2010380128040e0542010380908040e08020103819c8040e0656010382d78040e0dc2010380fb8040e034e010381458040e088a010382428040e03d2010383558040e11920103823a8040e03a6056e8012c0e64004b00db0012c114c004b04550012c200c0a35000f82778003e09d6000f80638003e0cca000f80088003e00de000f81eb8003e0512000f81f08003e001e00258081800960772002583c2800960e520025803d8009602ce0025843280096028e002580448182a001f04ef0007c13ac001f00c70007c1994001f006f0007c0f5c001f02890007c164c001f05210007c0574001f03e10007c16f4001f000f0012c19ec004b05b50012c1084004b03c70012c2224004b013b0012c160c004b009d0012c05b4004b058b0012c0edc004b066d0012c1d6c004b03fd02fa4003e0022000f82758003e07ae000f81448003e09de000f80ae8003e07c2000f82768003e0896000f815c8003e02ee000f81fc8003e015e000f800780096053e00258070800960dc2002582d080096056e00258243800960eb6002581fe8036a001f00110007c13ac001f006f0007c0f5c001f02890007c13bc001f015d0007c0f84001f00c70007c1c3c001f07850007c01ec001f01670007c16ac001f060b0007c106c10c900018038800061276000184058000609b2000183cb800060002000f81738003e05d6000f83f081a5a000307970000c004c000302490000c0afc000304ed0000c112c000304f10000c13bc000304eb0000c01c40003093b0000c202c000304d90000c1374000302b30000c09d4000300010007c237c001f00350007c0094001f00f50007c003c024f02e90093c13a4024f03970093c0d14024f03930093c0d9c024f03570093c23bc024f03e10093c0f14024f03d70093c183c024f04df0093c136c024f05290093c1354024f04d10093c148c024f04cd0093c1414024f00090093c01e4024f008b0093c1974024f06550093c048c024f00750093c01cc024f08770093c17ac024f01430093c00640e81000f807a8003e0f2e000f82788003e09de000f82768003e09d6000f80638003e001e012781a18049e09ce012781aa8049e05ca012781b28049e11de012781eb8049e0b86012781e28049e0c1e0127826f8049e09b6012782948049e09aa012782688049e0a46012782668049e0a0a012780048049e02f20127803c8049e01160127832e8049e0246012780398049e015a012782f58049e097a0127805c81f12024707430091c19440247000302f5403ee09d600fb81eb803ee09de00fb8063803ee09da00fb8006803ee0ff200fb844e81a2a001f01190007c13bc001f04eb0007c031c001f00f50007c13b4001f08190007c135c001f015d0007c077c001f000f007dc03ec024703350091c0d44024708110091c14ac024704f70091c1354024705230091c14a4024704db0091c137c0247060f0091c047c0247086d0091c1a44024707fb0091c056c0247017f0091c0634024706070091c1254024707b10091c08cc024703f70091c0c2c024708d30091c209c0641011f808c8047e09de011f82758047e020e011f80848047e0f26011f82108047e0296011f80a2816d201f704ef007dc03d401f70119007dc077c01f7015d007dc0f8401f704eb007dc031c01f705bd007dc13b401f70819007dc135c01f704d3007dc202c01f704d9007dc137401f703d7007dc00b401f700f9007dc03ec023f0233008fc047c0247017f0091c05e4024701870091c0634024700090091c1ec40247049d0091c1d4c024701070091c048c024f03eb0093c056c024f03f70093c1414024f00b10093c234c024f04cd0093c0f04024f05270093c1494024f0827028b4048e10160123826c8048e09ba012383f68048e10da012383478048e09be0123826d8048e0a520123826a8048e09a2012382918048e099a012383048048e0a0a012384138048e0762012383178215a023f03c5008fc13ac023f03d7008fc13bc023f00f5008fc0464023f01df008fc0574023f03e1008fc031c023f04ed008fc112c023f05bd008fc2334023f04bd008fc1a94023f0691008fc13dc023f02b9008fc0564023f00ad008fc1b84023f0447008fc0adc023f0109008fc1fb4023f068f008fc16d4023f07d5008fc0594023f016d008fc05d4023f07fd008fc1504023f08f1008fc1944023f07b1008fc0ebc0aa9010981f080426020e010982f88042602ea049c807dc046401f700f5007dc206401f704d7007dc134c01f702ff007dc0b1401f702f1007dc149401f70515007dc141401f70009007dc05e401f7012d007dc059401f704bd007dc1a9401f70691007dc127401f707d5007dc056401f7010702b0403e609d600f981eb803e6052a00f98277803e602ba00f981f0803e6023200f9807a803e609da00f9815d803e6001a00f9811d803e6053e00f9807c803ee02f600fb80bc803ee030200fb80c7803ee0f2200fb8478803ee121a00fb8420803ee0f8e00fb83ea803ee003200fb81e0803ee00ea00fb8055803ee0cd200fb8393803ee075e054e807cc0f1401f304eb007cc0f5c01f304ef007cc057401f303e1007cc031c01f304ed007cc112c01f308cd007cc12f401f304f7007cc0ae401f300ad007cc1b8401f3071d007cc1d0c01f302b7007cc05b401f305f10084400b609de002d807a800b60232002d80ef800b602ba002d8276800b61032002d826b800b6066e002d8409800b60a5a002d826a800b60a46002d8294800b609b6002d826f800b60082002d8303800b60466002d807c800b6031a002d83d8800b6093a002d81b8800b6020e002d8140800b6005a00fb8417821b201f30813007cc135401f30529007cc136c01f304df007cc13bc01f30119007cc077c01f3015d007cc0f8401f304eb007cc031c01f304ed007cc12f401f30691007cc02bc01f3086d007cc20dc01f30107007cc0dc401f3049d007cc013c0f15) (ReplayFast.packedGroup 3 0xdd83e080376111200dd84538037607a200dd82da8037601ba012780708049e0112012782d88049e0c160127813e8049e02e2012783db8049e0fa6012781518049e062a012780cf8049e085e07108081c13bc020704eb0081c031c020700130081c0afc020700710081c24ec0207036d0081c1994020703790081c01bc020703d70081c0a24020703890081c13dc0207080b0081c1364020704dd0081c164c020705210081c0574020703e10081c0924020705bd0081c09d4020701030093c19ec024f05b50093c1084024f03c70093c2224024f013b0093c05b4024f058b0093c1d6c024f03fb0093c0ff40049010382788040e089a010381278040e06da010382778040e02ba010381f08040e09d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4ef006ec057401bb03e1006ec031c01bb05bd006ec0374024f009d0093c05b4024f066d0093c1d5c024f060b0093c1d6c024f00290093c0224024f03f30093c16040a7900dd82118037609e200dd82268037609d600dd80378037607ae00dd84058037609b200dd826e803760b2600dd82908037609de00dd80ae8037607c200dd80638037609da) (ReplayFast.packedGroup 1 0x1bb0423006ec13ac01bb036d006ec01bc01bb03d7006ec0cfc01bb0389006ec0b7c01bb))))
def a10 : List (Nat × Nat) := [(0,0x1c407f03f01f20f207883341800a202780c0040011), (7,0x1d58d5e1c40bf03f81f80f9074038015c08003f81f40e4070030017c0a204c02480c005e0290110080032011), (18,0xd5e0e003001680ac054), (22,0xe203f81f80f906483001580a805102000fe07d030813c08003001600a4040011), (110,0xeac1c407e038019a0c005702b413208003f81f40dc06603001540a204902000c0052011), (124,0x35787101f80f907903a01920a804001fc0fa070030813c06002d0148080032011), (125,0x1c08d5e1c40bf04a02300a804001fc0c20300148080032011), (129,0xe205f81fc0fc07c83c81e20cf06683201800ae056828813209203f81f40c005f02a00c0052011), (132,0x1f808003e81d00c205e02d8140076020), (143,0xeac7030e203f81f80e004001fc0fa06102d814009e020), (145,0xaa812805400e0060029013009002200a)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35f001ec00f4010701290041c0de4010707650041c23840107013f0041c0554010701450041c05640107008300a4c0604091d014581e28051609d6014581eb8051609ca014582778051607c20145809680516028a014982da80526012206548096c13bc025b015d0096c0f84025b04eb0096c101c025b07d50096c1da4025b018f025f404a6078a01298275804a607ae01298277804a602ba012981f0804a6018e01298081804a601c20129832a804a60b6a012980ac804a61172012980c08123a01c304eb0070c0f5c01c304ef0070c031c01c304ed0070c060c01c300910070c123c01c300ad03e0400f609e2003d8276800f611be003d81af800f60702003d8129800f609d6003d81eb800f6044a003d81c4800f609ee003d8405800f609b2003d826e800f60b26003d8290800f6101e003d819f800f605be003d8277800f6018e003d8124800f6057e003d82de800f60532003d8159800f6054a003d8070800f6052a003d83b2800f60252003d809f800f602aa003d8096800f602b2003d803a800f60106003d8059800f6017a003d8058800f607f6003d8090800f6004a003d83b3800f6053a003d801e80526112e02fc8090c13b4024304f10090c07d4024303810090c13bc0243015d0090c0f84024304eb0090c031c0243044b0090c04840293040100a4c0cac029304b100a4c06940293092500a4c0a2c029305fd00a4c079410a1008382758020e00ea008381eb8020e0512008382778020e02ba008381f08020e018e008383e38020e0ca2008380018020e0072008382a58020e010606808096c13b4025b08e10096c0f14025b04eb0096c0f5c025b04e50096c0894025b039b0096c13bc025b03e10096c0924025b080b0096c1364025b04dd0096c0acc025b05110096c04b4029305b500a4c051402930091032a404b609da012d8470804b604a6012d8112804b609de012d80ae804b607c2012d8275804b6018e012d8124804b6057e012d8225804b609e2012d8159804b6054e012d8203804b60faa012d823a804b6031e012d8125804b603b2012d80db804b60422012d80968052611b20149814e8116a028b029500a2c0aec028b066900a2c144c028b074500a2c07ec028b026f00a2c0034028b048d0362404b6051e012d83b4804b60a02012d83af804b60422012d815c804b607f2012d846c804b610a2051e8070c0f1401c304eb0070c0f5c01c302890070c0e2401c304f70070c0e0401c304ef0070c057401c303e10070c031c01c305bd0070c202c01c304d90070c137401c303790070c004401c301030070c0384025b02a90096c0564025b08b90096c01d4025b01390096c02f4025b016d0096c162c025b03fb0096c049c025b00250096c108c025b075b0096c0fcc0a79012781528049e09da012782788049e03ea012781c08049e09de012780ae8049e07c2012782758049e018e012780908049e0802012781958049e0962012780d28049e0516012784488049e043a012782fe8049e08a6012780e7812d201c302a50070c0f1401c304ed0070c13c401c301f50070c13ac01c303d70070c202c01c304d90070c137401c305930070c148401c304ef0070c057401c303e10070c031c01c3067f0070c16d401c306550070c021401c3067d0070c023401c300910070c16a401c304230070c1f0401c307450070c09f401c304010070c02ac01c300e10093c0094024f070f0093c0494024f02fd0093c0cac024f01a50093c069c0da5010383ea8040e02da08888007c01c4001f093b0007c0e24001f04f70007c202c001f04d90007c1374001f05930007c1484001f04ef0007c0574001f03e10007c13ac001f00c70007c004c001f02bf0007c0db4001f000f0081c0d7c020700810081c0f14020706830081c19fc0207083b0081c1d24020701470081c05bc020707d502da4003e0512000f80008003e1276000f80388003e0702000f81128003e0026000f81248003e057e000f82768003e0896000f82788003e04ea000f81278003e001e0103806e8040e11da010384598040e0ad6010381018040e121e010381308040e11d6010380e98040e10a2010381158040e0ade0103822d8040e041e010383738040e08d20222806ec0db401bb04eb006ec0f5c01bb0389006ec13dc01bb0381006ec13bc01bb03e1006ec031c01bb080b006ec136401bb04dd006ec0a6401bb02b3006ec0de401bb00dd0081c0604020701850081c063c020708b90081c2194020701470081c02240c1500dd827880376089a00dd81278037609d600dd81eb80376051200dd82c9803760a4200dd82778037602ba00dd81f080376018e00dd827680376089600dd82de8037604ea00dd833280376097e00dd824780376056200dd80a380376057200dd80ad803760b6a00dd815380376084200dd81e380376111200dd84648037608ea00dd829e80376017a00dd80b680376117a00dd83ad80376117e00dd84a18037607e600dd84548037601b600dd81458037607fe04b08007c093c001f02890007c0004001f093b0007c01c4001f03810007c0894001f00130007c0924001f04ed0007c112c001f04f10007c09d4001f02a50007c003c01bb08ed006ec22cc01bb056b006ec080c01bb0261006ec23ac01bb0223006ec214401bb022b006ec083c08b5000f80388003e1276000f81b68003e09d6000f81eb8003e0712000f82778003e07c2000f80638003e0026000f815f8003e0532000f81598003e06f2000f800780376030200dd80c280376031e00dd845c8037610ca00dd80a3803760112060a8007c01c4001f093b0007c0de4001f036d0007c13ac001f03d70007c0e24001f04f70007c0004001f03810007c202c001f04d90007c1374001f05930007c1484001f033f0007c13bc001f015d0007c0f84001f00c70007c004c001f02490007c0afc001f05bd0007c0a64001f02b30007c1994001f000f006ec0bf401bb0103006ec108c01bb00dd0093c051c024f05b50093c0f1c024f08890093c14f4024f016d0093c0fcc0eb5) (ReplayFast.packedGroup 3 0x13b80448182a010703e10041c0a9c0107013b0041c232c0107056b0041c1d8401070293010e400f60022003d8275800f600de003d81eb800f60512003d8277800f607c2003d8063800f609da003d8444800f60ca2003d82da800f6028e003d8044800f60b62003d8305800f60802003d80c2800f6012a003d833d800f60e62003d81fc800f60046003d8014800f60056003d82a681d9a001f00010007c24ec001f00710007c0e04001f02250007c0e24001f04f70007c202c001f04d90007c1374001f05930007c1484001f033f0007c0b7c001f04ef0007c0574001f04eb0007c031c001f00130007c0924001f02bf0007c13c4001f04ed0007c0a64001f02b30007c003c007b028f001ec237c007b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d819f800f605be003d8277800f602ba003d8275800f6018e003d8009800f60492003d815f800f606f2003d809d800f6007a013f806e804fe0252035e809dc22e4027701810337400f6054a003d8008800f609de003d8275800f6018e003d801e804ee00f2013b804e804ee01c6013b80b6804ee0e62013b8139804ee0106013b82da804ee028e) (ReplayFast.packedGroup 1 0x3d8038800f61276003d81b6800f6001e003d8000800f60702003d8112800f60712003d827b800f61016003d826c800f609ba003d82c9800f60a42))))
def a11 : List (Nat × Nat) := [(7,0x3880fe07e03e41e40f1066830014409203f81f40c005101800a4040011), (30,0x7101fc0fc07c83c81e20cd064030015c0a204901fc0fa06001800a4040011), (65,0xbe05201f80f207883781a00cf051023810007f03e81940a004e02480ec052008), (110,0xe203f01f20f207883a01c00cd064030015c0ad051024810007f03e81800bc04e02000c0052011), (112,0x38812d04001fc0f405e02480c0052024), (129,0x2000fa07a032812407803801800b4052011), (144,0xe204e81f20f207703a01c00d006683241800af04901fc0fa06002f816c09c040), (147,0x38813a07c83c81dc0e807303801a00cd064030015e0a204901fc0fa06002f816c09c040), (148,0x3ab1c0c38808003f81f40bc04901800b4052011), (150,0xe205b810007f03e81c00cc06502f013805c02d), (157,0x7f02000fe07a033812407c03701800bc052011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12181448048609de012181f080486057e01218328804860f82012181428048602420127832f8049e02ca012780b88049e0e62012783368049e005205ea8090c11340243024f0090c08940243010d0090c21ac024306090090c096c0243019f0356402fe09de00bf802f802fe022a00bf8088802fe054a00bf8275802fe07ae00bf8144802fe07c200bf8063802fe09da00bf8405802fe09b200bf826e802fe017e0121807b804860022012180908049e024a012784368049e0fda0127826f8049e0d1e012782da8049e09b6012782098049e0a52012784038049e00de012780a38049e0112012782d88049e092e012781d98049e012a0127804e8049e0e62012783288049e0046012780148156a024b07f70092c05d41071012180088048611120121803c8048601c6012180b6804860e62012181398020a017f04eb005fc0f5c017f0289005fc13bc017f00c7005fc202c017f0817005fc13ec017f033b005fc0da4017f02d9005fc14a4017f04df005fc01bc017f04d5005fc183c017f0861005fc1344017f07f7005fc148c017f016d005fc05c4017f04cd005fc1944017f066d005fc1414017f05eb005fc2214017f0675005fc02240b69005f84058017e09b2005f828c8017e06ee005f84308017e01ee005f83fb8017e02ea08388007c0004001f00130007c0924001f02bf0007c13b4001f044b0007c13c4001f00710007c24ec001f080b0007c1364001f04dd0007c0a64001f02df0007c0e24001f033f0007c0e04001f04f70007c0894001f000f002fc0d3c00bf0901002fc0d7c00bf003d002fc0db400bf02530445400f60b26003d8290800f609de003d80ae800f607c2003d8275800f6018e003d8040800f60d06003d833f800f60b4e003d83c3800f604b2003d833a800f6007a005f825f8017e028e005f82da8017e0faa005f80b7819da007b0593001ec1484007b067f001ec0204007b015d001ec0f84007b003d002fc0f4c00bf03c9002fc161c00bf0649002fc162400bf0549002fc051c00bf0401002fc1b5c0f65003d81f0800f602ba003d8040800f60b26003d8290800f60cfe003d82d3800f60b52003d83a4800f60802003d80b7800f60faa003d8324800f60b6a003d8211800f60cf6003d81fc80092001f00010007c24ec001f00710007c0e04001f02250007c13bc001f015d0007c13ac001f00c70007c004c001f02490007c0afc001f04f10007c13b4001f02b30007c003c007b003d002fc237c00bf0253002fc0d7c00bf03c5002fc017c017f00bf0090c0484024b01590092c0494024f018102474048609da012181c08048611c2012182788048611be012181af8048604a6012180fa8048607120121827b8048609ca012181128048610160121826c8048609ba012182c9804860a42012182778048602ba012181f08048609d6012180638048608960121831c804860cfe01218093804860b6a01218289804860caa0121824280486049a0121846e8048603f6012180c1804860ad2012182518048611c6012182478048611b60121815c8048610a2045a805fc13c4017f04ed005fc237c017f035f005fc0f14017f0381005fc094c017f04eb005fc0f5c017f0225005fc13bc017f03e1005fc031c017f05bd005fc202c017f04d9005fc1374017f02b3005fc0a94017f00bf0090c0564024300750090c0494024300b30090c02f4024300b10090c0484029303fb00a4c00940293029d00a4c108c0293089700a4c14f4029303b9017e4049609d60125803a80496080a0125814a80496078a012581eb8049605120125840c8049609ae0125826980496067e012582928049605be012582778049602ba012581f080496018e0125813a804960f8e01258328804960e960125813780496000601258006804960eba0125817e80496091a012580c180496030e01258439804960cba0125847a8175a017f02a5005fc13b4017f0381005fc2384017f04f1005fc237c017f035f005fc094c017f01f5005fc0e24017f04f7005fc1394017f0225005fc202c017f04d9005fc1374017f0593005fc1484017f04ef005fc0574017f03e1005fc19fc017f0127005fc16d4017f0513005fc1954017f067d005fc2374017f00bf0092c108c024b084b0092c0484024b00250092c04940655012781c08049e04a6012781128049e054e012783ea8049e08ea012780b78049e0496012780ec8049e036e012781088049e0e820127846c8049e00360127822d8049e12460314802fc0f1400bf04eb002fc0f5c00bf0289002fc0e2400bf04f7002fc202c00bf04d9002fc137400bf0593002fc148400bf033f002fc0b7c00bf04ef002fc057400bf03e1002fc031c00bf05bd002fc13b400bf0379002fc004400bf01c5002fc040c00bf0129002fc1cc400bf0721002fc0e9c00bf0019002fc006c00bf005f0093c0aa4024f01590093c22e4024f00750093c04e4024f058b0093c0604024f00bd0093c0fec024f057b0093c0e8c024f012700a4c15340ecd005f81e28017e09d6005f81eb8017e09de005f81f08017e0cfe005f82da8017e0caa005f80428017e0122005f82d48017e0f82005f82008017e00be01498039805260a8e079e801ec0a24007b0001001ec24ec007b0071001ec0e04007b0225001ec0e24007b04f7001ec202c007b04d9001ec1374007b0593001ec1484007b04ef001ec13ac007b00c7001ec004c007b0249001ec0afc007b04ed001ec112c007b04f1001ec09d4007b036d001ec00f40293014500a4c0d7c0293024f00a4c04fc029308ed00a4c0a94029308b300a4c15ac0293026100a4c23ac0293085100a4c0a7c0293048d00a4c12640293032b00a4c00ac0c3d014582778051602ba014581f08051609d6014580638051601020145834180516078a0145833f805160b76014583a480516028e014580b7805160faa05b4809fc0894027f04ed009fc112c027f04f1009fc093c027f08ed009fc22cc027f056b009fc080c027f0261009fc23ac027f0223009fc2144027f022b009fc083c08b5) (ReplayFast.packedGroup 3 0x12781b58049e09b6012783078049e10c2012780378049e0a52012783fb8049e09aa012780b68049e02e2012782688049e0ca2012783368049e0a46012782668049e0a0a012784428049e0bd6012782da8049e011206748090c0454024301110090c0474024302a50090c13bc024303e10090c13ac024300c70090c0afc024304f10090c13b40243005f0090c0894024300bf0090c13dc024303e50090c1054024303610090c0dbc0243037b0090c0cb40243086d0090c07dc024304df0090c136c024305290090c1354024304d10090c148c024301210093c0604024f016d04314048607de01218266804860a0a012182788048609da012180fb8048600220121807b8048609d6012180378048607ae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x81300a4c14b40293006f00a4c13540293052300a4c14a4029304cd00a4c136c0293050500a4c137c0293060f00a4c2184029307f700a4c05b40293017100a4c19440293066d00a4c2214029305eb00a4c16d402930089033a4049e09d6012781eb8049e0512012782778049e018e012784058049e09b20127840a8049e067a0127816d8049e0a32) (ReplayFast.packedGroup 1 0x24f02a50093c13ac024f03d70093c0a24024f04ef0093c031c024f08190093c135c024f02750093c049c0293013f00a4c0d640293033700a4c0b440293))))
def a12 : List (Nat × Nat) := [(7,0xe203f81f80f907903c419a0c005102480fe07d03000c0040011), (30,0x3ab1abc3880fe07e038015808003f81f40e4060027013006002f0168088024011), (47,0xce064030010007f03e81840be04e02000ec040011), (95,0x1d583880fc07903c41a00c806002b814409204001fc0fa066030817c09c04001800a4040011), (144,0x7102020fc07903c419a0c806002b814409203f81f40cc06102f813808003001600a4040011), (146,0x8003f81f40c20550280124076020), (147,0xeac1c407e03e41e40f1074038019a0c906002b814409204001fc0fa066030817c09c04001800b0052011), (159,0x7101f80f907903c41d00e006f033c19a0c906002b815a0a8051024812004e), (162,0x3ab1c0c3880fe05702000fe07d01800bc05a029)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16781b58059e06b2016782948059e027e0167826d8059e09320167826f8059e064a0167843f821b2007f0227001fc13ac007f03d7001fc0a24007f04ef001fc0f84007f00c7001fc16f4007f04f1001fc13b4007f0299001fc0acc007f0275001fc06cc007f006f001fc053c007f0651001fc059c007f04f7001fc1024007f03ef001fc1054007f041d001fc107c007f0361001fc0e0c007f0829001fc093c007f0185001fc061c007f018f001fc23b4007f066d001fc02c4007f0649001fc22cc007f056b001fc15fc007f08eb001fc1544007f0233001fc00fc05fd016782758059e07ae016781448059e09de016780638059e0366016780378059e0ca2016780a78059e052a016780ae8059e07c2016782768059e0896016782de8059e10160167826c8059e09ba016781598059e05760167813a8059e0392016780b38075e031e01d780b88075e105201d782478075e0cda01d7815c8075e113a01d784288075e03ae01dd80ee807860b6a01e183078078611fe01e1826f8078610f201e1826d80786078601e1819b807860a5201e1839a80786027e01e1826a80786005601e1824c8078609a2085680eec05d403bb028900eec194403bb022700eec09d403bb02a700eec102c03bb042100eec0f1c03bb08b300eec1d0c03bb054100eec09bc03bb000300eec0ebc03bb027700eec220403bb077500eec155403bb029f02fc4075e09de01d782758075e00de01d783368075e07ae01d781448075e0ca201d7840a8075e067a01d7816d8075e09b601d7843c8075e0a5201d784428075e09aa01d782828075e09a201d78291813320393022700e4c13ac039303d700e4c0a24039304ef00e4c0f84039304ed00e4c112c0393063900e4c13c40393080b00e4c1364039304dd00e4c164c0393066300e4c16d40393060f00e4c137c0393051900e4c136c0393052900e4c13540393081300e4c093c0393013f00e4c23b4039308b300e4c15ac0393050d00e4c243c0393026100e4c23ac0393084f00e4c074c0393085100e4c08ac0393048900e4c15bc0393061300e4c084c039304690373406ce044e01b38275806ce07ae01b38144806ce09da01b38225806ce09e201b3813a806ce05aa01b381b5806ce053601b381ac806ce099a01b38127806ce027e01b38282806ce11da01b38459806ce0ad601b38487806ce04c201b38475806ce050e01b38428806ce053e01b38119806ce0ca201b3824c806ce05ee01b38192806ce0d32061e8093c0484024f04eb0093c0f5c024f02890093c003c024f04ef0093c0574024f03e10093c031c024f00010093c004c024f02490093c0afc024f04ed0093c112c024f05bd0093c13c4024f00710093c24ec024f080b0093c1364024f04dd0093c0a64024f02b30093c09d4024f012700d9c0894036701b300e4c06040393009d00e4c04cc0393016d00e4c20a40393069100e4c12fc0393048f00e4c1fd4039304f700e4c0ac4039302b900e4c02b40393085500e4c1a3c039301c100e4c19b40393014700e4c2134039305b500e4c15a4039302a700e4c1084039303c700e4c1bb4039308c900e4c11d4039305f100e4c14f40393044d00e4c22f4039303af00e4c22fc0393094300e4c09ac039308a900e4c156c0393028b033a40706100e01c181b4807060a5201c180778070609be04da80d9c13ac036703d700d9c0a24036704ef00d9c0f84036700c700d9c05ec036704f700d9c1024036703ef00d9c10540367041300d9c10740367036f00d9c0dec0367082900d9c01bc036700f700d9c00440367017900d9c06140367018f00d9c19440367073100d9c19b40367064900d9c00a40367055102bf405ee09d6017b81eb805ee09de017b80ae805ee07c2017b8063805ee1016017b826c805ee09ba017b80a4805ee00de017b80a7805ee02aa017b807b805ee1112017b83e0805ee024a017b82da805ee077e017b81e9805ee11ee017b847f805ee0212017b8432805ee0ac2017b80c781a4202ab04eb00aac01bc02ab03d700aac0a2402ab04ef00aac0f8402ab080b00aac0cec02ab081700aac13ec02ab02d900aac14a402ab04df00aac135402ab060f00aac134402ab052300aac133402ab050500aac16d402ab066300aac05c41109014f82778053e09d6014f80638053e028e014f80448053e097e014f80c28125a029304eb00a4c0f5c029304ef00a4c0574029303e100a4c031c0293080700a4c0da40293052900a4c03dc0293088900a4c136c0293012500a4c137c029300ef00a4c183c029300cd00a4c06340293017500a4c16d40293041900a4c1a44029305db04364049e09d6012781eb8049e09de012781f08049e10160127826c8049e07060127828c8049e06d6012781bb8049e01ee012780928049e019a012780778049e028e012780998049e02ea08648090c13ac024303d70090c0a240243000f0090c13bc0243015d0090c031c024300010090c004c024302490090c0afc024300710090c24ec024308190090c135c024302750090c0a940243011d0090c0444024301150090c0484024f02a90093c1044024f00750093c0524024f012700a7c053c02ab013f00aac22cc02ab035900aac0b4402ab052d00aac121402ab024d00aac07ec02ab068300aac19bc02ab052300aac1be402ab008700aac060402ab04cd00aac0a1402ab050500914053e09de014f80ae8053e09d6014f80638053e1016014f826c8053e0a32014f81b58053e10c2014f83378053e031e07f680a4c13ac0293007500a4c05640293040f00a4c0f5c029304ef00a4c0574029300c700a4c16f4029300f700a4c0044029308b900a4c04ec0293012500a4c01e4029300b300a4c0b540293055700a4c1cc40293072100a4c02c4029303a300a4c0e9c0ed5012782778049e02ba012782758049e018e012784058049e09f6012781b48049e09be012783378049e10c2012780c781fda024302a50090c0a24024302490090c0afc024302750090c0484024f012700a4c13dc0293036100a4c04fc0705) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4ef001bc0574006f03e1001bc031c006f0001001bc004c006f0249001bc0afc006f05bd001bc01c4006f093b001bc0a64006f02b3001bc0484006f003f001bc1014006f0411001bc1034006f040f001bc0564006f0075001bc123c006f0181001bc0614006f0187001bc0634006f018f001bc22e4006f0651001bc02c4006f07f5001bc0ec4006f0127001bc06cc006f014d001bc19b4006f0757001bc00a4006f0551001bc15fc006f0649001bc176c006f03d3001bc156c006f0743001bc0fdc006f003703a94049e08220127840b8049e06d2012782948049e029a012783368049e09aa012783ab8049e09a2012780148049e0a46012782f58049e099a0504801fc0484007f0289001fc003c007f04ef001fc0574007f03e1001fc13ac007f00c7001fc0004007f0013001fc0924007f02bf001fc13b4007f044b001fc18e4007f04f1001fc01c4007f093b001fc202c007f04d9001fc1374007f0275001fc049c007f0227001fc00fc02cf007f00b3c060402cf013300b3c05b402cf082900b3c1a4402cf04bf00b3c123c02cf07f500b3c214c02cf04f700b3c0ac402cf02b900b3c02b402cf085500b3c214402cf016700e4c053c0393084d00e4c16d40393056900e4c0a9c0393042100e4c1bb4039305f100e4c1d6c0393086d00e4c0a8c0393051900e4c22cc0393084f00e4c243c039301d300e4c15bc0393048900e4c084c0dcd016782778059e09d6016780638059e04920167815f8059e100e) (ReplayFast.packedGroup 0 0x6f04eb001bc0f5c006f0289001bc003c006f))))
def a13 : List (Nat × Nat) := [(27,0x3880fe07e03e41e40f1066830015c0a204901fc0fa03001600a4040011), (164,0x7560e204a01fc0fc07003201800ae04001fc0fa066030817808003001700a4040011), (167,0x1c404001fc0fa06b02f00c005e026), (170,0x3ab07102500c806002b814409204001f40f406a033012008003e01800bc052011), (189,0x3ab07102500fe07e03801900c0057028812408003f81f40e0066030817809804001800a4040011), (224,0x160064030015c08003f81f40c205402000b8040011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d70080c0acc020302750080c00fc020308170080c23f4020301670080c0404033b018d00cec063c033b019b00cec2404033b08b700cec2174033b036100cec0684033b047500cec092c033b019d00d9c13dc036702ad00d9c10840b69019d8276806760342019d823a806760422019d82778067607c2019d83fa8067602ba019d82788067609d6019d813a806760be2019d83ad8067610da019d815180676021a019d8373806760de6019d818680676033a01b380fc806ce122601b38463806ce093201b384178215a034301cd04874066e09e2019b82768066e0896019b84348066e09aa019b82948066e09b6019b840a8066e044a019b82778066e07c2019b831c8066e09d6019b840c8066e09ae019b81a38066e1222019b81278066e089a019b809f8066e04a2019b84878066e04c2019b845e8066e11d6019b80e98066e10a2019b80fe8066e053e019b81198066e0456019b82448066e0ade019b824c8066e0bf2019b83a78066e0e0e019b83648066e0386019b81858066e054605e08080c183c0203068f0080c148c020304cd0080c13bc0203015d0080c0f84020304eb0080c031c020304ed0080c112c020305bd0080c13c4020302990080c1a44020301270080c05ac020301750080c05c4020308290080c12fc0203048f0080c13dc020301470080c0ae4020300af0080c029c020300ad0080c16d40203066d0080c10840203017b0080c21b4020303e70080c042c020308810080c14140203074f0080c15040203029f0080c0404033703cd00cdc1b840337060700cdc17ac0337044700cdc21cc0337002900cdc19d40337088300cdc13fc0337073900cdc0a2c0337034700cdc0c840337021300cdc06840337019b00d9c06fc0de1017b8277805ee09d6017b8063805ee09da017b8437805ee10fe085680b3c206402cf04d700b3c13c402cf04ed00b3c112c02cf08fd00b3c092402cf086900b3c135402cf052900b3c136c02cf081500b3c137c02cf02a500b3c047402cf06a300b3c215c02cf087b00b3c04fc068d012782758049e09de012780638049e02ba012783488049e07c2012783fa8049e10c2012784368049e10520127825f8049e0be2012782ed8049e028e012782108049e0aba057e801fc183c007f04ef001fc0574007f04eb001fc031c007f00f7001fc0494007f00ef001fc2184007f018d001fc12fc007f0691001fc2164007f0147001fc21b4007f05b5001fc1084021100378007800de09de003780ae800de07c200378275800de018e00378000800de002600378124800de057e0037849d800de10160037826c800de09ba0037813a800de05120037801b800fe051a003f8376800fe007e012781138049e024e016782068059e081e016780ac8059e09ee016780b3805ee0302017b80b6805ee0d22017b832c805ee0fea017b8426805ee0562056880b3c13ac02cf007500b3c0f1402cf03d700b3c0a2402cf04ef00b3c057402cf03e100b3c031c02cf074b00b3c1d7402cf018300b3c200402cf065d00b3c0b5402cf029b00b3c048c02cf04cd02824049e05120127813a8049e051a012783768049e078a012782778049e02ba012781f08049e09d6012780638049e09da012782258049e10160127826c8049e09ba012780938059e0302016780488059e0266016780b68059e0d220167832a8059e0fea016783ea8059e10aa016782da8059e09ee0167820e8059e0b4a016783248059e056201678157815a2024f02950093c13ac024f03d70093c0a24024f04ef0093c0574024f03e10093c031c024f04ed0093c112c024f080b0093c1364024f04dd0093c0acc024f012700b3c01bc02cf080100b3c186402cf07cd00b3c1f5c02cf065100b3c1a4402cf000300b3c003402cf013d00b3c1fd402cf00b500b3c215402cf011d00b3c216c0289013d8277804f60102013d8275804f600de013d80b7804f602e2013d833c81cd2016b04eb005ac13bc016b00c7005ac0574016b0801005ac1a44016b0289005ac1864016b006f005ac0f5c016b03e1005ac13b4016b044b005ac16f4016b02bb005ac1fd4016b07d5005ac2154016b0669005ac1a3c016b0145005ac04f4016b04f7005ac1c6c016b03ef005ac107c016b054f005ac02c4016b00b503364049e09de012780ae8049e09d6012780638049e09da012784038049e05aa012781b78049e06d60127814d8049e0a520127827b8049e099a0127826d8049e0a0a0127826f8049e017e012780908049e031e012783488049e112a086c8090c183c0243067f0090c13bc0243015d0090c0f84024304eb0090c031c024307d50090c176c024305b50090c21b4024300850090c169c0d2100bf81e2802fe09d600bf81eb802fe051200bf8277802fe02ba00bf81f0802fe018e00bf82de802fe0fee00bf8211802fe0ffa00bf82a0802fe024600bf81de802fe00e605ea801fc00dc007f000f001fc13bc007f015d001fc0f84007f04eb001fc031c007f0013001fc0afc007f093b001fc00fc017f00bf0090c0604024301330090c05b4024306650090c1fd4038100bf8275802fe00ea00bf81e2802fe07ae00bf8277802fe018e00bf845c802fe0e9600bf81b4802fe1002075c801fc00dc007f03c5001fc003c007f04ef001fc0574007f03e1001fc13ac007f00c7001fc0004007f0013001fc0924007f02bf001fc13b4007f044b001fc01c4007f093b001fc202c007f04d9001fc1374007f003f005fc0604017f0091005fc0274017f00bd005fc04cc017f016d005fc1a44017f065d005fc1954017f07f5005fc1f54017f0855005fc0704017f068f005fc16d4017f0081005fc1e74017f04f7005fc216c017f0675005fc12c4017f07c5005fc006c017f03ef005fc0fb4017f011d005fc151c0f3d003f8277800fe09d6003f8063800fe0532003f8159800fe007e00bf80bd802fe09ee00bf81b7802fe10020828801fc0a34007f04ef001fc13ac007f0111001fc017c007f00ed001fc0894007f0011001fc02fc007f07cd001fc0dbc09ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x87813a8021e10d20087826a8021e0a5e008782948021e09b60087826f8021e102a008783078021e044a008783478021e02020087803b8021e0d06008783378021e029a008780438059e016e016780be8059e030a016780c68059e031e016783ab8059e096e016783fa8059e04e6016780148059e0056016780778059e10c20167840b8059e03360167847e8059e12020167845b8059e10ba016784898059e05a20167848e8059e0a0a05d88080c00040203093b0080c004c020302490080c00dc020304f10080c13b40203044b0080c21a4020304d50080c14a4020304db0080c2054020302250080c137c0203060f0080c20640203052f0080c003c020304ef0080c0574020302bf0080c01c40203) (ReplayFast.packedGroup 2 0x80c13bc020308070080c0dbc020303690080c14a4020304f70080c03dc020304db0080c0494020304df0080c04840203017500774021e006e008780078021e09de008780ae8021e07c2008782758021e018e008780008021e0026008781248021e057e008782768021e0896008782788021e00e20087849d8021e10320087826b8021e09a6))))
def a14 : List (Nat × Nat) := [(27,0x1c407f03f01f20f207883341800ae05102480fe07d01800a4040011), (31,0x35887101f808003f81f40cc06102480bc040011), (67,0x1c407f03f01f20f207883341800ae05102480fe07d01800b0040011), (90,0x1abc38817c07f03f01f20f207402b810007f03e81c00d2066030812006002f01680a404001e00c004400c004), (95,0x2aa071025008003f81f40c205501800b4052011), (128,0x1c407e03c81900c005702000fe07d033018408003001700b4040011), (144,0x75635887102f80fc04001fc0fa066030815006002d), (147,0x1ac438817e0be03f010007f03e81c00cc06102600bc058022), (158,0x1c40be84a007c03001780b4052011), (189,0x2e807102fc11e07c83c81d00cf064828812408003f81840b6020), (208,0x7c83b81d00e7067832416e0a9)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ed0023c09d4008f07c50023c12c4008f00530023c21b4008f004d0023c17ac008f00d50023c011c032f07ff00cbc1ed4032f02f700cbc0a7c032f087300cbc220c032f019700cec1b14033b0461045a4013606d6004d80268067600a2019d818780676064a019d8491821ea00a7036b0029c014c033b004f00cec0c94033b030f00cec248c10f5016782778059e09d6016780638059e010206828076c057401db08070076c0da401db05290076c03dc01db04db0076c049401db04df0076c070401db08610076c0634091d0055804380156051a0055801b80156001e005582778015602ba005581f08015609d6005580638015600020055800980156057e005580388015612760055802a803b601da016780408059e02ce019d80c78067602ca019d80b78067602e2019d80b9806760d22019d833b806760962019d81d980676026a019d8307806760336019d82da8067609ee019d81f282162033704ef00cdc13ac033700c700cdc13b40337014700cdc19ec033700ad024b404d6049201358276804d610160135826c804d609be0135828c804d6026a019b826d8066e049a019b812a8066e0496019b82948066e08ea019b826a8066e04c2019b82db8204202cf04ef00b3c03b402cf008100b3c057402cf03e100b3c13ac02cf00c700b3c092402cf02bf00b3c202c02cf04d900b3c137402cf027500b3c1fd402cf07d500b3c040402cf010700b3c05e402cf018300b3c061402cf018900b3c169c02cf04b100b3c0abc02cf03b300b3c04d402cf012100b3c13dc02cf03e900b3c0fb410d901358277804d6010201358275804d60cea01358113804d6049201358276804d6089601358278804d610160135826c804d609be0135828c804d609b601358294804d609aa01358268804d610220135845b804d610ba01358462804d6025e01358282804d6099a01358291804d6077e013581e0804d60e8e0135839a804d604e201358489804d603fa06f68097c0204025f07c50097c17ac025f09210097c24240cd9010782778041e07c2010783fa8041e02ba010782758041e018e010782768041e0896010783488041e10520107825f8041e091e0107827b8041e028e0107815c8041e0b6a010784288041e09c6010784168041e0a3e0107815b8041e045606e08080c202c020304d90080c0a940203011d0080c2184020304df0080c1464020304db0080c14a4020304d50080c1344020308110080c217c10ad00ed8146803b609de00ed80ae803b607c200ed8275803b6018e00ed8124803b6057e00ed8278803b609da00ed840c803b604ea00ed8403803b60a5e00ed816a803b606de00ed81b5803b6053600ed81a4803b60a5200ed8268803b609ee00ed8266803b6116e00ed842e803b6034200ed826d803b60a0a00ed823a803b609be00ed8156803b60c1e00ed844c803b60cfe00ed81e5803b60faa00ed83fe803b602d600ed80c7803b602de00ed8348803b602f600ed833b803b60e8200ed8436803b6016e00ed800c803b6053a00ed82f5803b610f600ed832d80c9200ab0087002ac0a3400ab000f002ac13bc00ab015d002ac0f8400ab04eb002ac031c00ab0013002ac0afc00ab093b002ac040400ab0081002ac04bc00ab018f002ac059400ab0175002ac05bc00ab0171002ac05cc00ab0691002ac1f1400ab0677002ac19d400ab04b1002ac0ecc00ab00ed002ac044400ab0107002ac12fc00ab049d002ac051c00ab00f7002a403b6020200ed8146803b609de00ed8405803b609b200ed826e803b601da0135807b804d6007e01358092804d609be013583f6804d609b601358347804d60a520135826a804d609a201358291804d6099a01358282804d60bd601358011804d6002a072a8097c021c025f04ef0097c24ec025f00130097c0afc025f000f0097c0404025f00810097c0a34025f015d0097c0f84025f04eb0097c031c025f04f10097c13b4025f080b0097c1364025f04dd0097c09d4025f07f50097c1f54025f012f009ac05e4026b0183009ac0614026b0189009ac0634026b0867009ac1f14026b0675009ac12c4026b027d009ac0ecc026b013500b3c015402cf00f700b3c00fc02cf088d00b3c127402cf075300b3c137c02cf02a300b3c041c02cf010d00b3c0a7c02cf010500b3c136c02cf07ed00b3c14a402cf068f00b3c135402cf056100b3c134402cf031700b3c0bfc02cf052300b3c113c02cf082700b3c133402cf056500b3c0cb402cf050500b3c00ac0ad9005581d98015609de0055819d8015601da005581bd8015600aa055e809ac13bc026b03e1009ac0574026b07d5009ac1fd4026b0101009ac0a34026b04f1009ac202c026b04d9009ac1374026b0275009ac0444026b0115009ac2184026b00ed009ac1fb4026b04df009ac03dc026b068f009ac136c026b0561009ac14a4026b065f009ac1354026b02a3009ac0434026b04d1009ac0c5c026b0523009ac113c026b04cd009ac1594026b0505009ac15b4026b002302f5404be0026012f815f804be09de012f81f0804be02ba012f83ea804be001e012f83fa804be0102012f8275804be018e012f8000804be0492012f8276804be0896012f849d804be1016012f826c804be09ba012f8348804be02ce012f8414804be097e012f8247804be09ee012f80a3804be0572012f8053804be0242012f82da804be09be012f847f804be10aa012f8416804be0fda012f827d804be025e0135809a8066e026e019b81ea8066e07a6019b815b8066e0542019b832e8066e0f8a019b833a8066e0bd2019b83708066e0abe019b819c80bc202cf04eb00b3c13bc02cf00c700b3c057402cf069100b3c0f8402cf07d500b3c1fd402cf008100b3c13c402cf04ed00b3c202c02cf04d900b3c137402cf02a500b3c047402cf011100b3c017c02cf086100b3c1fb402cf022500b3c137c02cf04db00b3c14a402cf04d500b3c134402cf085700b3c07dc02cf086300b3c13dc02cf05b500b3c19fc02cf014700b3c19ec02cf078700b3c02b4092d) (ReplayFast.packedGroup 3 0x3490023c03b4008f00470026c063c009b048f0026c0a94009b011d0026c217c0649004782778011e057e004782758011e018e004780ac8011e01da004781a48011e06d6004780ae8011e07c2004781248011e09e20047813a8011e0fea004780808011e091e004780be8011e02fe0047802380136016e004d825b80136061e004d848f801361246004d817b8013610f6004d83c080c92008f04eb0023c0564008f02bf0023c13bc008f00c70023c123c008f01890023c060c008f036b0023c2174008f02250023c0aa4008f08b70023c11d4008f024b0023c15a4008f02110023c201c008f05290023c136c008f04df0023c0b54008f029b0023c1334008f05050023c0924008f06390023c13c4008f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4781eb8011e09be004783078011e01de004784308011e031a004780998011e02ea004780668011e0d22004784448011e10da004782da8011e083205da801bc003c006f04ef001bc0574006f04eb001bc031c006f0001001bc004c006f02bf001bc01c4006f093b001bc09d4006f00370023c021c008f00550023c0564008f01670023c0dac008f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4780638011e09da004781ae8011e06c2004784098011e06b6004781128011e04a60047827b8011e09aa0047807b8011e1116004782948011e024a004781a38011e09b6) (ReplayFast.packedGroup 0 0x4782778011e02ba004781f08011e09d6))))))
def a15 : List (Nat × Nat) := [(27,0xe203f81f80f907903c419a0c0057028812407f03e80c0040011), (35,0x7101fc0fc07c83c81e20e006683201800af05602000fe07d033018409c04001800b0040011), (118,0x1900c005702000fe07d03b018408003e01d80b8040011), (131,0x6af0e205f82f80fc07c83c81d00c904001fc0fa06603201840bc02f), (151,0x55409704b02200e805c02b815203e01e00ec06002f0168080022006), (154,0x358071025c12c08804041f20f2078838019a0c906002b8144092033013808003e01e00c005e02d0140080024011), (179,0x1c407f02000fe07a03380c005e02d), (205,0x7102fc12e07f02000fe07d03580c005e02a)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10181f38040608460101805f804060a0a010182a080406099a010181dc80406077601018293804060a2a0101828b8040604660826806ac089c01ab0295006ac13c401ab04ed006ac237c01ab028f006ac13bc01ab015d006ac0f8401ab04eb006ac031c01ab044b006ac202c01ab04d9006ac0acc01ab02bb006ac137c01ab0519006ac136c01ab0253006ac14a401ab04d5006ac134401ab0811006ac015401ab03d7006ac0f1401ab048f006ac12fc01ab0655006ac0ae401ab00af006ac02b401ab0769006ac214401ab074b006ac055c01ab0925006ac19a401ab0857006ac19dc01ab00b7024f4021e044e008782768021e10160087826c8021e009a0087826f8021e0a32008780438035609b600d58129803560a5200d584458035609aa08108026c13bc009b03e10026c1fd4009b04eb0026c031c009b015d0026c1a44009b085900264021e09de008781f08021e02ba008783ea8021e044e008782758021e018e008782768021e0896008784058021e09b20087826e8021e09be0087828c8021e09b6008781298021e11c2008782948021e09aa008782688021e00aa008784148021e091e0087827b8021e0572008782728021e10a200878043803560a2600d581268035611ba00d580fd803560e3a00d582518035611c600d581158116a010f04ef0043c0f84010f07f50043c13ac010f00c70043c0574010f06910043c13b4010f044b0043c2154010f07ed0043c04cc11290055812980156044e005582768015609e2005580fa8015608960055815280156023a0055842b80156034a00558492801561096005584288015611ba08928029c089c00a704ed0029c13c400a701f50029c237c00a704ef0029c057400a703e10029c18e400a704eb0029c206400a704d70029c0d7400a703370029c0d8400a702d10029c204c00a7052d0029c094c00a708e10029c148c00a704f70029c135400a7088b0029c133400a704e50029c14a400a703470029c141400a704db0029c0f5c00a704df0029c183c00a70053002ac060400ab018f002ac0154010f04070043c144c010f04850043c0934010f08dd0043c07ec010f05690043c128c010f08e30043c236c010f045b0043c08bc010f06c50043c19c4010f08f90043c10ac0911005584098015609aa005582948015609b60055826f801560c1e005581cd801560a22005581a38015606c20055827b8015604a600558113801560b6a00558280801560cc60055847d8015603b20055814380156001a005582fe8015605ea0055825180156046608728029c13ac00a703d70029c13bc00a7015d0029c031c00a704ed0029c1a4400a7004d0029c05ac00a7016d0029c05ec00a7086d0029c0a7400a709250029c215c00a7011d0029c123c00a700af0029c02b400a707390029c19440d31004d82758013609de004d80638013602ba004d8348801360c1e004d81f0801360fea004d84308013610da004d825f801360be2004d82ed801360842004d820c816d2008f04f10023c13b4008f00370023c237c008f028f0023c003c008f04ef0023c0574008f03e10023c0004008f00130023c0afc008f04eb0023c01c4008f093b0023c202c008f00470026c013400a701790029c060400a701830029c063400a7018f0029c235c00a708670029c1fd400a707d50029c021c00a704df0029c136c00a705290029c135400a708110029c0f1400a7065d0029c014c00a9008782778021e07c2008783fa8021e01de008780908021e06f604f6802ac13ac00ab03d7002ac13b400ab04f1002ac07d400ab04ef002ac057400ab080b002ac136400ab04df002ac146400ab04db002ac13ec00ab0253002ac14a400ab00f7002ac004400ab07c1002ac135400ab00fd002ac127400ab0721002ac1cc400ab0287002ac0f0400ab04d1002ac041400ab02a3002ac043400ab0271002ac09cc00ab05fd002ac148c00ab0607002ac182400ab01ef002ac07ac00ab042f03884014e078a005381eb8014e09b20053826e8014e023a005380888014e022a005384308014e0fda0053826f8014e0d1e005382da8014e09f60053827b8014e01ee005380088014e0f82005381f78014e0e42005383988014e00e60053800c8014e0a8a076a8026c24ec009b00710026c004c009b02bf0026c0004009b000f0026c00dc009b04f10026c13b4009b08df0026c011c009b02490026c13bc009b004d0029c059400a701750029c235c00a70053002ac204400ab034b002ac135400ab00f7002ac14a400ab0125002ac136c00ab00ef026f4014e02ca0053846b8014e02de005380b68014e051e005382778014e02ba005381f08014e09d6005380638014e09da005381598014e07ae005381e28014e0ffa0053832a8014e00a60055824780156097e00558056801560ed2005583a1801560ca2005583e08015600060055819d8015605b205528029c0a3c00a704ef0029c13b400a7080b0029c0acc00a7011d0029c017c00a702250029c094c00a70053002ac13ec00ab0327002ac137c00ab01a5002ac1a8c1121005382758014e07ae005382778014e018e005382768014e01ee005380088014e0f82005383988014e00e6005380568014e0ed60053832c8014e02a607688026c13ac009b04ef0026c031c009b015d0026c1a44009b03e10026c13b4009b080b0026c1364009b04dd0026c1fd4009b004d0029c20a400a7048f0029c12fc00a704f70029c0ac400a701210029c137c00a705190029c136c00a704fb0029c089400a705290029c03dc00a704d50029c014c00ab088b04084014e09de005380ae8014e078a005380878014e053e00fc8026c13bc009b03e10026c1fd4009b04eb0026c031c009b015d0026c1a44009b04ed0026c13c4009b01f50026c202c009b04d90026c1374009b02a50026c0474009b01110026c017c009b08610026c1fb4009b02250026c094c009b04df0026c1a3c009b04db0026c14a4009b04d50026c1344009b05230026c215c009b08630026c21ac009b04f70026c19fc0db9) (ReplayFast.packedGroup 3 0x39806a800e60c1e00398347800e6007200a781a68029e0a5600a781678029e04a600a7802a8029e02f600a782918029e091e00a784368029e099a00a780578029e014e0105814e80416084601058440804160a0a01058492804160a820105842b8041607920105834c81ce20073060f001cc1a3c0073016f001cc05b4007304eb001cc13bc007300c7001cc057400730691001cc0f84007304ed001cc0f5c007303c5001cc195400730101001cc20a40073048f001cc13dc007300ad001cc19fc007305b5001cc1d0c00730741001cc1084007300390082c0424020b01df043640406078a010182758040607ae010182928040602da010182778040607c2010182de8040609da0101808e8040610c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x82d0043c1fb4010f05690043c0f54010f02b70043c0a84010f08db0043c1eb4010f06130043c248c010f06090043c0c240a4500398029800e6044e00398277800e602ba003981f0800e609d600398063800e60b7a00398276800e610320039826b800e609a600398348800e6010e003980b5800e602ca003980b6800e602ea003980b7800e611ae) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4d90043c1464010f02530043c0afc010f04ef0043c0f84010f07f50043c089c010f04ed0043c13c4010f01f50043c0574010f02490043c18e4010f04dd0043c2134010f) (ReplayFast.packedGroup 0 0x10f04df0043c136c010f05290043c1354010f04d10043c202c010f))))))
def a16 : List (Nat × Nat) := [(28,0x7102fc0fc07c83c81e20e806683241800af051024810007f03e81980c204e02000c0040011), (35,0x1c407f03f01f20f207883341900c005102480fe07d03300c0040011), (38,0xd621c40bf05f01f808003f81f40cc061), (41,0x7101f80f907903c41d00cd064830015e0a204902000fe07d033018409c04001800b0040011), (42,0x2e807101f20f207883a019e0cd06482bc14409203f81840be04e), (67,0x1d58e046b00e205f023810107e03e41e20cd064830015e0a203f81f40d406102b0138080020), (128,0xd625d20e205f41f20c9051024810007f03e81840be03001680a4044011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3981a1800e609ce00398477800e60c1e0039826f800e609b600398294800e609aa00398268800e60a4600398266800e60a0a003981c7800e609f200398277800e609d600398063800e609da00398225800e609e200398405800e609b20039826e800e60b26003981b2800e610d200398480800e607ae00398008800e600de0039801b800e60e86003981e78003a006f00f7001bc0dcc006f04e7001bc23bc006f04f1001bc13bc006f080b001bc1364006f04dd001bc164c006f007b001bc01e4006f009d001bc1c84006f0731001bc2454006f0017001bc0e7c006f05e9001bc00ac006f031b001bc0c0c006f0331001bc071c0721000f82758003e07ae000f84448003e001e003780a381842001f04eb0007c01bc001f00110007c0f5c001f04ef0007c031c001f04ed0007c2224001f06510007c1844001f00890007c16c4001f060b0007c0254001f07210007c1cc4001f03a90007c00a40bd5000382778000e09d6000380638000e0002000380098000e04920003815f8000e09e2000382768000e00e20003849d8000e10320003826b8000e09a6000384058000e09b20003826e8000e07c2000380ae8000e001e0003801b8000e0072000382088000e081a000382078000e02b2000382928000e09ee000380238000e044e000380228000e00a6000383078000e00be000380bf8000e02f2000380c08000e0306000380c38000e031e0003846b8000e0fea000384308000e0006008781a68021e0a56008781678021e014e008782918021e10ae008782668021e0fce008782828021e0616008784918021e010e00d58419803560fe200d5834c80356016e07c48043c094c010f04ed0043c13c4010f01f50043c13bc010f03e10043c0924010f02bf0043c18e4010f084d0043c21b4010f08050043c15a4010f05f10043c0adc11b5000381138000e052a000382078000e09ee000382758000e02b2000382088000e080a000382778000e07c2000380638000e0b7a000381598000e04ea000381eb8000e078a0003803a8000e0f8e000383288000e0162000383a58000e0cba000381378000e0006008780068021e07620087820b8021e02460087808d8021e04a608f4802fc089c00bf04ef002fc057400bf04eb002fc031c00bf04ed002fc206400bf04d7002fc134c00bf048f002fc196400bf011d002fc218400bf02b1002fc1fdc00bf088b002fc040400bf034d002fc029c0641005381138014e09d6005380ac8014e0822005382778014e018e005382de8014e09da005384058014e09b20053826f8014e0a320053826d8014e04a6005382948014e11160053826a8014e09a2005384088014e00aa005382918014e07ae005381e28014e00ea005382478014e099a005380c08014e0306005380c38014e0cba005380588014e0246005381d881412008b02270022c13ac008b01590022c1044008b04f10022c13b4008b08df0022c13bc008b015d0022c0f84008b00c70022c16f4008b08190022c135c008b035d0022c0b44008b08130022c14b4008b02530022c029c008b04d50022c0154008b05230022c222c008b08570022c14a4008b048f0022c1334008b03470022c136c008b017f0022c0604008b01870022c063c008b05050022c0f5c008b00750022c137c008b07f50022c1944008b00b10022c1a64008b00450029c20f410d9004782758011e02b2004782088011e09e2004782768011e11be004782778011e07c20047815f8011e008e005380298017e00be008780bc8021e0302008780c18021e031a008780c78021e11ae008783fa8021e01de0087840b8021e05b2008781a58021e0a52008781eb8021e078a0087803a8021e09aa0087832e8021e09a2008780918021e0a46008782668141200bf04ef002fc057400bf04eb002fc031c00bf0249002fc0afc00bf04ed002fc123c00bf0659002fc047400bf005f0043c2184010f06a30043c0ac4010f02250043c1fdc010f010b0043c05d4010f087d0043c0c9c010f01a504484014e09d6005380ac8014e081e005381478014e09de005380ae8014e07c2005380638014e0b7a005382768014e10160053826c8014e09be0053828c8014e09b60053827d8014e044a005381298014e0a520053807b8014e11160053826a8014e024a005384088014e0272005381e28014e00220053803a8014e1172005382c58014e03020053803c8014e0122005381d88014e0d22005382478014e0d16005383988014e0cba0053808e8014e0aae005381d181daa008f04ef0023c13b4008f04eb0023c0d74008f08130023c0d6c008f02250023c094c008f04d50023c03dc008f088b0023c14a4008f01250023c0d1c008f04db0023c22e4008f04df0023c04cc01dd0039801b800e6001e00398277800e607c200398000800e6002600398124800e6057e0039849d800e6008e00398029800e60072008780c78021e0fea0087804380356024200d5827b8035607d200d581f6821b2010f02bf0043c0924010f00390043c05e4010f08d70043c063c010f01870043c060c010f01810043c05fc010f017d0043c014c010f04ef0043c0f84010f04eb0043c031c010f04f10043c13b4010f080b0043c1364010f04df0043c1464010f04db0043c14a4010f04d50043c1344010f08110043c0154010f03d70043c0f14010f065d0043c029c010f08570043c021c01ab04f7006ac0fbc01ab0415006ac148c01ab04cd006ac141401ab0123006ac02ac01ab0073006ac127c01ab05eb006ac02dc0f89008782778021e07c2008781e28021e0cba008782758021e07ae0087815f8021e02ba008783ea8021e10ce008780638021e0b7a008782788021e10160087826c8021e09ba008782da8021e11ee0087847f8021e010e00d580ad80356008a00d583f880356016200d5805b803560f8a06568053c094c014f02270053c13b4014f044b0053c13c4014f04eb0053c2494014f01a50053c07e4014f08510053c08bc014f08930053c23e4014f06c50053c19c4014f08dd0053c10ac0911) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2750007c03dc001f00390007c0a34001f03dd0007c0204001f000f0029c0d5400a7000b0029c011c00a700050029c17ac00a700150029c18ec00a705730029c051c00a703cb043b4001609da0005827580016000a0053833a8014e012a091a8022c13bc008b04eb0022c031c008b04ed0022c1a44008b048f0022c02b4008b07350022c011400a701370029c1fb400a700ff03a94011e004600478014817aa0017000b0023c0064008f07c50023c022c0e41004582be801160e6a004581ff80116026e049c8007c03dc001f03730007c13bc001f04eb0007c031c001f080b0007c1364001f04dd0007c164c001f02890007c0f5c001f00110007c01bc001f00370007400e601ee003981b9800e605ca) (ReplayFast.packedGroup 2 0x7c0dcc001f02e50007c0d0c001f04e70007c23bc001f060f0007c137c001f04db0007c14a4001f04d50007c1344001f05230007c1334001f05050007c0e14001f02250007c0e3c001f04f90007c13bc001f04eb0007c031c001f080b0007c1364001f04dd0007c164c001f))))
def a17 : List (Nat × Nat) := [(1,0x7101fc0fc07c83c81e20cd060028812407f03e80c0040011), (2,0x70237687101f20f2078833c19a0a9051024809c04901f00c005e02a010004401c007), (5,0x5002480f006002d0150080022005), (7,0x3880fc07c83c81e20e8066830015c0a204902000fe07c033018409c04902000c0040011), (27,0x155038812907e03e41e20e806803341800ae05401f00c204902000f80700300130080022008), (34,0xe046af0e205f815c08003f81e80c205e028012407803001780a804000e), (35,0x554017804401e004), (83,0x1c407c83c81e20e806783341920af051027c12404e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf81f08003e054a000f83ef8003e09b6000f81dd8003e0f36000f83fb8003e0a52000f81398003e034a000f80b48003e02e2000f826a8003e05ae000f83e78003e0ee2000f82688003e016e000f82918003e0bda000f826681a32000700010001c004c000702490001c0afc000704f10001c13b4000704eb0001c01c40007093b0001c000c001f03430007c139c001f038b0007c0b94001f03850007c23bc001f02250007c183c001f04df0007c136c001f05290007c1354001f04d10007c148c001f04cd0007c1414001f000f001bc00dc007308df001cc094c00730365001cc222c00730355001cc01d400730039002ac0df400ab00a7002ac015400bf010b0198400e609d60039807b800e600220039845c800e600f20086801bc13ac006f000f001bc0564006f02e5001bc0d0c006f04e7001bc23bc006f060f001bc137c006f04db001bc14a4006f04d5001bc1344006f0523001bc1334006f0505001bc0e14006f038b001bc13bc006f00c7001bc0924006f02bf001bc202c006f04d9001bc1374006f0593001bc09d4006f0373001bc01dc006f014d001bc00dc007303dd001cc020400730053001cc125c00730355001cc06140073009f001cc1cf4007307c5001cc017c00730047001cc0df400730005001cc03dc0073063b02f5400de09d6003781b9800de00ee00378172800de068600378273800de11de00378307800de09be0037826d800de0a520037826a800de09a200378291800de099a00378282800de070a00378112800de071600378276800de089600378278800de06ca00378434800de007200378480800de07ae003781be800de00220037801b822e2001f02e50007c0d0c001f04e70007c23bc001f060f0007c137c001f04db0007c14a4001f04d50007c1344001f05230007c1334001f05050007c0e14001f02250007c0e2c001f04ef0007c13ac001f00c70007c0924001f02bf0007c13c4001f04ed0007c003c017708df005dc094c01770365005dc222c017703dd005dc0d54017703c5005dc04040177037d005dc029c01770055005dc0cc40177010b005dc02ac01770073005dc02b40177010f005dc1a740177049f005dc1a64017700b7005dc02ec023b07c5008ec060c091d010f82778043e07ba010f82758043e018e010f82788043e011e010f80bf8043e0cba010f82478043e0bd6010f805c81f12021703c50085c13ac021703d70085c13bc021703dd0085c031c021704f10085c13b40217007f0085c0414021700210085c1a64021701230085c0604021700910085c1f14021700b70085c02e40217057b024f4041609d6010581eb8041609de010580638041609e201058276804160d3a0105839b80416015e0105805d8041600a2010582478041603020122803fc0f1400ff03dd003fc01fc020b008f0082c19740245010181e28040609d6010181eb8040609de010181ee8040605ca010181a18040609ce01018477804060c1e0101826f8040609b6010182948040609aa01018268804060a4601018266804060a0a010181c78040609f2010184058040609b20101826e804060b260101807b804060022010180438040600f201018045804061112010183e0804060cba010183088040600e60101804280406001605ea8043c0b94010f03430043c139c010f08ef0043c183c010f04df0043c136c010f05290043c1354010f04d10043c148c010f04cd0043c1414010f03850043c13c4010f04ed0043c09d4010f069f0043c1c84010f02730043c09c4010f00190043c006c010f06990043c0c6c010f03310043c113c010f01b90043c2244010f02390043c10dc0e21000f81728003e0686000f82738003e11de000f83078003e09be000f826d8003e0a52000f826a8003e09a2000f82918003e099a000f82828003e071e000f827c8003e073a000f81c28003e044a000f81c58003e09de000f82758003e018e000f81248003e057e000f82768003e1016000f826c8003e09ba000f82c98003e06e6000f80078021e06fa0087801c8021e07ba008780408021e00be008780298021e06aa0087845b8021e10ba008780d08021e0a220087823a8021e0a1a008781258021e0422008781e58021e010e0101806a80406050e010180568040601fe0101837780406057a010182478040602f2010180c1804d201ff0211007fc13b401ff044b007fc18e401ff04f1007fc13bc01ff01ed007fc076c01ff05a3007fc1f2401ff0443007fc10e401ff0883007fc122401ff0205007fc230c01ff0717007fc088401ff0265007fc1e6403d100d58275803560cea00d582788035609de00d58276803560cda00d5839a803560bb209128043c0e14010f02250043c22dc010f04ed0043c0684010f04750043c092c010f05690043c0844010f04ef0043c0f74010f06390043c13c4010f01370043c027c010f07470043c09c4010f001b0043c24c4010f06f70043c0c6c010f02a30043c08e4010f01fd0043c1d3c010f029f045a4014e09de005380408014e07ba005382758014e0512005381eb8014e078a005380378014e00a60087830e8021e0cda008780238021e02460087804881f1200bf02e5002fc0d0c00bf04e7002fc23bc00bf060f002fc137c00bf04db002fc14a400bf04d5002fc134400bf0523002fc133400bf0505002fc0e1400bf0225002fc0e2c00bf080b002fc136400bf04dd002fc0e6400bf0275002fc0a9400bf011d002fc044400bf0115002fc0cc400bf07eb002fc217c00bf0355002fc0f5c00bf006f002fc014c00bf061d002fc182c00bf0273002fc0ac4111d005381e28014e013a0053804f8014e12560122801cc0dcc007304e7001cc23bc0073060f001cc137c007304db001cc14a4007304d5001cc0e1400730225001cc13b40073044b001cc13c4007304eb001cc09d400730365001cc21a40073024f001cc2404007308ed001cc04fc0073056b001cc22cc007302a5001cc0984007308eb001cc21440073029f001cc08cc00730499001cc0c0c00730331001cc00ac0c3d) (ReplayFast.packedGroup 4 0x1782778005e09d60017849d8005e0006001782748005e11de001783078005e09be0017826d8005e0a52001784038005e0186001781748005e05d6001781a28005e09aa001782688005e0a46001782668005e0a0a001780008005e070e001781128005e07260017827c8005e00e2001781c68005e0026001781248005e09da001782258005e09e20017813a8005e06ce001784348005e049e001784808005e002e002b81bf800ae027e002b8476800ae054a002b82b5800ae1166002b8130800ae11d6002b8428800ae053e002b8119800ae0932002b8182800ae0666002b80158187a002f04e9000bc23bc002f060f000bc137c002f04db000bc14a4002f0807000bc13ac002f080b000bc1364002f04dd000bc164c002f00f7000bc0044002f0017001bc1cc4006f000f001bc01e41171001780088005e01ee001782758005e00de001781eb8005e09e2001782768005e04e6001780158005e008e001781998005e0ca2001780fb8005e00f60017803c8005e0e420017800b800de073e0037818e800de0bd2003780dc800de123203048007c13ac001f03d70007c13bc001f00c30007c1cc4001f00790007c0254001f08850007c1874001f008903084000e0002000380098000e057e000382788000e09de000382758000e00e20003849d8000e10160003826c8000e09ba000380638000e0006000f83428003e0d12000f81738003e05c2000f81668003e12a2000f816e8003e0d2e000f826f8003e0592))
def a18 : List (Nat × Nat) := [(1,0x1c407f03f01f20f207883341800a203f80c0040011), (7,0xe806ed2aa071015c06602800c005e029010004401c008), (11,0x3880fe07e03e41e40f1066830015c0a201800b0040011), (41,0x5540e202b807c03001780b4052011), (63,0xaa811f05400ec07003001680a404c011), (106,0xba05540e204b81f20f207703a01c80e0068033c19a0c906002b81520a2049013807c03001780a804c011), (127,0x1c408083e41dc0eb074034019e0cd06482ac1520a6051024809c028), (130,0x2aa071023c0a804f02000fe05e01800a404c024010007c02200e), (133,0xaa81c4054027810007f02f00c005a029013008003e011), (135,0x2aa071023e08003f81d80bc0300168090022006)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8129800361026000d8445800361022000d81eb80036078a000d800b8003606fe000d8053800360666000d800d8003600ea000d80068006604e600198010800660d32001980138006602460019800c800de00fa00378048800de0e8e00378145800de016e003782fe800de0f7e003780e7800de063a0037827e800de033200378109800de037606f08006c13bc001b02e90006c0bac001b03450006c13a4001b08ef0006c183c001b04df0006c136c001b05290006c1354001b04d10006c148c001b04cd0006c1414001b04f10006c13b4001b08df0006c204c001b03870006c0894001b02530006c222c001b08110006c13ac001b03d70006c01fc001b00a70006c0ccc001b00c50006c202c001b04d90006c1374001b000d001bc20f4006f007b001bc01e4006f0871001bc00e4006f0305001bc225c006f0875001bc08cc006f02a5001bc128c006f08f9001bc1a74006f0489001bc09e4006f01cf001bc064c0ee5001b82778006e09d6001b81758006e070e001b80538006e0666001b80628006e09d2001b84778006e0c1e001b826f8006e09b6001b82948006e09aa001b82788006e09da001b846f8006e1026001b81128006e04a6001b84458006e1022001b81e28006e05d2001b81a28006e09a2001b82918006e099a001b82828006e0726001b827c8006e1016001b826c8006e09ba001b82c98006e003600378143800de015600378039800de005600378046800de011e0037841a800de10e200378182800de10ea00378119800de09460037847c800de0912003780d4800de032607728015c0f84005706550015c1974005706110015c17ac005701430015c00640e81001b82748006e11de001b83078006e09be001b826d8006e0a52001b826a8006e1026001b84088006e078a001b82758006e07ae001b81748006e05d6001b81a28006e09a2001b82918006e099a001b82828006e09de001b81f08006e0726001b827c8006e1016001b826c8006e09ba001b82c98006e0036002b8010800ae0d32002b8091800ae0032002b8048800ae0e82002b832a800ae02860610800dc13bc003702e9000dc0bac00370345000dc13a4003708ef000dc183c003704df000dc136c00370529000dc1354003704d1000dc148c003704cd000dc141400370813000dc2044003704eb000dc0f5c0037007f000dc0314003703c5000dc0f8400370393000dc13e400370387000dc13c40037080b000dc1364003704dd000dc164c0037083d000dc00340037007b000dc01e400370091000dc21c400370039000dc195400370305000dc225c00370611000dc0a9400370677000dc02dc0e6d000d81748003605d6000d81a28003609d2000d8477800360c1e000d826f8003609b6000d82948003609aa000d8268800360a46000d8266800360a0a000d84088003600fe000d81e280036070e000d83a1800360246000d80068006e0cba001b80288006e060a001b80458006e0e6e001b801c8006e054a0896800bc13a4002f08ef000bc183c002f04df000bc136c002f0529000bc1354002f0813000bc0f14002f04eb000bc0f5c002f02e9000bc0bac002f0345000bc1344002f0523000bc1334002f0505000bc13bc002f03e1000bc0e4c002f04f9000bc13b4002f080b000bc1364002f04dd000bc164c002f00f7000bc006c002f00170015c00ac006f00a903e04006e0022001b81e28006e05d2001b81758006e068a001b82748006e11de001b83078006e09be001b826d8006e0a52001b826a8006e09a2001b82918006e099a001b82828006e070e001b82778006e09da001b82758006e04ea001b809c8006e1172001b803c8006e0122001b80718006e0e42001b834f8006e0cba001b800d800de003200378139800de0d320037818e800de0bd600378199800de01a600378448800de0ec2003783b1800de090e0037811c800de086e00378306800de053e07148015c0044005703c50015c13ac005703d70015c13bc005703e10015c164c005702750015c005c005707c10015c2224005700730015c21dc0057015f0015c0504005700850015c1954005705a90015c002c0057008b0015c17ac005703ad034f4005e09d6001781eb8005e09de001781f08005e09e2001780488005e02da001784338005e0c220017833b8005e017201028002c24ec000b00030002c0ba4000b02eb0002c0d14000b04e90002c23bc000b060f0002c137c000b04db0002c14a4000b04d50002c1344000b05230002c1334000b05050002c0004000b03870002c0894000b04ef0002c0e5c000b03e10002c01c4000b038d0002c0e4c000b00130002c0924000b02bf0002c13c4000b04ed0002c13ac000b080b0002c1364000b04dd0002c09d4000b08070002c030c000b00170002c0204000b00530002c0d5c000b00050015c0dfc005708b70015c2174005701a10015c11d4005702ad0015c092c0057002b001bc21dc006f0077001bc0354006f009b001bc0254006f009f001bc1f14006f0047001bc00dc008700390021c21ec008703330021c1a74008707370021c010c00ab005102f5400e61246003980fc800e6045e0039818e800e60d8a0039800d800e604de072e801bc0e1c006f0211001bc092c006f085d001bc0894006f04e9001bc23bc006f038d001bc0bac006f080b001bc1364006f04dd001bc0e64006f02a5001bc217c006f021f001bc088c006f08c3001bc0ccc006f0705001bc0804006f0113001bc045c006f01db001bc146c006f01b70285400ae09da002b80d0800ae08ea002b8108800ae09de002b8275800ae0186002b8029800ae0102002b8146800ae07c2002b815f800ae0cee002b804f800ae02de002b806a800ae0faa002b8143800ae057a002b807f81bba000b04ef0002c0204000b028d0002c13ac000b00c30002c0f84000b08ef0002c164c000b02750002c03dc000b000b0002c011c000b00050015c17ac005700150015c1ef4005705730015c022c005700950015c0594005703cb0015c219c0057066d0015c01dc10ed) (ReplayFast.packedGroup 4 0x6c0a94001b03810006c13ac001b04ef0006c031c001b038b0006c0574001b013b0006c01bc001b03d70006c0f84001b080b0006c1364001b04dd0006c164c001b05210006c0a0c001b04f10006c13b4001b07c10006c2224001b03d30006c16d4001b01470006c0224001b05b10006c1f8c001b027d0006c0174001b01850006c0304001b01710006c0cac001b08c10006c17cc001b01f70006c2124001b02a30006c16fc0629000581528001609e20005822680016049e000582778001609d6000580638001604920005815f8001609da000581588001604b6000582b580016054e0005824280016087e0005837c800160b6a00058356800160d52000582d88001604320005810b8001603e2000580f78001608020005836d8200a000700110001c13ac000703d70001c13bc0007015d0001c031c000704ed0001c202c000704d90001c1374000702b50001c22bc000700e50001c025c000701850001c02540007009d0001c12f4000700e70001c02bc000704b3017e4000600260001812480006057e000182788000609de000182768000609d600018038800061276000180008000e0006000581758001605d20005827480016072e000581a280016071a000581c38001611de000581f080016044a000583078001609be0005826d800160a520005826a8001609a20005829180016099a0005828280016000a000d846f8003603ea))
def a19 : List (Nat × Nat) := [(0,0xe203f81f80f907903c419a0c005100c0040011), (1,0x1c4078838019a0c004001fc0fa060027812408003001780a4042011), (2,0x7563819b6438810107c83c81e20ef070033c19a0ad05101fc0cc06002f80f006002f), (6,0xeac1c409403f81f80ee070034019a0c005e028812408003f81800be04e024810006002f014808402200e), (21,0x3a01bb4aa812c03e81980760300168090022006)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1780338005e00d6001780368005e09da0017817a8005e06e2001780d880ce2002304eb0008c004c002302bf0008c13bc002300c70008c24ec002304f10008c00040023006b0008c0a0c0023006d0008c019c002302690008c0b040023015d0008c04ec002303e10008c01c4002302990008c00ec002302890008c0344002300210008c0014002302250008c01bc002303d70008c0924002304ed0008c112c0023080b0008c1364002304dd0008c093c0023000d0008c15a4002300170008c09cc002300230008c00a4002300110013c053c004f00270018c0604006300bd0018c05b4006304bf0018c123c0063004d0018c024c006302b90018c137c006304b10018c136c0063027d0018c14a4006304d50018c1344006308570018c07dc006306370018c22fc1175002781448009e0f82002784448009e0ca2002781df8006a004300670010c01ac0043006d0010c13b40043044b0010c0bfc004303170010c0cb4004301b10010c069c0043033902b34006e09ee001b82af8006e0b6a08fe8008c09cc002304f10008c11340023024f0008c13ac002304ef0008c031c0023015d0008c04ec002303e10008c0894002302990008c01ac0023003b0008c0a24002300d10008c00440037006f000dc0f5c00370067000dc202c003704d9000dc1374003702a5000dc04ac00370111000dc04540037001b0010c06040043009d0010c038c0043016d0010c1fd40043065f0010c020c004307ed0010c13dc004305b50010c02240335001b80148006e0046001b80ae8006e07c2001b81448006e0f82001b83288006e050a001b81df8006e07a6001b83ad8006e031e001b80b98006e0032001b82588006e0516001b80448006e0126001b83558006e0b4a001b80cf8006e058e0580800cc0ecc0033054703cf4005e09e2001782268005e049e001782778005e02ba001781f08005e0532001780358005e0506001780368005e00ce001781348005e05820017801d8005e0512001780688005e000a001780088005e09d6001780638005e09da001782258005e10160017826c8005e09ba001781598005e04ea0017800b800660032001b80c08006e00f2001b804e8006e02da001b82478006e0e7e001b830e8006e0572001b81388006e0516001b83d28006e0d56001b84648006e08ea001b821e8006e117a001b845f8250a003304eb000cc01bc0033014f000cc13c40033044d000cc0f5c00330289000cc13bc003300c7000cc0a64003307c1000cc222400330651000cc0a14003303bf000cc00640037061d000dc19b40037028b000dc1aac0037019f000dc15bc00370317000dc0b1c0037026d02af4006609d60019803780066029e001982778006607c2001981eb80066018e001980c28006602e20019841482192002f04f1000bc1134002f04ef000bc0574002f03e1000bc0044002f04eb000bc01bc002f03d7000bc00ec002f00c7000bc04ac002f0111000bc0454002f0017000cc1f040033009d000cc05b40033061d000cc1fd40033065f000cc1d6c00330089000cc1fb4003304f7000cc10840b69001781428005e07a6001783ad8005e02ca001780b88005e0e7e0017830e8005e04e20017814581aaa001b04f10006c1134001b024f0006c13bc001b04ed0006c096c001b056b0006c10fc001b06ad0006c1aa4001b019f0006c15bc001b01ed0006c07bc001b03070006c06b4001b01a303594001600ce000580358001600da000582768001605f6000580d880016067201bc8001c13bc000704eb0001c031c000700010001c0a0c000700130001c0924000702bf0001c13b40007044b0001c13c4000700710001c24ec0007038b0001c0b7c0007033f0001c0db40007035f0001c0de40007015d0001c24040007034f0001c04ec000700030002c0e04000b00dd0002c0894000b02a50002c005c000b04df0002c136c000b05290002c1354000b04d10002c148c000b04cd0002c1414000b00050006c003400330273000cc00c400330023000cc00a40033021f000cc177c0033032b000cc084c003301f7000cc1ad40033042d027e400361276000d8038800360026000d81b68003609e2000d81248003609da000d8225800361202000d81a78003609d6000d815f8003609de000d8063800360716000d80ae8003606f2000d809d800360002000d8001800360702000d806e80036000a000d811280036089a000d8127800360712000d827b8003607c2000d84058003609b2000d826e800360b26000d82908003604ea000d800680066013a001980b6800660c3a00198145800660112001982da80066054e001984658006611920019823a8006604c20019845e80066117e0019845481142000b04f10002c1134000b024f0002c0e24000b04f70002c13bc000b038b0002c0574000b03e10002c202c000b04d90002c1374000b05930002c1484000b04eb0002c031c000b02490002c0afc000b02b10002c096c000b056b0002c0014003302a7000cc12140033043f000cc1be4003305b5000cc1ab4003301ff000cc02240033019f000cc141c0033060b000cc0c540033017103e94005e054a0017849d8005e00e2001780098005e057e001780008005e0716001782788005e0492001782768005e0896001784808005e069e001780018005e0702001781128005e09d6001782778005e018e001780ae8005e0276001782268005e07120017827b8005e07c2001784058005e09b20017826e8005e0b26001782908005e0506001782708005e000a0017800b8006604e60019801880066043e0019819580066041e001980fb800660d6a001980d782072002f04eb000bc13bc002f00c7000bc0e2c002f015d000bc04ec002f006f000bc0f5c002f03e1000bc202c002f04d9000bc1374002f0593000bc1484002f080f000bc16f4002f000d000bc0274002f00b3000bc05b4002f061d000bc1d5c002f0089000bc05dc002f05b5000bc02c4002f0421000bc0f1c002f03fb000bc14f4002f075b000bc1474002f03fd000bc0fcc1035) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2750008c0044006303810018c04fc006308b30018c12640063026104284004609e2001182268004609de001181c58004602ba001181f08004609d6001180638004610160011826c8004609ba0011815a80046115e001180728004602e200118211800460fa6001183ad80046062a0011815180046033e001180dc81782000700010001c0a0c000700130001c0924000704ed0001c112c000704f10001c24ec000700030008c01b40023006b0008c019c002300110018c0b0c006309010018c0bd40063030d0018c0dc400630363019c4004612760011827880046000200118141800460006001180368004600d60011803380046004e001181608004600e20011818080046002200168013c0e440605) (ReplayFast.packedGroup 2 0x11811380046050600118276800460896001182788004606be00118008800c6065600318032800c600c60031817e800c6091a0031818a800c610ea003180cf800c6085e0031849b800c60912003180c981ae2002304f10008c13b40023044b0008c24040023034f0008c093c002308ed0008c0db40023))))
def a20 : List (Nat × Nat) := [(1,0xe203f81f80f907903c419a0c806002b814409203f80c0058011), (2,0x1c407c83c81c00ce06683001240610270100042011), (6,0x7102020f207883bc19e0cd06002b41440a0049010003c01c), (8,0x1c407e03e41e40f1074038019a0c906002b814409204001fc0c004001800b0042011), (11,0x3880f9079038019a0c005602480c204e02000b0042011), (12,0x2d008803c01c00d802800c004), (13,0xd5e0f203901a80cc064011002800c004), (16,0x1c407c83c81c00cd06002480e60610270100042011), (19,0x1f80cd06002ec14007c0200078038018)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29843a800a60c8a0029844d800a6088e00298219800a60fb606e08011c13b40047044b0011c13c4004704eb0011c10bc004703630011c0ce4004706450011c079c004701ab0011c1b8400470487022d4008609e20021827680086126a0021821b824ca003b04f1000ec0d4c003b030d000ec00bc0645001180008004605060011800980046049200118276800460896001182788004609d60011803880046127600118008800760656001d80328007600c6001d817e80076062a001d82178007606c6001d819c800760c8a001d80f3800760356001d837080076090e045a8008c000c002300010008c0a0c002304f10008c13b4002300710008c24ec00230011000ec0c54003b0935000ec10dc12650011800180046000200118141800460026001181248004609da001182258004600e20011849d8004600d20011817e80046034e00118008800760702001d80d880076044a001d812980076034a001d819c800761122001d821981912002300010008c0074002300690008c24ec002308190008c135c002304d30008c01c40023033f0008c1494002303890008c13dc002304ef0008c0e2c0023015d0008c0f84002304f10008c13b4002300030008c237c0023035f0008c202c002304d90008c1374002305930008c1484002302df0008c13ac002300c70008c004c002302490008c0afc0023044b0008c09d4002307970008c00d40023034f0008c0f14002300110010c0214004300150010c05640043014b0010c12f4004301810010c063c004308b90010c1f4c004303790010c039402350015833f800560b6a001583a08005602de07d48008c0f14002304ef0008c0574002303e10008c13ac002300c70008c1a04002307470008c19fc0023016f0008c16a400230057036e4000e09de000382758000e018e000380008000e0506000380098000e04920003815f8000e09da000382258000e09e2000380388000e12760003814c8000e04ea0003800180046001a001180368004600d60011803380046058200118013800460102001180ae800460d06001180088005605860015800b80056000a0015811280056002a00218139800860046002180148008600420037801d800de006200378158800de006e004380c2812fa00770283001dc13c4007704ed001dc2064007704d7001dc134c00770627001dc0c7c00770307001dc149c007702cb001dc10bc007707c3001dc133400770505001dc13f400770199049b400c6050600318276800c6089600318278800c60062003b8448800ee047a003b8017800ee05da003b80d3800ee0672003b821981912005f0437049a40086057e002181248008609e2002181418008600da002180358008600ce002180138008609de0021804080086002e0021800280086044a0021800a800860052002180118008604e600218010800be09ee002f8275800be018e002f8276800be0896002f840c800be09ae002f8269800be1016002f826c800be09ba002f813a800be054a002f8017800ee006e003b8018800ee043e003b8313800ee063e003b8183800ee0a4e003b8165800ee0426003b83e1800ee099a003b8282813f2006f02b1001bc096c006f056b001bc125c006f043b001bc0a1c0d5d00158278800560506001580368005600d60015803380056004e001582778005601020015800b8005600420015827b8005602ba0015801d8005607ba0015827580056018e00158276800560896001584058005609b20015826e80056006e0015801c80056028e0015800a8010e030a0043809b8010e02e2004383c38010e0d22004382478010e0cfe004384168010e05720043815b8010e02c6004383708010e053e0750800ac0a34002b0735000ac17b4002b0287000ac0f04002b00ad000ac123c002b0179000ac060c002b0677000ac1f14002b001b000ac00540087092b0021c1cfc008702850021c09bc0e0100398277800e609d600398063800e60e66003980c2812fa006f04f1001bc0a0c006f006d001bc01ac006f0067001bc009c006f04ef001bc0204006f0017001bc0084006f04f7001bc0014006f04eb001bc031c006f04ed001bc112c006f080b001bc1364006f04dd001bc09d4006f02a5001bc0444006f0115001bc00bc006f0733001bc0ac4006f0031001bc189c006f0857001bc0c1c006f01b1001bc1344006f042f001bc2034006f0339001bc1354006f0645001bc14a4006f01ab001bc136c006f051d026f400c6050600318276800c6089600318278800c603ee00318018800de05da003780d8800de034e0037819c800de0d6a00378322800de086206308018c24d4006301b90018c10d41091002f808a800be0222002f80ae800be07ba002f80b8800be0f0e002f83fa800be0cfe07ec800bc13bc002f04eb000bc031c002f002f000bc0544002f0119000bc1ccc002f0185025f4004609e200118035800460506001180368004600ce001181608004609de0011827580046018e00118276800460896001184058004609b20011826e8004600a6001181808004600420011827b80046028a001183078004611fe0011826f800460a0a0011826d800460a520011826a8004609a2001182678004610ae0011828a800460a2e001180d38004606c60011819c8159a001b028d0006c202c001b04d90006c1374001b05930006c0e2c001b02df0006c0e24001b033f0006c1484001b036d0006c13dc001b003d0006c00bc001b015100644000e0002000381418000e0026000381248000e057e000382768000e0896000382788000e00e20003849d8000e0006000d80088003600da000d80358003600ce000d80068005e0586001784808005e05ea0017848f80c32001b04f10006c0a0c001b02bf0006c0924001b00110006c01b4001b006b0006c019c001b00270006c0b04001b02270006c13b4001b044b0006c09d4001b02890006c0c04001b00050006c005c001b013f0006c00340063024f0018c23b4006308b30018c0984006308eb0018c2144006302330018c12640c4d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1180358004600ce02e28002c1a24000b02e10002c01ac0591000380008000e0506000380098000e04920003815f8000e09da000382258000e09e2000380388000e1276000380018001603ea000580088001600da000580358001600ce000581a080016004e0005801180016062e00058304800160612000581838001609ee0005829180016034e000582688001609aa000582948001609b60005826f800160c1e0005801480016006e00058002800c6044a00318129800c6034a0030801bc13c4006f04ed001bc237c006f001d001bc09d4006f0797001bc0464006f0035001bc04a4058500298184800a60c1200298291800a609a20029826a800a60a520029815d800a6102e0029824d800a6044e) (ReplayFast.packedGroup 2 0x381488000e08960003813a8000e05c2000380018004606da0011846f8004606be0011805280046069e0011812380046006a0011830080046044a00118129815a2000702e10001c112c000700a30001c02840007034f0001c0d7c0007024704804000609e200018038800061276000180008000e0506000380028000e0006001181c68004600da))))
def a21 : List (Nat × Nat) := [(0,0x7101fc0fc07c83c81e20cd0600288060011), (1,0xf907903c41c00cd06002ec16e0a20300100062011), (2,0x7101c00c00498100042011), (6,0x7101fc0fc07903801800ae04001fc0c004c02000c005a011), (10,0x3ab1c0c10007d03d01a80cc03c01800b404800c), (11,0x38808003f81f40c204f01800bc054011), (14,0x1c407903341800af056028814009202000b003c01c), (16,0x1c4079033415e0a2050027c13a092), (17,0x1c407c83c81d00cd0500274132092), (23,0x1aa0cd05d828013e09d), (28,0x38808003f81f40dc05e01800bc05400e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := ReplayFast.packedGroup 6 0x7e09d6001f80638007e1276001f80388007e09da001f82788007e0002001f80018007e0522001f82258007e0c72001f813a8007e0322001f800f800a6048e00298014800c6014200318403800c606de00318187800c60a520031827b800c6089e0031826d800c609be00318018800ce102a00338112800ce0066003782b5800de0d9600378125800de08ea003782dc800de04c2003780d0800de0dfe00378357800de094e00378301800de0df600378370800de01da003781b4800de087200378103800de02b60037807b800de024a0037835d800de046208048019c091c006704850019c10ec006708b70019c2374006706fd0019c1e9c006704490019c10bc0d7500318403800c60a520031826d800c609be00318307800c6032200318277800c602ba00318275800c6018e0031807a800c602320031808f800c603be00318436800c602b6003183fd800c601da003183d080bda005304f10014c007c005304ed0014c112c005302470014c2404005302890014c24ec005300710014c0004005300030014c0a44005303590014c204c005303610014c00cc005304d50014c13dc005305290014c136c005304df0014c00a40063035d0018c00c4006f0225001bc0bd4006f020d001bc0364006f0817001bc22dc006f085d001bc0684006f06cb001bc092c08e900298409800a609aa00298294800a609b60029826f800a60c1e002981ac800a6032200298277800a609d600298063800a60f2e0029807a800a602320029812b800a602a20029808f800a603be0029825f800a610da002980c5800a607ea00e8800fc004c003f093b000fc01c4003f04ed000fc13c4003f0001000fc000c003f0291000fc09d4003f0949000fc0a34003f024f000fc007c005300430014c028c005308070014c0dac005305290014c00dc0051001f84a48007e051a001f81488007e09e2001f82778007e09d6001f807a8007e0232001f800f801460146005180a8801460616005183c980146033e0051815181e22003f04ef000fc0644003f0119000fc077c003f028d000fc13c4003f0807000fc0dbc003f030f000fc14a4003f04f7000fc067c003f04db000fc1e24003f04df000fc08e4003f0235000fc183c003f0509000fc047c1019001380008004e0522001382788004e09da0013849d8004e04ea001380098007e11be001f801d8007e003e005181b280146014a0354801dc112c00770247001dc00d400770601001dc08940077025302b44007e1276001f80388007e09da001f82788007e0002001f80018007e0322001f813f8007e0522001f82778007e0076001f81248007e0486001f831e8007e0c86001f81128007e009e001f80528007e003e005181a6801460d2a07b08027c204c009f03610027c0d74009f04d50027c13dc009f00110027c14a4009f04df026d400ee021a003b80c8800ee09de003b80ae800ee07be003b813f800ee09d6003b8063800ee0522003b8278800ee0076004f80528013e003e004f84088013e0d2a004f826a8013e0f62004f82948013e069a004f826d8013e044a004f81298013e09be004f83658013e055e004f84158013e02d2004f80c78013e0e46004f83968013e0d22004f81dd8013e009e086c801dc13b4007704f1001dc07d40077027f001dc204c00770361001dc0754007704d5001dc13dc00770529001dc136c007704df001dc00440077035d001dc089400770253001dc0694007706cb001dc12bc0077024d001dc092c007701d1023a4004e0002001382768004e0896001382788004e127600138009800ee06e6003b8051800ee0142003b81aa800ee06ca003b8123824020027027f0009c24ec002700710009c13b4002704f10009c0004002700030009c0a44002704ef0009c2064002701910009c004c0077028d001dc02840077001f001dc252400770807001dc14bc00770695001dc091c00770529001dc1344007707b1001dc0dac0077003b0028c0bdc00a307a10028c0da400a301c10028c03dc0249003b826d800ee09be003b80c8800ee09de003b81ef800ee09d6003b81da800ee01b2003b83b8800ee102e003b802d800ee00c2003b80b4800ee02fa003b83bb800ee0fea003b80bd821b20027003b0009c24ec002700710009c13b4002704f10009c0004002700030009c0a440027044b0009c13bc002704eb0009c0acc002700130028c010c00a302470028c21a400a300310028c240400a304d50028c0bd400a3035d0028c14a400a302250028c083400a304db0028c137c00a300d90028c205c00a308b70028c217400a306cb0028c068400a3024b023a4010e1276004380388010e09da004382788010e0002004380018010e05220043813a8010e068e004384088010e069a0043826a8010e006e00438014814a20077093b001dc01c4007704ed001dc13c400770001001dc000c00770291001dc09d400770289001dc028c00770949001dc201c0077036f001dc14a4007704f7001dc136c007704df001dc00440077036b001dc00a4006f0245048b400c6127600318038800c609da00318278800c6000200318001800c6032200318277800c609d600318063800c6052200318225800c6103200318434800c609aa00318297800c60a520031826d800c609be0031840a800c60052003184a4800c60f42003181ad800c601ee00318092800c6007e00318077800c6031a06648014c0894005304db0014c137c005301910014c13bc0053024f0014c15a4005302b10014c15ac005308ed0014c205c005300f70014c03340053012504304004e021a001380c88004e02ba001381ef8004e04fe001380638004e01ea0013808c8004e0f62001380ef8004e0f26001380988004e031a001380ba8004e0f16001380a88004e119a001383488004e0bde001381d98004e0ab2071e8008c183c002301910008c13bc0023015d0008c13ac002300c70008c03d4002301190008c047c002307b10008c077c0023018d0008c1a4410d9
def a22 : List (Nat × Nat) := [(8,0x75635887101fc0fc07001fc0fa061027808003a011), (9,0x3880fe07e03e41e40f1066830014409203f808003a011), (15,0x1c407f03f01f20f207883341800ae05102480fe07d01d8080038011), (29,0x7c83c81e20cd05d82dc1600af0548288124090), (39,0xe203f81f80f207003381800ac03f81f40c2040016008003a011)]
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
theorem routePg1 : ∀ i : Fin 50, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1196 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<114) : outRef i%2≠0 → outRef i/2<1196 ∧ newAt (outRef i/2)=i := by
  by_cases he0_1 : i<64
  · have h := routePg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := routePg1 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<114 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<114 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<114 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<114 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<114 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<114 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<114 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<114 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<114 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<114 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<114 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<114 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<114 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<114 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<114 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<114 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<114 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<114 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 44, newAt (1152+i.val)<114 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1196) : newAt i<114 → wantedMask (newAt i)=get4 s23 i := by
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
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<7840 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 50, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<7840 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<114) : outRef i%2=0 → outRef i/2<7840 ∧ wantedMask i=rootMask (outRef i/2) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R2_H1_R2_H1_R2_H1_R2.H1 := by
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
