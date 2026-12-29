import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2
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


namespace C6NextFresh
open Replay ReplayFast
def refAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x4d1416b0f5417205b811d0edc12804941050410537040853514d01014d0c0940ed009702583f301f03f101e43ea01dc3e70f98076023c0900464093024814506b41900678191063018b03d8157055802d00b014d052414800a402803c40f003b80ec031c0bc00140ba02d401e018005e else (if page < 2 then 0x4d312e91c84a181c9c7251c90b7b1c28a0c1c14a082d047082828ab2149452a23bc5400f603dd0ff88120fdca340bb82e90b908c228142eb25d81781fd817c05ec17a069934704ac13104b812f056010e238534602707de20300821d482df14402d50b5061e0b605091bec2da18682d7 else 0x26088d0328146250694084ed8d521cd073c1ce87381cd8d5f356cd5e37047101c547161c3cd381c5062718a462b18b4cf9148051a326851c1478d7d32614600f792cb0be82f30bdc2f633d42f132342f90be02f232402f533c4d3a34cc0d14bec088513143f50cd413500d3b04e7937d)) else (if page < 5 then (if page < 4 then 0x614fcb3ef8fba3ee4f8a04f013e3e6cf903e30f8b3cc00a83cc8be32f90be72f94beb2f98be92fb0df72fb4df83a6951053ad46950853592dccb6f2db4b6c2da8dc33710dc639154ba3668b48519cad63a08abf2af8ac20004e125199356288cd652844a133500a102858d4153b4cd1 else 0x289cffa3ff51403fe115427d89ff27e0fd13f511043f38fcf450c97325c496e25bcfa344cc8db44d112f44ad10744207e21d0073f3fa4fec4188fe63fb90643f9d0913fa906042d50a91bb06ed1bbcfc9426c60f1858611419c4f813e450513e82c60b242c73cccfbc3cb8f283f34184) else (if page < 6 then 0x42e523236a10a042952223630d87362107141d9070480500a401100347ed00748711f5402522c47e11f74860d503510cee3ea91fc3d48f5030b4c2b2f7cb792ddcb7642b90b1455d0ab42cd15942b118242bd15541dcb362cccb532d5918440fcaa32a9caa42a94ac92b30ac72894a28 else 0x6f816a036927f4a052ad4a0d2af4ae0ec43b08ec13b00ebc3ae8eb93ae0eb63add2b946851a34a8ce973a511914985189462118a4a54e623980e5c397ce5e3974e3e458115f45952384a492a5452d15048a12894a792074a192054a3cdf137b8ded43310cd48e523a36fcdba42e90bf))) else (if page < 10 then (if page < 8 then 0x209876f1b886a3196060c18145f4172858113cc4f013b04db12b04630b042be0ae82a909f4236545122934b51c7301d1ba2f851982ce917d2ab4ecf3b1cebe3a90e9b3a10e7b399ce4838f0df93724db73664d683408c4c2e1cb682b90a40285c98823d08171fd075d1c6463014842fb else (if page < 9 then 0x5569559230154a552476054fd6965a546f85a4569054d168c5a2c5065a2168754956855a102ce54740e8546405a54600153a94e8a3a1cde03774dd93470ce73390cce3200c7d319cbcd2f28bc62ec8ba42e6c969259894f24988b222b88aa229489f225888621f487221808542110836 else 0x1fb8ada290c7f51fb00380f240330f100320f080fb03e00eb01c406d018c05f00b83b339a16f7577ce265758e095ba56e65b955c25b84d9c56e4d7b56ccd6b5b4d6d256956ce5b34cf056756c95b20c8b5af96bd56016b95ae0b395ad16b35abd6ae559d6aa5aa4a00558d6a55a90974)) else (if page < 12 then (if page < 11 then 0x485d13d4a8513c444128e43d90f843dd1dc43612914a1102740990254090ed44271146466d06d460106a40a90f943d519643d118d43c9021404900e40350163db0f0f3ba8d7538a4e271d7cda11520d9f35f8d7235b42ff015862525f4b3c2b745152328aaf39f0ae50ef03d11fcc3ca else 0x143cfb01185010102ce612d5cacf35451f63c990d708b0e92047073b0068eab13ec01b13f44f74248eb213f84ff04b06f23ab46f12b406ee2b546f03ab8eac2daceb33ac0b702b50bc51c8915c28641292ff42cb40f8e5b04c95ef00195132da4b67323d51249456c45b0928d4ad113e) else (if page < 13 then 0x5c0fe334f03b903fc711067cfb206b818d407d01700eceaa3aa07173cbc45c36488630b8c5121190dc2143050b2a8865519582cf214c718222c89e40a088d2e188a722f4f3922300c440748640f5d6eb3a4416f3ed90184064c89152c6201188ae3051cea93ec456021d501e1ca46f9 else 0x5bf417605cc8b522c518c06886fd1cc471e212071a195c2dc3f902e12224561222807440a450805dc7440f510b6192061d408cfe20b886ff1bf88be34e4171))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := 0x29401b001403d02ec013000c00f007c015005c0d7012c00b00640b3003401d1b0c0b70024001001c011019c031029c02b014c055013c073012403500cc021
  (v >>> (14*(i%64))) &&& 16383
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x9002400900240090024001002400900240090024002c0240090024009002400900240090006001c0240014024005c00300900240090024009002000900240090002000400a0090024002002400900240090000006c0120088015006401a007800c0070013005800f0034021007400e else (if page < 2 then 0x900240090024009002400900240090024009002400900240090024009002400900240060024009002400900240090024009002400900240090024007c02400400240050024009002400900240024023009002400900240090024009002400900240090024009002400900240090024 else 0x900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024)) else (if page < 5 then (if page < 4 then 0x900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024 else 0x900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024) else (if page < 6 then 0x900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024 else 0x900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024))) else (if page < 10 then (if page < 8 then 0x900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024 else (if page < 9 then 0x900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024 else 0x900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024)) else (if page < 12 then (if page < 11 then 0x900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024 else 0x900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024) else (if page < 13 then 0x900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024 else 0x24009002400440240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024009002400900240090024))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 7 then (if page < 3 then (if page < 1 then (0x8f84463c09e01f008003e01a00b003a3c09e02f00f804001f00d005a3c09e02f00f804001f00d003a3c09e02f00f804001f00b003a3809c01e008003a01a00a00323809c02e00f004001d00d00523809c02e00f004001d00d00323809c02e00f004001d00a0032d807c03600bec03e01b005db01d8074037d807403600bb601f00e806fb00f8074037f00e806c01719088c60130038010006402c01400446013005801c008003201600a46013005801c008003201600446013005801c00800320140045f02b807c02f5c06e017003d701b807c02fb807c02e007ae03700c805f700c805c00f5c03e01900bee01f00c805fe01900b801e20090018008002200e006002220090028008002200e00600222009002800c004001100700322009002800c004001100700222009002800c004001100600228804401e00dde04f017803f1017804401f3c05e01f007cf017804401f3c03e011007de01f008803ef008803c0177409a01d006cd016807401b3403a00d002da01d0068016680b402200d9a01d0088036d00e804401b6804401a005e804401a0059a01d006802ed00e80340173402200d005f402200d005d9024806401344092011004c20110048014006001200600249014804401348064022009c8044012005c804401200783021808c02600b0038010007,0xf380f220ebe0e5a0df60d920d2e0cca0c660c020bd40ba70b790b4c0b1e0af10ac50aaf0a4b09e70983091f08f108c308950868083a080d07df07b20786072206be065a05f6059205640536050904db04ad047f0452042503f703c9039b036e0340031202e502b8028c025e0231020301d701a9017b011700e900bc009000640000) else (if page < 2 then (0x282111a0841e800c002080f80780380180082800c0040010407c03c01c00c2800c0040010407c03c01c0082800c0040010407c03c0180082800c0040010407c0380180082040fe04101fff02080fc03ffc08203f017c101f80dc03f0407e037017ff02080fc0770407e03b00fc101f80ec05f0407e03b01bce80f403e01e00ec06402a00d4e817407a01f00f007603200d5d81ec07602bbb01d80ac0373603b00f8070037019009802d3605b01d807c03801b80c802d6e07701b805edc0ee037013db80dc04e017810388104063c4082031008c101880b4023880b40520118203101680a78810406202f820310178046080c405e02d9702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03e01800bc05400e9702b80dc03e01800bc04c00e9702b80dc03e01780a804c00ede02f013803e5a1119602b007803001680a804800c9602b00d803c01800b405400c9602b00d803c01680a804800c9602b00d803c01800b404800cb4056025006f602f015802fb01780b405729088ca015003801800a404c0240044a015006801c00c00520260126701b80bc04fb80bc04e00781030810404384082021008e1020808403384042019008c101080640238408202100ec101080740230404201d00ce1020808403f0404201f008c1010807c03b0807c03a011,0xf5a0f440f2e0eca0e660e020d9e0d3a0d0b0cdd0caf0c810c530c250bf70bc90b9b0b370ad30aa40a750a1109ad097e094f092008f108c308950868083a080c07de07b0074c06e80684062005bc058e0578051404b0044c03e803bb038e0361034b02e702830255022801f901cb019d016f0141011300e500b70089005b002d0000) else (0x1f40da04d016f90348124053e40e2069024d8428361097d8425b6108fd801c008003081780b80580285801c006102f01700b00500105801c008003081780b80580105801c008003081780b80500105801c008003081780b00500105801c008003081700b00500104081840ba051c205d02c81470817c0ba0518103f81840bffc0be04f00fff02f816c03ffc0c205f00fe102f813c03ffc0c205f027e102f816c03f740aa04d00ee102e813403b840ba05500ee102e816c03b840ba05b026f90308164033840b204900cf90308164093840b205500ce102c815c033e40c205902be102c815c093570a0d581ac07602f01600ae04600b54c207c40c2051008e10288124023c40a204d008e10288134023c40c2051026d10268124023840a204d024f1028813c023840a204f008d10278124023840a204f024d10278134023840a204f026ff037817c09f9e06f028813e8812408a009a384267812408e007a084ee82137a084d68212fa084b68211fa0847682119,0xb950b670b390b0b0af50adf0ac90ab30a4f09eb0987092308bf085b082c07fe07d007a107730745071706e906bb068d065f0631060305d505a70579054b051d04ef04c104930465044f03eb03d503a70379034b031d02ef02c1029302650237020901db01ad017f0151012200f400de00b0009a0084006e00580042002c00160000))) else (if page < 5 then (if page < 4 then (0x33815c090047822810c00ecf057827c11f9e0af048823f3c13e091047d7827c12208fa104e824411b5809c04802341140840066602b012008d04502100199a0ad04e82373415a091046e6827412208dad04e824411b420990488227201500900448218108008c904c8244113020710308106040f2061020c081e40e20418103e81840830207d03c8106040fe061020c081fc0e20418103f81e40830207f03c8186040fe07d020c081fc0fa0618103f81f40f37f0bcdfc2c37f0a0dfc25f7f088df81fc08003f81e80ec06e01f5f81fc08003f81e80ec05e01f5f81fc08003f81e80dc05e01f5f81fc08003f81d80dc05e01f5f81fc07f03d01d80dc05e01f7f03b81bc0bffc0f606f02fff03d81dc0bffc0f6077037dec2a77a07d01f80f807b03901a80b5fc0f605b01dde42837807c02000f207603a01600710207f03c81dff81dc0ae037f207702b80dff81e40ee037fe07903b815ff81e40ee067b88506e2111b803c010007103701b00a0030e206f0368147f81bc09e02ffe06f03380bff81bc0d604fe206f02780bff81c40de02ffe071037813eda163b603b00f807003681a80c804c,0xd2e0cd80ca90c7a0c4b0c1c0bed0b970b410b120ae30ab40a850a560a0009d109a209730944091508e608b708880859082a07fb07cc079d07870771075b0745072f06cb06670603059f053b050d04df04b10483046d040903db03c503610332030402d602a8027a024c0236022001bc018e01600132010400d600a8007a00640000) else (0x3c01800b105602a0120030f105882b4123e20b10578247c41620af056d882bc15a091f107782c415f7c0b005782a814c08e0177702f81600af055029805ddc0be05782a814c08e0177782bc14e08fef05782ac11fde0af055829ebc1560a7047d882bc14e08ff107682c415bd80bc05802b41540a40167602f01600ad0550230059d80bc05682a814808c0167602f01600ad0520230059da0ad0558236fc1760af055f502b81580ab0510228055d60bb05782afac1760ad055dd82bc15a0abbf05b82bc14fce0b7057829f901580a80528288108024e0060028413c0980480083801800a104e0260120020e10508264123c20a104e82478414209d04cd08274132091e1050827c123c20a104f82668413e099048f0828413e09da104f82741234209f04e8267fc1be0bf04ff0837c14209fbe050027c134096047007b7814009f04d025811c01ede05f027c134096047007b7c14209f047fe837417a09dbc05002741340940460073701780a004e826812801cdc05e02741340940460073841b20a104cdc028013209604a0220031b00a004c825812808800c6c02e014009904b0250031b00b804c825812808800c6802c012208e0460220021a00b0050024411c08c0086802c01400910460220021620a1048822744142091047e8824411e089910478234113be0cf04f823f3813c090047822810c00e,0xfb60f600f310f020ed30ea40e750e1f0dc90d730d440d150ce60cb70c880c590c030bad0b570b010ad20aa30a4d0a1e09ef09c009910962090c08b608600831080207d307a407750746071706e806b9068a065b062c05d60580052a04fb04cc0476042003ca039b034502ef0299024301ed01970141011200e300b4008500560000)) else (if page < 6 then (0x3841be0cf04fff83841be0cfe006e83681a80cc04e0173f41ba0cd04efe83841ba09dfd070837419bf00e006c83581a80c802c7003641ac0d406402600b1f00d906b035019009802c7c8364192099f90708364133c20d90648267e41c20d9064f883841a2091f10688324123c20d10648247c41c20d1064f8834419a091f1070834419be20d10668327c41a20cf048f883841a20cff1068833c193c20d10678327841a20cf066f7837c19e04fd1067823c09fd80dc068033419408c02676833418a08df10748344193d20c90628227441920c5044f2833418a045e5064831408b0006082f81780b80580103f81800bf05d02d815c03efe06002fc1740ae04f00fbf81800bf05b02b813c03eff05f82bc13ffe0bf05b827ffc17e0b7057df82dc15e09fff05f82ec13ffe0bf05d82befc1760af04fff82fc1760b7bf05d82dc13f7e0bb05b82bfe817c0bc05d82c815409afa05f02f01760b204d00ebe81780bb05902a813403afb05d82ac077f60bf05d80effc1ee0bf05bfb02f81700b7059029812d7c0b805b82c814c09601b7b02f81700b7059025806dec0b805b82c814c09601b7b02f816e0b2053025806dee0b705380dfdc1720b701bdc82dc14e037c005882b81580a804800c3c01800b105702a0120030,0xea60e770e480df20dc30d940d650d0f0cb90c630c340c050bd60ba70b780b490b1a0aeb0abc0a8d0a5e0a2f0a0009d109a209730944091508bf089008610832080307d407a5074e06f806a2064c061d05ee05bf059005610532050304d404a50476042003ca03740345031602e70291023b01e5018f0139010a00db00ac00560000) else (0x8f007c68036240130107e83c41c30107e83e41c30107e83e41e30107f83f41c30107f83f41e30107f83f41f30007f83e81ec0ee05f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07eff07d03d81dc0de05f01fa000fd07d03d01d80dc03e4001fa0fa07a03b017807c8003f41f40f406e02f00f90007e83e81d80dc05e01f3f41f40f4076037017807c8003f41e80ec06e02f00f90107f83f41f7fa0fb07582effc1fa0fb05dff83f41f60eb8003e41ec0f407402e00f10007c83d01d00d805c01e3e41d20d905cfc83dc1d20d9ff07b839c16ff20f707382dffc1f20f705bff83e41ee0e78003c41dc0ec07403400e10007883b81d80e805801c3c41dc0ec07403401600708003c41dc0ec06802c00e10007883b81d00d005801c2000f107603a01a00b00387f03bc1d40e606702b80ddfe0ef06782bfc41de0cf057ff83c41de0afff07883bc19ffe0f1077839e020fd07883b7f41da0cd056fe83c41da0adfd07883b419bfa0f10768397f41e20ed075fc83c41d20c9f907883a41cbe20e90738327e41e20e9073c001c20de06e03601a00608003841bc0dc06802800c10007083781b00d00500183841b20d1050f083741a20a1e106e83641a3c20df06c8347f81c00df06d035819c05ee006f83681ac0ce04f017bfc1be0cf04fff83841be09f,0xf340f1f0f0a0ef50ec50e950e650e350e050dd50d7e0d270cd00c7a0c230bcc0b750b1e0ac80a710a410a1209e309b4095d090608d708a80879084a081b07ec0795073e06e80691063a05e3058d055e052f050004d104a204720443041403e503b603870358032902fa02cb0274021d01c6019701680139010a00b4005e002f0000)))) else (if page < 10 then (if page < 8 then (0x1580a804980b005150093014008fe013c09303c007b0013c093020007aa013c093014007bf813809303f0073e013809303c0073801380930300073001380930200072a01380930140073f813009303f0063f013009303e0063e013009303c0063801300930300063001300930200062a01300930140063f812609003f0043f012609003e0043e012609003c0043801260900300043001260900200042a01260900140043741b7e7833b9e04ee283138a044e0830382040dd82eb7603adb82db6e036808207fc0fffa07dfb03dfc81e7dc0efea075f1038f781bfb40dbc2061df02fee8177640b3a2051cd026e3811efc07f7a03db901cd880c6bc05f5a02dab015d3809e9404b420219f00fce80766403322011,0x899085d082e07f207b6077a073e070206c6068a064e061205d6059a055e052204e604aa046e043203f603ba037e03680352033c0326031002fa02e402ce02b802a2028c02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 9 then (0xbcc5d1114de42e788a62805400a2e816ec447738b72223888144022b745a510fdba2d3db82d2c3c09e00f5a62c9da42c8d922be8866c915fec815f61804c0062bf15aebe15a6b515544235a8aaf5a0aab080240021558a8220b82811400aa8052b103c0c08600352a102c080840027f03f012607e03e7f03e012607e03c7e03e012607c03c7f038012607e0307e038012607c0307c03801260780307c03381260780277f033012607e0267e033012607c0267003301260600267f032012607e0247e032012607c0247003201260600247f030012607e0207e030012607c0207c030012607802070030012606002067030012604e02066030012604c0207f02b012607e0167e02b012607c0167002b01260600166002b01260400167f02a012607e0147e02a012607c0147c02a012607801454024c0e6028f0054024c0e0028e0054024c0c0028ce054024c09c028cc054024c098028c8054024c090028c0054024c080028ba054024c074028b6054024c06c028ae054024c05c028,0xbd80bb30b8e0b6a0b450b200afc0ad70abf0aa70a830a6b0a530a2e0a1609fe09da09c209aa0985096d09550931090c08e808c3089f08870863082707eb07af0773073706fb06bf06830647060b05cf05930557051b04df04a30467042b03ef03b30377033b02ff02c30287024b021c01e001a40168012c00f000b40078003c0000) else (0x72025f4073d80dc0674a025ca02d012da025002d500e8057a015002d500c80572015002f4032015ac01e00bd803c017e00d005ce00f003dc01e007b802400fe009003ca00d002c9804e7207901cbab1d0fa11cb44d73503a80d5cb0e2e2679981cc066e2c703e086f1e046efde06db12deee36dcb40da02d6da362895e5606b015b621abc4ab2a03500a9ac0d3bab8d37a70d0e24dd38689d3468793019804cd10673124e8833ae86339c900c802465e325e5c324e4a31a88ef2518df2418d63a05d00eb1b188f1a188711183f1018370717e445f838bf7830bf31702b805d7e8bca22dbf45e7bf05e58b015802c,0x76f075c07490729071406f306d306b20693067206530634061405f505d705b705980579055b053b0526050204ea04c504a1047c045804400428041003eb03d303af038a03660341031d030502ed02c802b002980274024f0237021f01fb01e301cb01a6018e01760152013a0122010a00f200cd00b5009d00790054003c00240000))) else (if page < 12 then (if page < 11 then (0x1f60eb065f783ac157f60ef075f683ac157d20e7053f783a41cfca0c5052f6839414bd20e5052f4839418be40ea0730390145d60e7e7072f9824f6c127ae093d5049f203501980c80628213f417a09dfd05e82b7f417a0bbf905c8267e41720b7b905b8267d01780b80590290129ea0a5bd052fa82e6e414b7a0b9e50568296cc1273609397049ca824e8c1272608b93043c98217c81d40abec0da06bde06d035d880e406a0330190045ec0be05bba05b00dfb02e816fb81640afd40ba055ba05902ad480e405a02b015002546063019809c048023801a080f403b0407a02d8203d01df902080e6080e4033c80dc05304072037f503adc80e66807401e00e006402400a7500af5012ca015,0x8550833081107ef07cd07ab0789076707450723070106c506b0069b06860671065c064705fe05dc05ba059805760554053204e904d404bf04aa04950480045e04490434041f040a03f503e003cb03b6039503740353030902e802c702a602850264024301f901a201810160013f011e00fd00dd00bc00a70092003b002700130000) else (0x38011e05b02a013c09303080f805e0280100066f814009f049823ae01500a00498220050018d805c0280132093e005801c00bf05e02c41500a0049824410005e01400700310007e83c41dc0e806783340e1c00db02ec077c00db02dc06fb7067813f8a0cd064f0833416009d0488223c81de0e406782bc1459e0c5054027c11e04c02280a00210007c83d81e80c905c01e2f00f807602000f807402c01400658010006102f01700a0020b804401e009002c001fa0f4076038417609d03e7082e013209604a02200313e01e00b804401e009002dc027c13a09904b0220031820b804f826412c09404400636e0fa055027c13b0007e83e81e80ec05d81f2dc14009d04c8258110018b8050027413209604400625803c01800b40540240066dc1c209f04d025811c01e8003f41e80f106e02f015a07cdb837813e09a04b023803d7e0bc01fc0f407903b01d00c205d01f00e3fc19e0be04f826812c08e00f5e00f207603a01c40b0038e105f027c134096047007a000ff07e83d01b80bc05d81f2000fd07a037019a0bc05681f2fc07f03d01d80dc05e01f4001fa0f4078837019a0bc03e4001fa0f4076037017607cbf02000fe07a03b017807d7804001e40ec06802c00e3e018008a04302100f0040dd850008203e01e00e0060020db82fc15f7004001c40dc06c02781340615808002080f007603801800bc05a0240100033760c1020e783241600a004c824411c010de05f028013e09a04b4001fa0f1077033c19a0b00386dc158080036010407803801780b4019d5c4e702011004801400600271036d7e07f02000fe076038818409e03ee701f407bc502681279c1c00db7f03e01ee0f2073035b3a197f391977f41ea0e5fd07c83d7ec1d60ab,0x13d6133e130212ac127011b1114d111d10ed10ca10a7105e10150fa50f4e0edf0e880e4f0deb0d950d3f0ce90c860c490bf20b9c0b460aef0a980a3409dd095208ef0898084207de077a072306bf0668061105ba0564050004dd047903e203bf035c031302af0231021901cf01b901480125010200df0096007e0066004400220000)) else (if page < 13 then (0x9e04e017007c03c01b808003e01d00d006401dc20cf050027c126091de06c504981fc0be04f8e02700f605b01e008003a0148e02700b803c010007402800bde06c5049817c09e01faac52b04980bc03e00fde050027c12608eaac52b049813c05e00faac52b049807c02200f8003e41e20d806803241700b0049e282b01500a5049f141500930140016000fd07a037019a0bc05c02a012607cdb84001fe0fd070037817c0bc05b827012607cde06c504981840be01fc8054024c1200898003241780b805b82a012607c03c00a0031b68d5e09303c81840b3fa0b705402601260810308104051c5054024c0c20510140046f00f8054024c10007603a0160050019f807002e01500a004980a0031bc0d8a09303f81840bfbc0d5e1c008c026012606102f808003e019de06af0b0038012608003081700a002000f8066f81700b705702a0126036e105f02a012608e014007b8417c0af054024c12202800f40010407c03c01c00b404001d00d00500237c0bc05502a012603a0146f0362824c0fe05f00ff1415009302a80a2000ee074039019e0c505802a0126070014554049df02a014009303f81840be028db81fc07f7c0b8054024c0fe07903b80a38a0d106782a01260910146402a0130093044d4024c12206102e816c051c0054024c12206102c80a0032009e006d81fe0f907302dc1500938003e41dc0eb068032415009304081840820288f01780b603e01d808003e016e84705f907b03941b00c905c01e23c0a804f024c0bc03e014008002c00ede05f027c126091047edc1fe0f9053024f9815c0a8053824fe41ce0d8068033c1920880246ec0f601b8003d01e20bc054024c0c205d0140076e01500a00498240050018f406282f01580a804980e6000ff07c833c18a0bc054024c0f807002280a003a011006c001fe0fd07a03801780bb04e024c0f9fe0cf050027c12608eb1054028012606102080a004001cb8054028012606102c8124051b707f83f41780aa049d0017e0b10400104070020b002000c205c027813404001f,0x175416bd1674162815c41560151414c8148c144013f413831347130a128c11f411a8116c10e1109510250fce0f500eed0ea10e140d7a0d240cce0c6b0be10b8b0b3f0b020a770a5f09fc09d90976091f08e3088d081c07b8072006bc06a4064e05d00587054a050e04ab0488040a03b4035e029f022101d80168010500bb00640000) else (0x1ec0b705902b815009e04b024c0fe07703701780ae03e01b00bc054028010007c01dc5054027012608003d81780b603e014007c01d558a5617f057024c0dc05e01f00bc05402000f807401df40c505e02dc15009304081fc0515009303e80a2000f907b03c41ca0b8aac52b049813c03e00fdb05f825c0fe05f82dc1500a704982000bc031014007f6e140040010404140060020008203c01c00bc0417c0ae054024c072028db05001dc0be054024c10007f01e00e005c0280107082bc15009304880a003d40054024c10003c01c00a0040011e1067827c126091cd05e02ec15009304600c4050011a804e824c11a061028813c0516007002f015009f049823010004f0140080039b6054024c0c20510144b808203e01b80bc054011003ef0358824f8a110054024c12004f01780a004001d00cc401f20e106c82a012609002780c00500200077c82a012609001400863c04f01f008003e01a00b6dc17e09fcf054024c11c03f01d80a003d9e0a804f824c1220280108077c41de0e4067824f3c1760b7050027c126091db050015009304000f0070028008ed82800a80498200078038014007f8a140054024c10003e01e00e005001fc1054024c051bc0d8a093030817c09f6c0a804e024c0bc041014007c03200e,0xea50d990d010c4d0bdd0bae0b640b180a660a2909c5097c08d70881081007d4076407010669061f05bb0596050b0473042a03d303b0034d02ea02ae025801e7017600f800c9007d0000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<868 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<5885 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank) i else 0x40000000000000008441004048000080804000408000004040850180004000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<5886 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<5886 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<5886 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<5886 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<5886 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<5886 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<5886 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<5886 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<5886 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<5886 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<5886 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<5886 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<5886 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 36, refAt (832+i.val)<5886 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<868) : refAt i<5886 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_7 : i<448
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
    · by_cases he3_5 : i<320
      · by_cases he3_4 : i<256
        · have h := seedPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · have h := seedPg4 ⟨i-256,by omega⟩
          rw [show 256+(i-256)=i by omega] at h
          exact h
      · by_cases he5_6 : i<384
        · have h := seedPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := seedPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
  · by_cases he7_10 : i<640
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
        · have h := seedPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h

theorem seedOk (f : Nat → Bool) (h : ∀ j<5886, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<868) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5886, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<868
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4170284c155c0a1304070284c093c0a1306430284c0a9c0a1302a10284c0fdc0a1304030284c14340d110185835f80616082e018582c180616076a018582b28061608260185826b806160b320185826a806160c4a01858264806160d0a018581e4806160b1a018581e78061608f60185829c8061607fa0185823a806160c760185822b8061608ba018582318061608d2018582378061608ee0185823e806160906018582458061609220185824a80616093601858250806160b0e0185825380616095e0185825a806160abe018582ca806160c7e0185825c8061609760185820c806160cf6018581e880616079a0185829980616037a018580dd806160766018581d680616031e018580c2814260802050982088142604f2050981ba814260b3a050982f281572022f0419008bc1b24022f02b5008bc1594022f0413008bc135c022f0599008bc1354022f0625008bc1324022f0685008bc0f24022f058d008bc0f3c022f047b008bc14e4022f03fd008bc11d4022f063b008bc115c022f045d008bc118c022f0469008bc11bc022f0477008bc11f4022f0483008bc122c022f0491008bc1254022f049b008bc1284022f0587008bc129c022f04af008bc12d4022f055f008bc1654022f063f008bc12e4022f04bb008bc19ec022f03d1008bc101c022f03ed008bc1464022f0563008bc1584022f053f008bc14f4022f0509008bc1554022f0553008bc0f84022f0403008bc0224022f06c7008bc03dc022f03f7008bc05e4022f01c5008bc06f4022f01bb008bc0684022f018f008bc045c0c5f04bd0317c10040c5f04bf0317c0a9c0c5f01fd0317c13140c5f06490317c08ac0c5f04c10317c103c0c5f02450317c18bc02d506c982b281b26082606c9826b81b260b3206c9826a81b260c4a06c9826481b260d0a06c981e481b260b1a06c981e781b2608f606c9829c81b2607fa06c9823a81b260c7606c9822b81b2608ba06c9823181b2608d206c9823781b2608ee06c9823e81b26090606c9824581b26092206c9824a81b26093606c9825081b260b0e06c9825381b26095e06c9825a81b260abe06c982ca81b260c7e06c9825c81b26097606c9833d81b2607a206c981e681b260d7e06c9820b81b260aae06c9820381b2607da06c9828c81b260a8206c9829d81b26077a06c980eb81b2603a606c980ea81b26081e06c9820a81b260b0606c9836281b2607fe06c9833481b260c2206c982a781b260aaa06c982a981b2607c206c9804481b260d8e06c981fb81b260d5606c981ea81b26019206c9807d81b2601fe06c9834e81b26080206c9815381b2603fa06488363c14cc0d8f05950363c199c0d8f04490363c112c0d8f06850363c0f240d8f058d0363c0f3c0d8f05390363c0ff40d8f04750363c11ec0d8f05650363c104c0d8f04d70363c16640d8f04d50363c18940d8f04c90363c1a7c0d8f04b70363c12c40d8f04a90363c16240d8f04a30363c12740d8f04970363c124c0d8f048d0363c12140d8f047f0363c11e40d8f04710363c11ac0d8f04650363c117c0d8f04590363c101c0d8f06bb034041b160d7e06c5820b81b160b0606c5820881b160d0a06c581e481b160b1a06c581e881b1605aa06c582ca81b16079a06c581e581b16064a06c582e381b1605ea06c5820581b160b1e06c5820481b16063a06c5815e81b160d1e03408361c155c0d8705410361c14fc0d8705390361c14dc0d87029b0361c0d8c0d87038f0361c095c0d87031f0361c0c9404a902b5820c80ad60d0a02b581e480ad60be602b5835f80ad6082e02b582ab80ad607da02b5820380ad60a8202b5829f80ad60a7202b5829b80ad6076e02b5814e80ad6053602b581cd80ad6071e02b5812b80ad6056a06c381fb81b0e054606c3820181b0e0d8606c581de81b1603a606c580ea81b16082a06c5820881b160b0606c581b181b16063e06c58192809520d8706850361c101c0d87050d0361c14cc0d8705950361c199c0d8704490361c112c0d8705390361c0ff40d8704750361c11ec0d8705650361c104c0d8704d70361c16640d8704d50361c18940d8704c90361c1a7c0d8704b70361c12c40d8704a90361c16240d8704a30361c12740d8704970361c124c0d87048d0361c12140d87047f0361c11e40d8704710361c11ac0d8704650361c117c0d8704590361c0f240d87058d0361c0f3c0d8704010361c19bc0d8704190361c063c0d87063b0361c115c0d87045d0361c118c0d8704690361c11bc0d8704770361c11f40d8704830361c122c0d8704910361c12540d87049b0361c12840d8705870361c129c0d8704af0361c12d40d87055f0361c18fc0d8704b90361c12ec0d87067b0361c0f440d8705190361c1b040d8706b50361c1a2c0d87069101ea41b06080206c1820c81b060d7e06c1820b81b060d0a06c1820381b06021206c180e281b06017206c180dc81b06018606c1805f81b06033a06c1820881b0607fe06c1820a81b0606ea06c1819281b060b060362815ac14cc056b0595015ac199c056b0449015ac112c056b0539015ac0ff4056b0475015ac11ec056b0565015ac104c056b04d7015ac1664056b04d5015ac1894056b04c9015ac1a7c056b04b7015ac12c4056b04a9015ac1624056b04a3015ac1274056b0497015ac124c056b048d015ac1214056b047f015ac11e4056b0471015ac11ac056b0465015ac117c056b0459015ac1a14056b03c9015ac1634056b03cf015ac1004056b066f015ac1064056b018f015ac0e6c056b03b7015ac18ec056b0457015ac1174056b0463015ac11a4056b046f015ac11dc056b047d015ac120c056b048b015ac1244056b0495015ac126c056b04a1015ac161c056b04a7015ac12bc056b04b5015ac157c056b063f015ac12e4056b04bb015ac19ec056b03cd015ac0fb4056b0407015ac158c056b0561015ac1504056b053d015ac0e1c056b0083015ac0ad40d8305f10360c1b040d8706c30362c06e40d8b03b30362c1b140d8f04c10363c13140d8f04bf0363c1b1c0979) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x48b008bc1244022f0495008bc126c022f04a1008bc161c022f04a7008bc12bc022f04b5008bc157c022f0595008bc18fc022f04b9008bc12ec022f0419008bc19ec022f05f3008bc1afc022f0417008bc155c022f03ed008bc101c022f0561008bc1504022f053f008bc14f4022f06c9008bc045c0317041500c5c144c0317050900c5c0714031701bd00c5c06ec031703b300c5c06740317019900c5c066c0317018f00c5c062c051704030145c12f4051704010145c0a84051704bf0145c190c0517029d0145c0a2c098704c30263c1604098f024b0263c131c099704d10265c1334099704cb0267c134c099d05098342814260792050982c68142607a2050982ca81426080e0509828c814260d0e0509807b814260d16050981fb814260d2203d4808bc1064022f06c9008bc0ad4022f0685008bc0f24022f058d008bc0f44022f0595008bc0f34022f06bf008bc105c022f0557008bc101c022f03ed008bc1464022f0541008bc14ec022f0583008bc045c0a13054f0284c15cc0a1306690284c06140a1301c50284c14240c5f04010317c18bc0d33050d034cc1acc0d330403034cc0a8c0d3303f7034cc020c0d3300f5034cc0e540d3300c3034cc03040d330411034cc0f540d330375034cc1a3c0d330325034cc18cc0675062f8342818be0792062f82c6818be07a2062f82ca818be080e062f828c818be0d0e062f807b818be07ee062f834881a620a1306850284c0f240a1305f30284c1afc0a13) (ReplayFast.packedGroup 2 0x8bc0ad4022f0565008bc104c022f04d7008bc1664022f04d5008bc1894022f04c9008bc1a14022f03c9008bc1634022f03cf008bc11ec022f0539008bc0ff4022f0475008bc18ec022f0457008bc1174022f0463008bc11a4022f046f008bc11dc022f047d008bc120c022f))))
def a0 : List (Nat × Nat) := [(139,0xdb03f81760a804e024c07c028), (194,0x1b60bf03f81f20e405c02b415009304001e807c028), (644,0x1b60a002a012608001f00e005001d), (864,0x5041fc0fa05e02b815009304001b80bc03e01b80a805000e), (865,0x2000fd07d03d01e20bf05d824c0f803a), (866,0x36c10007c83841780ad054024c0e0028)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab803a802ae00e200ab8280802ae09e600ab8292802ae01560117828e8045e0a5e011780d6806aa00ab03bb002ac1a1400ab0407002ac0efc00ab03d3002ac0f0c00ab00e1002ac143400ab03c1002ac0fb400ab0519002ac1afc00ab0417002ac14e400ab03fd002ac11d400ab047b002ac159400ab0413002ac135c00ab0599002ac135400ab0625002ac132400ab069f002ac12dc00ab04b1002ac12a400ab0589002ac128c00ab049d002ac125c00ab0493002ac123400ab0485002ac11fc00ab0479002ac11c400ab046b002ac119400ab045f002ac116400ab063b002ac115c00ab045d002ac118c00ab0469002ac11bc00ab0477002ac11f400ab0483002ac122c00ab0491002ac125400ab049b002ac128400ab0587002ac129c00ab04af002ac12d400ab0563002ac157c00ab03a7002ac14a400ab04c1002ac131400ab004f002ac1a5c00ab040d002ac0ccc00ab0367002ac0dac00ab03b3002ac0d1400ab0373002ac0dc400ab0415002ac103c00ab0411002ac196c00ab0661002ac16fc00ab04bb002ac14c40971004f82b08013e0abe004f829b8013e0a6a004f802a8013e009e0117825e8045e089a0117825f8045e089e0117825d8045e08a60117825c8045e08a2011782798045e002a00748032c0e1c00cb03bf0032c0f4c00cb03c30032c13ec00cb06850032c101c00cb00e10032c0f0400cb06bf0032c105c00cb05390032c0ff400cb04750032c11ec00cb05650032c104c00cb04d70032c166400cb04d50032c189400cb04c90032c1a7c00cb04b70032c12c400cb04a90032c162400cb04a30032c127400cb04970032c124c00cb048d0032c121400cb047f0032c11e400cb04710032c11ac00cb04650032c117c00cb04590032c14dc00cb05350032c100400cb06730032c01e400cb007d0032c0e9c00cb004f0032c033c00cb044d0032c113c00cb04530032c114400cb00a50032c037c00cb00b50032c02f400cb03b70032c0eb400cb01b30032c030c00cb04190032c104400cb037101b5400a6021e00298084800a6020a00298030800a6077e002981e9800a607860029827d800a60d0a00298203800a601c2002981e0800a607da0029828c800a60a72002981fe800a608ea0029823d800a60aca00298209800a609ae002982cc800a609aa00298312800a609920029834f800a6096e00298258800a60952002982c4800a609460029824e800a6092e00298249800a6091a00298242800a608fe0029823c800a608e200298235800a608ca0029822f800a608b20029829b800a60a6a00298299800a60d2a00298152800a60542002981fb800a6083200298200800a6010600298031800a6005200658224801960896006583398019600f20065803e80196009e0065806780196089a006582278019608a60065822880196014a0065806f80196036600b48014c0184005303d30014c0f0c005303ed0014c1a54005303f70014c018c005306850014c101c005300830014c0a5c0053010b0014c040c005303bf0014c13ec0053050d0014c1afc005304170014c155c005305190014c13c4005300730014c01d4005303a50014c00a400cb00230032c136c00cb040b0032c0ffc00cb05070032c0c9c00cb050b01ae401860d7e0061820b801860aae0061834280186080e006181f6801860a320061829c8018607fa0061823a8018608f6006182b28018608260061826b801860b320061826a801860c4a00618264801860d3e0061825b80186096200618254801860b120061825180186093a0061824b8018609260061824680186090a0061823f8018608f2006182388018608d6006182328018608be0061822c8018607920061831d8018608ae0061822e8018608c6006182348018608de0061823b8018608fa006182418018609160061824880186092a0061824d801860942006182c380186094e0061825780186096a006182af801860a820061829f801860a660061826c801860b2a006182c6801860be60061831f801860cce006181e78018607a20061825c8018608920061825d8018608960061808b8018606aa0061814e8018607360061815480186054a00618155801860802006182018018607ee00618337801860a1a00618041801860cea006180c580186020a0061803b8018600f2006180278018600a2006180308019600ca013582cb804d6026a051c80c5c1afc0317041700c5c1a140317040700c5c1a1c031700fb00c5c0ef40317039500c5c0334031700c100c5c02fc0317041100c5c0f54031703ff00c5c0cb40317063300c5c0c9406750117823d8045e0a72011781fe8045e08ea0117831d8045e08ae0117822e8045e08c6011782348045e08de0117823b8045e08fa011782418045e0916011782488045e092a0117824d8045e0942011782c38045e094e011782578045e096a011782af8045e0b2a0117831f8045e09720117825d8045e0d0a011781e48045e0b1a011781e88045e079e011781e68045e0be60117835f8045e082e011782ab8045e080e011781f68045e0a32011782b28045e08260117826b8045e0b320117826a8045e0c4a011782648045e0a7e0117829e8045e08320117833d8045e022e018b81cd8062e01de018b80768062e01e2018b83218062e07ee018b82008062e049e018b80fe8062e0bfa018b83248062e044e018b81c48062e081e018b81668062e0d46018b809d8062e02f2018b83588062e0a26018b83088062e0b060414809dc103c0277047b009dc14e4027703fd009dc11d40277063b009dc115c0277045d009dc118c02770469009dc11bc02770477009dc11f402770483009dc122c02770491009dc12540277049b009dc128402770587009dc129c027704af009dc12d40277055f009dc18fc027704b9009dc12ec02770565009dc104c027704d7009dc1664027704d5009dc1894027704c9009dc158c02770561009dc05a40277016b009dc053c0277014b009dc102c027704c1009dc17b4027704c5009dc1024027704bf009dc04ec0979) (ReplayFast.packedGroup 3 0x5580878015600520055803280156070e005580d380156020e0055808180156077e005581e98015607860055827d8015601c20055835f80156082e005582ab801560a72005581fe8015608ea0055823d801560aca005582098015609ae005582cc8015609aa005583128015609920055834f80156096e00558258801560952005582c48015609460055824e80156092e0055824980156091a005582428015608fe0055823c8015608e2005582358015608ca0055822f8015608b20055829b801560a6a0055826c801560776005583028015606aa005581c780156049e0055806f8015607fe0055802a802ae00f200ab803d802ae09c200ab8028802ae089a00ab8227802ae08a600ab8228802ae09ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5630028c158400a3055f0028c14dc00a305350028c01e400a3007b0028c138400a300510055c1134015704bd0055c113c015704530055c1144015704e50055c13a4015700750055c01c4015700df0055c13cc015705250055c12e4015704c10055c12ec015704c5025f401560d0a005582038015607da0055828c8015600c200558082801560212) (ReplayFast.packedGroup 0 0x28c0e1c00a3010f0028c041400a301030028c13ec00a3))))
def a1 : List (Nat × Nat) := [(20,0x50417e0bb0540270126028), (39,0x36d1abcaac52b08e027012605f01e00dc05a02000f8074034017), (40,0x3781abcaac52b0a0827012605e01f00f0076037010007c03a01a), (42,0x14ac2820ff05d82a0138093014008003e01a), (48,0x36c0bb0540270126028), (50,0xa561b709d04b823c0be05702a012603c014008003e01a), (157,0x7142c00e0054024c10005e02800a004001d), (197,0x1c50a003fc19e0a804980f807803801780a004001f)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa782088029e052600a7816b8029e064a00a781ba8029e0c3600a782bb80cda00ab0419002ac1a1400ab0407002ac038400ab06bf002ac105c00ab0557002ac159400ab0541002ac14fc00ab053d002ac14e400ab038f002ac036c00ab029f002ac16c400ab01bb002ac0d5c00ab03b3002ac067400ab0187002ac105400ab0411002ac160c00ab0553002ac0dd400ab06bd002ac0a4c00ab0351002ac15dc0ad5001f82008007e06fa001f81fb8007e077e001f81e98007e0786001f827d8007e0d0a001f82038007e01c2001f82868007e0782001f835f8007e082e001f82ab8007e0a72001f81fe8007e08ea001f823d8007e0aca001f82098007e09ae001f82cc8007e09aa001f83128007e0992001f834f8007e096e001f82588007e0952001f82c48007e0946001f824e8007e092e001f82498007e091a001f82428007e08fe001f823c8007e08e2001f82358007e08ca001f822f8007e08b2001f82a08007e0a7e001f829e8007e0a6e001f829a8007e0b8a001f82cf8007e06fe001f830f8007e07aa001f80ff8007e003e0055800e80156002200558060801560816005581ff8015608a2005581938015608a60055822780156089a00558350801560132005581c78015601b60055805b801560c0a0055814f8015604ba0055812f80156075a0055820c8015606ae005582a3801560a860055814080156030e005582b58015600aa00a7806b8029e076600a780ce8029e052600a7820a8029e0aee00a781ba817d200ab0685002ac101c00ab03bf002ac0f4c00ab03c3002ac038400ab03c1002ac034c00ab004b002ac16c400ab03e1002ac075c00ab0239020740146009e005181fb801460052005180e280146021a005180848014602060051807f801460d0a005182038014600c2005181df8014607a6005181e18014601c2005181e0801460d7e0051820b801460aae005181f6801460a320051829c8014607fa0051823a8014608f6005182b28014608260051826b801460b320051826a801460c4a00518264801460d3e0051825b80146096200518254801460b120051825180146093a0051824b8014609260051824680146090a0051823f8014608f2005182388014608d6005182328014608be0051822c801460c760051822b8014608ba005182318014608d2005182378014608ee0051823e801460906005182458014609220051824a80146093600518250801460b0e0051825380146095e0051825a801460abe0051829f801460a7a0051829b801460a6a005181d3801460b8a005182cf8014606fe0051830f8014607aa005180538014606fa0051800f80146003a005180088014600aa005182058014608a2005180678014600a200ab8354802ae08a600ab8200802ae089e00ab805e802ae089a00ab81c7802ae009600ab826f802ae0c0a00ab81f0802ae007a00ab820c802ae047200ab8207802ae0ca200ab80b0802ae097600ab8039802ae09e604b88053c0f54014f037f0053c040c014f00ff0053c1a14014f04070053c0fb4014f05190053c11ec014f05390053c0ff4014f04750053c18ec014f04570053c1174014f04630053c11a4014f046f0053c11dc014f047d0053c120c014f048b0053c1244014f04950053c126c014f04a10053c161c014f04a70053c12bc014f04b50053c1594014f04130053c135c014f05990053c1354014f06250053c1324014f055f0053c01d4014f00710053c13ac014f04f30053c0f84014f04b90053c08e4014f04bb0053c103c014f06830053c0584014f040d0053c00fc014f01fd0053c03040801005581d3801560c3e005581ea8015606fe005581df8015607a6005581e18015609f60055834280156080e00558070801560a1a0055835f80156082e005582ab801560a72005581fe8015608ea0055823d801560aca005582098015609ae005582cc8015609aa005583128015609920055834f80156096e00558258801560952005582c48015609460055824e80156092e0055824980156091a005582428015608fe0055823c8015608e2005582358015608ca0055822f8015608b20055829b801560a6a005581be80156003e0055800e801560022005582058015608a2005583548015608a60055822780156089a0055802880156080200558350801560132005581c78015601ae0055805b801560c0a005580da8106200a306bf0028c105c00a303ff0028c0c9c00a306850028c101c00a303bf0028c0f4c00a303c30028c038400a303c10028c155c00a305410028c14fc00a3053d0028c07f400a300ab0028c093c00a3040d0028c151c00a306050028c0a7c00a3025f0028c106400a303b70028c09e400a302650028c046400a304110028c0a4c00a301d50028c0ecc037d004f80148013e021e004f80868013e0216004f80848013e020a004f80818013e00c2004f81df8013e07a6004f81e18013e09f6004f83428013e080e004f80708013e0a1a004f81f68013e0a32004f829c8013e07fa004f823a8013e08f6004f82b28013e0826004f826b8013e0b32004f826a8013e0c4a004f82648013e0d3e004f825b8013e0962004f82548013e0b12004f82518013e093a004f824b8013e0926004f82468013e090a004f823f8013e08f2004f82388013e08d6004f82328013e08be004f822c8013e0c76004f822b8013e08ba004f82318013e08d2004f82378013e08ee004f823e8013e0906004f82458013e0922004f824a8013e0936004f82508013e0b0e004f82538013e095e004f825a8013e0ac6004f82af8013e0a6e004f829a8013e070e004f80328013e00aa004f820c8013e00a2004f83208013e02b6004f825d8013e0982004f825c8013e098a004f82798013e00e6004f803a8013e0a42004f80a88013e06fa004f82838013e0816004f827c8013e0156004f80278029e002a00a780538045e00fa011782288045e01be011782298045e0362011782278045e01ae0117827181132015706bf0055c105c015705570055c0ffc0157024f0055c0c9c04b9) (ReplayFast.packedGroup 3 0x493001ac1234006b0485001ac11fc006b0479001ac11c4006b046b001ac1194006b045f001ac1164006b0563001ac1584006b0537001ac14d4006b0419001ac0c1c006b01d7001ac0154006b00df001ac00d4014f00d70053c06e4014f00990053c061c014f044d0053c1044014f044f0053c114c014f04510053c0054014f00110053c0ffc014f03d50053c08dc014f02d70053c09f4014f03e10053c0844014f04eb0053c0dec00b9003581db800d6083200358200800d602120035835f800d6082e00358342800d6080e003582a0800d60a7a003581d9800d6035e00358068800d6033a00358360800d601760035820a800d6072a0035801a8029e017e00a780618029e0aa600a781ea8029e07fe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1c5001ac043c006b010d001ac0404006b04fb001ac1a14006b0407001ac0384006b050d001ac1afc006b0417001ac155c006b0519001ac14e4006b03fd001ac11d4006b047b001ac1594006b0413001ac135c006b0599001ac1354006b0625001ac1324006b069f001ac12dc006b04b1001ac12a4006b0589001ac128c006b049d001ac125c006b) (ReplayFast.packedGroup 0 0x1ac08b4006b040f001ac0894006b0401001ac0df4006b))))
def a2 : List (Nat × Nat) := [(15,0x29586dc2fc136097037817c0bb05702a012605e014007803a00d), (26,0x52b0a083f81be0be05d82dc15c0a8050827c12605e01d80dc05002000e806802c00d), (39,0xa5614105d82a0138093014008003e01a), (40,0xa5614105d82a013809302f80a004001a), (42,0x2fc0fe05f02ec16e0a804982000bc03b01b80bc056028)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24b02b54007e0832001f81c98007e077e001f81e98007e0786001f827d8007e0d0a001f82038007e01c2001f82868007e01ae001f82d88007e036e001f81c68007e03aa001f81d68007e04e2001f813c81042002b037d000ac1a14002b0407000ac0efc002b03d3000ac0f0c002b00e1000ac0f04002b06bf000ac105c002b0557000ac1504002b053f000ac034c002b0015000fc0ffc003f024f000fc1814003f029f000fc1064003f03b7000fc16c4003f01d5000fc1044003f0279000fc0c9404bd001581fb800560a72001581fe8005608ea0015823d800560aca001582098005609ae001582cc8005609aa001583128005609920015834f80056096e00158258800560952001582c48005609460015824e80056092e0015824980056091a001582428005608fe0015823c8005608e2001582358005608ca0015822f8005608b20015829f800560a7a0015829b800560a6a0015800a8007e003a001f82288007e07aa001f82298007e03ee001f82278007e0456001f82268007e046e001f802580f820023037d0008c01440023004f0008c0fdc002300290008c07140023010d0008c0424002306850008c101c002300610008c0efc002303d30008c0f0c002300e10008c0f04002306bf0008c105c002305570008c0fb4002305390008c0ff4002304750008c11ec002305650008c104c002304d70008c1664002304d50008c1894002304c90008c1a7c002304b70008c12c4002304a90008c1624002304a30008c1274002304970008c124c0023048d0008c12140023047f0008c11e4002304710008c11ac002304650008c117c002304590008c10040023001f0008c0044016f00d3005bc033c016f00b7008bc005c022f0605008bc0c04022f0303008bc0e3c022f040d008bc02d4022f00bd008bc0624022f0395008bc02fc022f0411008bc0ffc022f0371008bc0c94022f060d008bc153404b5001782008005e07ee001783428005e080e001780708005e0d7e0017820b8005e0aae001782b28005e0a820017829f8005e0a7a0017829c8005e08320017800b8045e075a011780c78045e030e011782068045e08220117817f8045e0406011782078045e0456011780eb8045e00aa011782d88045e076e0117814f8045e017a011781ca8045e01820117805f8045e07aa011781ff8045e046e0117816b8045e04a2011781928045e04220117819e8045e04b6011783188045e0a860117818c815aa016f0537005bc14d4016f04e5005bc1384016f0451005bc1134016f045302274005e0832001782008005e0d0a001782038005e0b6e001780dc8005e01b6001780eb8005e016a001782078005e06fe06488008c0fb4002300610008c04240023010d0008c0714002300290008c013c002300510008c007c002304010008c0df4002303f70008c1a14002304070008c0efc002303d30008c0f0c002300e10008c0f04002305630008c1584002305370008c14d400230011000bc17f4002f037f000bc080c002f040d000bc07fc002f0017005bc1064016f0307005bc063c016f00ab005bc029c016f01d5005bc030c016f0055005c4029e0d7e00a7820b8029e082200a781728029e06f200a68055c0efc015703d30055c0f0c015700e10055c028c015700bf005c4029e082200a782068029e080200a7820c8029e031e00a7835f8029e082e00a782ab8029e07fe00a781928029e04fa00a7819b8029e04be00a7819d8029e0aea00a7812880cd2002f0401000bc0df4002f0029000bc0434002f0109000bc0184002f03bf000bc0f4c002f03c3000bc13ec002f0685000bc101c002f00e1000bc1434002f06bf000bc105c002f0557000bc0fb4002f0539000bc0ff4002f0475000bc11ec002f0565000bc104c002f04d7000bc1664002f04d5000bc1894002f04c9000bc1a7c002f04b7000bc12c4002f04a9000bc1624002f04a3000bc1274002f0497000bc124c002f048d000bc1214002f047f000bc11e4002f0471000bc11ac002f0465000bc117c002f0459000bc14dc002f0535000bc1814002f0355000bc0c04002f038f000bc00d4002f00d7000bc0264002f044d000bc113c002f0453000bc1144002f0015000bc005c014f03ff0053c102c014f03270053c029c015700b90055c0e54015700c30055c096c015704110055c15340157037103064029e0d7e00a7820b8029e064e00a781d68029e031200a782088029e06e200a7816e8029e04fa033a801ac0eec006b0401001ac1a14006b0407001ac0efc006b03d3001ac0f0c006b00e1001ac0f04006b06bf001ac105c006b03b3001ac0344006b00bd001ac02d4006b00c3001ac0eb4006b0411001ac0dc406d90011820080046021a00118084800460202001181df8004607a6001181e18004609f60011834280046080e00118070800460a1a001181e0800460d7e0011820b800460aae0011829c8004607fa0011823a8004608f6001182b28004608260011826b800460b320011826a800460c4a00118264800460d3e0011825b80046096200118254800460b120011825180046093a0011824b8004609260011824680046090a0011823f8004608f2001182388004608d6001182328004608be0011822c80046045a0011820780046006a001181dd800460c0a001181aa800460606001181c780046081a0011833780046002200a7805e8029e01ae00a7805a8029e018600a781d98029e075a00a782088029e06e2036c8008c1a14002304070008c0efc0023050d0008c14e4002303fd0008c11d40023047b0008c1594002304130008c135c002305990008c1354002306250008c13240023069f0008c12dc002304b10008c12a4002305890008c128c0023049d0008c125c002304930008c1234002304850008c11fc002304790008c11c40023046b0008c11940023045f0008c1164002305370008c14d40023038d0008c02640023061d0008c1134002304150008c113c002304530008c1144002300110053c0f54014f02370053c0f84014f04eb0053c051c00b5) (ReplayFast.packedGroup 3 0xdb000ac12f4002b0605000ac1064002b01d7000ac06840b610011802880046009e001181fb800460052001180e280046021a00118080800460d0a001182038004600c2001181df800460a1a001181f68004607920011829f800460a7a0011800880056002a00b7800f802de07fe00b7800e802de07aa00b78323802de03ee00b78207802de045600b7811b802de07c200b78275802de00b600b7831680172003f03c1000fc0efc003f06bf000fc105c003f0557000fc1594003f0541000fc14fc003f053d000fc14ec003f0539000fc093c003f0605000fc0a7c003f0419000fc0edc003f0357000fc007c016f03b3005bc0674016f0415005bc160c016f0553005bc153c016f0293005bc150c016f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x407000ac0efc002b03d3000ac0f0c002b00e1000ac1afc002b0417000ac155c002b0519000ac1594002b0413000ac135c002b0599000ac1354002b0625000ac1324002b0563000ac1584002b053f000ac14f4002b05c9000ac08ac002b040f000ac08dc002b014b000ac0f54002b04c1000ac0324002b04c5000ac02bc002b04bf000ac0e3c002b) (ReplayFast.packedGroup 0 0xac0ffc002b03f7000ac1a14002b))))
def a3 : List (Nat × Nat) := [(8,0xa5614105d82a0138093014008003400d), (10,0xd8a1b70bf04b017c0bb05602a013209304701780ba028012007803a00c), (11,0x5f825c0fe06f82f81760b705702a012608c03b0178076037014009803c00e), (15,0xdb85f826c0be05d82bc15a0a80498178050016), (26,0xdb84b81fe0fa05f02b815009303b80a805000e), (83,0x7f038419c0bb05702a012609104601c0058028), (85,0xdb84b815c06e02080bc05a00e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5890000c128c0003049d0000c125c000304930000c123c000304890000c03a4000300b70000c0f04000303ed0000c14640003048d0000c12140003047f0000c11e4000304710000c11ac000304650000c117c0003045b0000c1164000304730000c122c000304910000c12540003049b0000c1284000305870000c129c000304af0000c12d4000304ab0000c0f24000305630000c1584000305370000c14d40003055f0000c002c000300690000c019c000300d90000c018c000304c10000c11440003046d0000c1314000304530000c113c0003044d0000c0264000306a10000c035c000304550000c0004001b03830006c13ac001b005b0006c0174001b000f0006c148c001b037b0006c1374001b062d0006c1294001b04bd0006c02f4001b040f0006c0b84001b04bf0006c0e54001b023b0006c12ec001b020d0006c12e4001b037d0006c147c00dd0001831d8000608ae0001822e8000608c600018234800060a72000181fe8000608ea0001823d800060aca000182098000609ae000182cc8000609aa000183128000609920001834f80006096e00018258800060952000182c48000609460001824e80006092e0001824980006091a000182428000608fe0001823c8000608e6000182368000608e2000182358000608ce000182378000608ee0001823e800060906000182458000609220001824a80006093600018250800060b0e00018255800060a7a0001829a800060a760001829f8000608c2000182a880006046e00018115800060432000183468000606fe000181bd8000603c600018206800060002000d808881292001700290005c0714001701a70005c04e40017010f0005c0434001701090005c041c001701050005c03fc001701030005c0184001703d30005c0f0c001706850005c101c001703bf0005c14340017047b0005c18ec001704570005c1174001704630005c11a40017046f0005c14e4001703fd0005c11d4001704770005c11f4001704830005c1594001704130005c135c001705990005c1354001706250005c13240017069f0005c12dc001704b10005c12a4001705890005c128c0017049d0005c125c001704930005c123c001704890005c03a4001700b70005c0f04001706bf0005c105c001705570005c0fb4001705190005c1234001704850005c11fc001704790005c11c40017046b0005c11940017045f0005c116c001704590005c119c001704730005c121c0017048b0005c1244001704950005c126c001704a10005c161c001704a70005c12bc001704b50005c12cc001705630005c1584001705370005c14d40017055f0005c0144001700650005c00440017046d0005c01d4001700710005c1404001705050005c13cc001704f10005c13ac001703a50005c12e4001704610005c12ec001705510005c045c001704550005c184c001700c10005c08e40017040f0005c052c0017014f0005c1304001704ad0005c1314001704bf0005c12f40017000b0006c1814001b03550006c0e3c001b06a10006c172c001b044d0006c1204001b044f0006c0c9c001b04530006c0d74001b035f0006c1144001b05830006c0ef4001b002b0006c1054001b00350006c04f40349000b83428002e080e000b831d8002e0a72000b81fe8002e08ea000b823d8002e0aca000b82098002e09ae000b82cc8002e09aa000b83128002e0992000b834f8002e096e000b82588002e0952000b82c48002e0946000b824e8002e092e000b82498002e091a000b82428002e08fe000b823c8002e08e2000b82358002e08ca000b822f8002e08b6000b822a8002e0182000b82868002e01d2000b82b08002e0832000b80eb8002e0342000b80dc8002e00aa000b806b8002e031e000b80c68002e0d42000b80598002e007e000b80218002e001a000b80b18002e06f6000b80058044e026e0113808980466073a051a808bc18ec022f0457008bc1174022f0539008bc0ff4022f0475008bc11ec022f0565008bc104c022f04d7008bc1664022f04d5008bc1894022f04c9008bc1a7c022f04b7008bc12c4022f04a9008bc1624022f04a3008bc1274022f0497008bc124c022f048d008bc1214022f047f008bc11e4022f0471008bc11ac022f0467008bc1184022f0551008bc1a14022f0407008bc1434022f06bf008bc105c022f053d008bc14ec022f053f008bc08dc022f0219008bc1a34022f059f008bc0854022f01e3008bc0e8c022f00db008bc0c04022f02eb008bc1064022f0415008bc074c022f019d00d24036e074600db82ab8036e0ac600db82b08036e0abe00db81798036e060e00db82c18036e06de05ba805bc0f4c016f03c3005bc13ec077d00a581e3802960b4603c88029c018400a703c10029c0f8400a705510029c0fdc00a700290029c071400a701090029c0f4c00a703c30029c0efc00a706bf0029c105c00a705570029c0fb400a7053f0029c14f400a700d30029c033c00a700530052c08dc014b059f0052c17f4014b05fb0052c0dfc014b02050052c005c014b03010052c194c014b05830052c0dbc0c19005381e08014e077e005380678014e0802005381f08014e0aa2005383428014e080e005381e98014e0786005380708014e0a72005381fe8014e08ea0053823d8014e0aca005382098014e09ae005382cc8014e09aa005383128014e09920053834f8014e096e005382588014e0952005382c48014e09460053824e8014e092e005382498014e091a005382428014e08fe0053823c8014e08e2005382358014e08ca0053822f8014e08b2005382b18014e0ac20053829b8014e0a6a005381ea8014e0c26005380608014e0472005382078014e0296005382608014e098a0053825f8014e097a0053802980296089a00a582278029608a600a5822880296014a00b78015802f2002b03c1000ac0f84002b0551000ac0fdc002b0685000ac101c002b03ff000ac0054016f037f005bc07dc016f01fd005bc0f54016f0613005bc1034016f00c9005bc08e4016f003f005bc048c081d) (ReplayFast.packedGroup 3 0xb82398002e0a7a000b829d8002e0a7e000b81c48002e0106000b80468002e0112000b80458002e08da000b82078002e08c2000b822a8002e0b3e000b833e8002e0aa2000b810a8002e074e000b81808002e081a000b81758002e0832000b820a8002e031e000b80e98002e033a01b88000c00a40003010d0000c0424000301010000c03f4000301030000c0184000303d30000c0f0c000306850000c101c000303bf0000c14340003047b0000c18ec000304570000c1174000304630000c11a40003046f0000c14e4000303fd0000c11d4000304770000c11f4000304830000c1594000304130000c135c000305990000c1354000306250000c13240003069f0000c12dc000304b10000c12a40003))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb823a8002e08f6000b82b28002e0826000b826b8002e0b32000b826a8002e0c4a000b82648002e0d3e000b825b8002e0962000b82548002e0b12000b82518002e093a000b824b8002e0926000b82468002e090a000b823f8002e08f2000b82388002e08d6000b82328002e08be000b822d8002e08ae000b822e8002e08ce000b82318002e08d2) (ReplayFast.packedGroup 0 0xb83428002e080e000b81df8002e01d2000b81e08002e0c76000b829c8002e07fa))))
def a4 : List (Nat × Nat) := [(0,0xa5614105d82b815009c04980a0040016), (5,0x1b70bf02f815009301780a004201d), (10,0x36286dc2fc12c08802f81760af05602a012605e02e80a004802000f007403000c), (41,0xd8a52b0a082ec15c0a804e024c0bc05d0140078030017), (82,0x3821bb), (91,0x36e033), (109,0x3f41c00df06e036419c0c805d824c0f805e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2270028c0dfc007d004f823d8013e0c76004f822b8013e08ba004f82318013e08d2004f82378013e0a72004f81fe8013e08ea004f823b8013e08fa004f82418013e0aca004f82098013e09ae004f82cc8013e09aa004f83128013e0992004f834f8013e096e004f82588013e0952004f82c48013e0946004f824e8013e092e004f82498013e091e004f82448013e0d0a004f82038013e01d2004f835f8013e082e004f81d98013e01a2004f80d08013e033e004f805d8013e0832004f820a8013e075a004f81aa8013e06de036c8025c103c0097063b0025c14e4009703fd0025c11d40097047b0025c1594009704130025c135c009705990025c1354009706250025c13240097069f0025c12dc009704b10025c12a4009705890025c128c0097049d0025c125c009704930025c1234009704850025c11fc009704790025c11c40097046b0025c11940097045f0025c116c009704550025c0184009703d30025c0f0c009703ed0025c018c009706170025c1a14009704070025c0efc0097050d0025c02dc009700d70025c0e34009700370025c1874009704150025c04f40097004b0027c077c009f040d0027c048c02d1004b82078012e0c76004b829c8012e07fa004b823a8012e08f6004b82b28012e0826004b826b8012e0b32004b826a8012e0c4a004b82648012e0d3e004b825b8012e0962004b82548012e0b12004b82518012e093a004b824b8012e0926004b82468012e090a004b823f8012e08f2004b82388012e08d6004b82328012e08be004b822d8012e08aa004b822b8012e08ba004b82318012e08d2004b82398012e08da004b80308012e0782004b835f8012e082e004b82ab8012e0a7a004b829f8012e0b82004b81818012e06fe004b83318012e007e004b81b88012e02660410801bc1a14006f0407001bc1064006f01d700de4003600c2000d81e0800360c76000d822b8003608ba000d829c8003607fa000d823a8003608f6000d82b2800360826000d826b800360b32000d826a800360c4a000d8264800360d3e000d825b800360962000d8254800360b12000d825180036093a000d824b800360926000d824680036090a000d823f8003608f2000d82388003608d6000d82338003608c2000d82a88003608c6000d82348003608e6000d81e9800360786000d81f68003600c6000d82368003601b2000d830b800360a66000d8000800360896000d82248003609e2000d82378003608ee000d823e800360906000d8247800360912000d80e2800360052000d80058003602f2000d80848003601fe000d8081800360d0a000d820380036077e000d8074800360a32000d82328003608be000d822d800360a7a000d829f8003601a6000d806780036001a0037822a800de0c2600378060800de00320037811c800de017a0037805d800de00de00378207800de06fe0037801b8012e0bb2004b81138012e081a004b801d8012e074e004b81818012e02ca004b80de810620003047b0000c18ec000304570000c1174000304630000c11a40003046f0000c14e4000303fd0000c11d4000304770000c11f4000304830000c1594000304130000c135c000305990000c1354000306250000c13240003069f0000c12dc000304b10000c12a4000305890000c128c0003049d0000c125c000304930000c123c000304890000c0fb4000300610000c0714000300290000c002c000301790000c0424000303d30000c0f0c000306850000c101c000303bf0000c03a4000303c10000c1234000304850000c11fc000304790000c11c40003046b0000c11940003045f0000c116c000304590000c11cc000305370000c14d4000300010025c003c0097046d0025c005c0097000d0025c11540097004b0027c019c009f00d90027c1144009f06a10027c114c009f044f02264012e08f6004b831d8012e08ae004b822e8012e08c6004b82348012e08de004b829c8012e07fa004b823a8012e08ee004b823e8012e0906004b82b28012e0826004b826b8012e0b32004b826a8012e0c4a004b82648012e0d3e004b825b8012e0962004b82548012e0b12004b82518012e093a004b824b8012e0926004b82478012e0912004b81f68012e00c2004b80e28012e0052004b80058012e0002004b800b8012e001e004b80818012e0d0a004b82038012e0a32004b82458012e0922004b824a8012e0936004b82508012e0b0e004b82538012e095e004b825a8012e0abe004b80288012e0022004b803a8012e00e2004b82798012e00a6004b825d812e2002f0103000bc0184002f03d3000bc0f0c002f03bf000bc1a14002f0407000bc0fb4002f0519000bc14e4002f03fd000bc11d4002f047b000bc1594002f0413000bc135c002f0599000bc1354002f0625000bc1324002f069f000bc12dc002f04b1000bc12a4002f0589000bc128c002f049d000bc125c002f0493000bc1234002f0485000bc11fc002f0479000bc11c4002f046b000bc1194002f045f000bc1164002f0537000bc14d4002f04eb000bc012c002f044d000bc113c002f0453000bc1144002f0067000bc004400e9000f80308003e07a6000f81e18003e07da000f80318013a001b063b0006c115c001b045d0006c14e4001b03fd0006c11d4001b047b0006c1594001b04130006c135c001b05990006c1354001b06250006c1324001b069f0006c12dc001b04b10006c12a4001b05890006c128c001b049d0006c125c001b04930006c1234001b04850006c11fc001b04790006c11c4001b046b0006c119c001b04610006c1544001b00cf0006c034c001b04630006c11a4001b046f0006c11dc001b047d0006c120c001b048b0006c1244001b04950006c126c001b04a10006c161c001b04ab0006c1afc001b04170006c14f4001b053b0006c14fc001b03870006c08dc001b068d0006c0864001b02150006c08ac001b059f0006c1034001b01e30006c0e8c001b037f0006c0814001b03a70006c1294001b00170006c0c04001b040f0006c036c001b011f0006c0e9402dd) (ReplayFast.packedGroup 3 0x4c10025c1314009704630025c11a4009704730025c018c0097046d0025c0364009705330025c00040097044b0025c1124009704f10025c11bc009704770025c11f4009704830025c123c009704890025c0714009700290025c002c009701790025c0434009701090025c03fc009701030025c1a14009704070025c0efc009700e90025c1464009704650025c117c0097045b0025c122c009704910025c12540097049b0025c1284009705870025c129c009704af0025c12d4009705610025c14f40097055f0025c14fc009704550025c184c009700c10025c0064009702390025c01bc0097040f0025c0534009704b90025c12ec009704bf0025c12f40097004f0025c012c00a303a70028c058400a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4750025c11ec009705650025c104c009704d70025c1664009704d50025c1894009704c90025c1a7c009704b70025c12c4009704a90025c1624009704a30025c1274009704970025c124c0097048d0025c12140097047f0025c11e4009704710025c11ac009704670025c1184009705510025c158c009703ed0025c0f4c009703c30025c01a40097) (ReplayFast.packedGroup 1 0x1b000d0025c0184009703c10025c18ec009704570025c1174009705390025c0ff40097))))
def a5 : List (Nat × Nat) := [(0,0x29585041760ae0540270126028), (6,0x2820bb05702a013809304800a0036018), (7,0x52b0a082ec15009c04980a004001f), (11,0xa5614105d82a01380930140080032017), (27,0x2fc0fe054024c0f4076030817807c028)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5650006c104c001b04d70006c1664001b04d50006c1894001b04c90006c1a7c001b04b70006c12c4001b04a90006c1624001b04a30006c1274001b04970006c124c001b048d0006c121c001b04810006c0c94001b03bd0006c0f04001b05570006c1a14001b04070006c1504001b053f0006c1814001b029f0006c0984001b04190006c0d5c001b05470006c1534001b05430006c074c001b056b0006c1054001b03470006c0c5c06a1000180308000607a6000181e1800060d0a0001820380006077e000182868000608f60001831d8000608ae0001822e8000608c6000182348000608de0001829c8000607fa0001823a8000608ee0001823e800060906000182b28000608260001826b800060b320001826a800060c4a00018264800060d3e0001825b80006096200018254800060b120001825180006093a0001824b800060926000182478000609120001807480006016e000181e0800060d7e0001820b800060aae000181f6800060a320001824680006090a0001823f8000608f2000182388000608d6000182328000608be0001822d8000608e6000182438000609160001824880006092a0001824d800060942000182c380006094e0001825780006096a00018259800060a7a00018299800060abe0001829f8000602060001808580006021e000180e280006005200018005800060002000d8225800360892000d827880036001a004b803a8012e00e6004b826d8012e004a004b80118012e0032004b81d28012e0a0e004b82568012e0902004b822a8012e0762004b82908012e064e004b82dc8012e0972004b81ae8012e077a004b825d8012e076e004b81ac8012e01be004b820c8012e00aa004b83208012e074e004b82368012e0c3e02268006c14cc001b00010006c112c001b04490006c11ec001b063b0006c115c001b045d0006c118c001b04690006c11bc001b05390006c0ff4001b04750006c11dc001b047d0006c120c001b05650006c104c001b04d70006c1664001b04d50006c1894001b04c90006c1a7c001b04b70006c12c4001b04a90006c1624001b04a30006c1274001b04970006c124c001b048f0006c1224001b03ed0006c0184001b01c50006c00a4001b000b0006c05e4001b01090006c0404001b00ff0006c0f4c001b03c30006c1234001b04850006c11fc001b04790006c11c4001b046b0006c1194001b045f0006c116c001b04730006c1a14001b04070006c158c001b053d0006c14fc001b06170006c01a4001b00d90006c018c001b04c10006c11b4001b04c50006c00340097004b0028c0e9c00a302270028c0dfc00a3061f0028c115400a300c10028c006400a3000500214012e0706004b82788012e08f6004b831d8012e08ae004b822e8012e08c6004b82348012e08de004b829c8012e07fa004b823a8012e08ee004b823e8012e0906004b82b28012e0826004b826b8012e0b32004b826a8012e0c4a004b82648012e0d3e004b825b8012e0962004b82548012e0b12004b82518012e093a004b824b8012e0926004b82478012e0912004b80058012e0d0a004b82038012e077e004b82868012e0782004b82458012e0922004b824a8012e0936004b82508012e0b0e004b82538012e095e004b825a8012e0d7e004b820b8012e0ac2004b82af8012e009600518207801460cb20051802780146097a0051825f8014609760051825c801460282005180a6805b2009f03830027c04fc009f004d002d4012e0c76004b822b8012e08ba004b82318012e08d2004b829c8012e07fa004b823a8012e08f6004b82b28012e0826004b826b8012e0b32004b826a8012e0c4a004b82648012e0d3e004b825b8012e0962004b82548012e0b12004b82518012e093a004b824b8012e0926004b82468012e090a004b823f8012e08f2004b82398012e08da004b82378012e08ee004b823e8012e0906004b82478012e0912004b80058012e08e2004b82358012e08ca004b822f8012e08b6004b83428012e080e004b829e8012e0a7e004b82de8012e06fe004b80258013e08aa004f80608013e0032004f80028010a0097037f0025c11ec0097063b0025c115c0097045d0025c118c009704690025c11bc009705390025c0ff4009704750025c11dc0097047d0025c120c009705650025c104c009704d70025c1664009704d50025c1894009704c90025c1a7c009704b70025c12c4009704a90025c1624009704a30025c1274009704970025c124c0097048f0025c1224009706850025c101c009703bf0025c03a4009703c10025c08ec0097067d0025c187c0097040d0025c0c04009704190025c063c009701b70025c03440169000d831d8003608ae000d822e8003608c6000d8234800360a72000d81fe8003608ea000d823d800360aca000d82098003609ae000d82cc8003609aa000d8312800360992000d834f80036096e000d8258800360952000d82c4800360946000d824e80036092e000d824980036091a000d82428003608fe000d823c8003608e6000d80308003607a6000d81e18003607da000d80318003608da000d830b8003608de000d823b8003608fa000d824180036091e000d824480036038a000d8014800360016000d80bc800360d0a000d820380036077e000d8074800360782000d82388003608d6000d8233800360a7a000d829d800360a7e000d8230800360aa2000d80068012e046e004b83468012e0432004b810a8012e0b3e004b80f18012e074e004b80258013e05d6004f81808013e082a004f820c8013e03a6004f80ce816c2009705650025c104c009704d70025c1664009704d50025c1894009704c90025c1a7c009704b70025c12c40097047b0025c18ec009704570025c1174009704630025c11a40097046f0025c14e4009703fd0025c11d4009704770025c11f4009704830025c122c009704910025c12540097049b0025c1284009705870025c12ac009704a50025c0e9c009703a30025c1034009706bf0025c105c0097040f0025c036c0097011f0025c0e9402dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x45d0014c118c005304690014c14e4005303fd0014c11d40053047b0014c1594005304130014c135c005305990014c1354005306250014c13240053069f0014c12dc005304b10014c12a4005305890014c128c0053049d0014c125c005304930014c1234005304850014c11fc005304790014c11cc0053046f0014c11dc0053047d0014c121c005302a30014c0a94005302970014c11b4005304190014c020c005306b50014c03ec005303bd0014c0334005301d30014c02fc005304110014c1054005304810014c0c940053058301b14002e07a6000b81e18002e0d0a000b82038002e077e000b82868002e01d2000b81e08002e0d7e000b820b8002e0aae000b828c8002e08f6000b831d8002e08ae000b822e8002e08c6000b82348002e08de000b829c8002e07fa000b823a8002e08ee000b823e8002e0aca000b82098002e09ae000b82cc8002e09aa000b83128002e0992000b834f8002e096e000b82588002e0952000b82c48002e0946000b824e8002e092e000b82498002e091a000b82438002e00160029835a800a601f6002981de800a6019a002981ca800a6017e00298208800a6090200298192800a6001a0029814c800a604a2002981b1800a60b0a002982c1800a60ad60029820a800a603a60029820c800a606920029819580db2001b06bf0006c105c001b047b0006c18ec001b04570006c1174001b04630006c11a4001b046f0006c14e4001b03fd0006c11d4001b04770006c11f4001b) (ReplayFast.packedGroup 1 0x5306bf0014c105c005305570014c1a14005304070014c14640053063b0014c115c0053))))
def a6 : List (Nat × Nat) := [(0,0x5041760ae0540270126028), (5,0x36e17e0a002f81760a804980bc05001d), (6,0x6dc1e20be05d82c01540a80498204058028), (20,0xa002fc1760b7054024c07c03b01c00bc05001d), (39,0x8c01840ae03801b8080032014)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4750033c11ec00cf05650033c104c00cf04d70033c166400cf04d50033c189400cf04c90033c1a7c00cf04b70033c12c400cf04a90033c162400cf04a30033c127400cf04970033c124c00cf048d0033c121400cf047f0033c11e400cf04710033c11ac00cf04670033c118400cf04650033c117c00cf045b0033c1a1400cf04070033c115400cf06130033c08e400cf040f0033c195c00cf01d7009d400a607da00298342800a6079200298000800a6078a002981e9800a60b1a002981e8800a60016002982ca800a608f60029831d800a608ae0029822e800a608c600298234800a608de0029829c800a607fa0029823a800a608ee0029823e800a60906002982b2800a608260029826b800a60b320029826a800a60c4a00298264800a60d3e0029825b800a6096200298254800a60b1200298251800a6093a0029824b800a6092600298247800a6091200298203800a6080a00298071800a60a3200298246800a6090a0029823f800a608f200298238800a608d600298232800a608be0029822d800a608ce002980148019e072e006782868019e0a26006782888019e0d660067820a8019e08c2006780328019e08320067815b8019e00ce0089822a802260c26008980608022604720089807a8022603ae040e8033c18ec00cf04570033c117400cf05390033c0ff400cf04750033c11ec00cf05650033c104c00cf04d70033c166400cf04d50033c189400cf04c90033c1a7c00cf04b70033c12c400cf04a90033c162400cf04a30033c127400cf04970033c124c00cf048d0033c121400cf047f0033c11e400cf04710033c11ac00cf04670033c118400cf04630033c11a400cf046f0033c11dc00cf047d0033c120c00cf048b0033c124400cf04950033c126c00cf04a10033c161c00cf04ab0033c129c00cf04b30033c014400cf03cd0033c0f2c00cf04870033c1a1400cf04070033c14cc00cf055f0033c0e0400cf06330033c014c00cf040f0033c015400cf02ed0033c129400cf055d0033c163c00cf01d70033c179c00cf02370033c03d400cf03950033c02fc00cf020f0033c07b409010065835f80196082e0065820a801960b0600658201801960d0a006581e4801960a820065829e80196052a006581b7801960c5600658146801960aee0350802ac14f400ab053b002ac085400ab01e701094014e0a7a0053829d8014e05d6005381218085200a303cd0028c0f2c00a302bf0028c0af400a304ad0028c163c0949004b80258014606360051819080cda009705330025c157c0097068f0025c0ce40097059d0025c0c740ab900298342800a60792002982c6800a607a200298005800a60b2a002981e6800a6080e0029828c800a60c760029829c800a607fa0029823a800a608f6002982b2800a608260029826b800a60b320029826a800a60c4a00298264800a60d3e0029825b800a6096200298254800a60b1200298251800a6093a0029824b800a6092600298246800a6090a0029823f800a608f200298238800a608d600298232800a608be0029822d800a608ae0029822e800a608c600298234800a608de0029823b800a608fa00298243800a60d7e0029820b800a60a12002981de800a601f6002981ca800a6018600298060800a6017e00298208800a608aa00298240800a6064a00298319800a606760029819b800a60ada068e8005c18ec001705390005c0ff4001704750005c11ec001705650005c104c001704d70005c1664001704d50005c1894001704c90005c1a7c001704b70005c12c4001704a90005c1624001704a30005c1274001704970005c124c0017048d0005c12140017047f0005c11e4001704710005c11ac001704650005c117c0017045b0005c115c0017045d0005c118c001704690005c11cc001706850005c101c001700830005c022c0017046d0005c1a4408a9000181f68000608f60001831d8000608ae0001822e8000608c6000182348000608de0001829c8000607fa0001823a8000608ee0001823e800060906000182b28000608260001826b800060b320001826a800060c4a00018264800060d3e0001825b80006096200018254800060b120001825180006093a0001824b800060926000182478000609120001824680006090a0001823f8000608f2000182388000608d6000182328000608be0001822d8000608ce000182398000609160001824880006092a0001824d800060942000182c38000609560001834280006080e0001829e800060a760001829f8000600c2000181df800060782000181e98000601d200018286800060786000180008002e0052000b80058012e0386004b80e48012e0096005181c480146010600518046801460112005180458014608da005182078014608c20051822a801460d22005182cf801460456005182a88014604320051810a80146081a005181808014606fe005180f180146040a005181d18014605d60051820c80146094a0051820a80146031e005180e980146033a005182d7801460156005180bd8029a009703ed0025c0184009703c10025c1a14009704070025c0efc009700e90025c1434009703d30025c0f0c009700290025c1afc009704170025c155c009705190025c18ec009705390025c0ff4009704750025c11ec009705650025c104c009704d70025c1664009704d50025c1894009704c90025c1a7c009704b70025c12c4009704a90025c1624009704a30025c1274009704970025c124c0097048d0025c12140097047f0025c11e4009704710025c11ac009704650025c117c0097045b0025c115c0097045d0025c118c009704690025c11bc009704770025c11f4009704870025c158c0097055f0025c1ad4009700fb0025c0ef4009700cd0025c0e54009700c10025c02fc009704110025c1154009704810025c0c940097000d0025c0a64009702510025c0d7c009703630025c0e940097054d0025c1614009705830025c096c0097056b0025c1054009701ed0025c074c009702fb0025c1064009702e50025c0cac0675) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x89824880226092a0089824d802260942008982c380226094e0089825780226096a008982af802260b2a0089831f8022609720089825d80226079e008982b28022608260089826b802260b320089826a802260c4a00898264802260d3e0089825b80226096200898254802260b120089825180226093a0089824b802260926008982478022609120089820380226080a0089807180226091a008982428022608fe0089823c8022608e2008982358022608ce008981cb802260a1a00898289802260a220089835980226082a008982308022600ca0089820c80226056e0089833d8022600ce0089802980226081e008983518022603ae013a8033c18ec00cf04570033c117400cf05390033c0ff400cf) (ReplayFast.packedGroup 2 0x2260052008980bc8022607da008983428022607920089800080226078a008981e9802260b1a008981e88022600160089823d802260c760089822b8022608ba008982318022608d200898237802260a72008981fe8022608ea0089823b8022608fa00898241802260916))))
def a7 : List (Nat × Nat) := [(0,0x1760ae0540270126028), (5,0x19e0a804980a004201d), (20,0x2800ae0540270126028), (37,0x2000fd07c83c41a00cf06282c0126070), (40,0x126092038a0e5), (41,0x3e41c20b804c824c122018), (42,0x1b00b804c824c122018), (50,0x1b607f82fc1700a804981e006c028), (51,0x1c50b002e015009f04982400fe05e014008003a018), (68,0x15c0a804e024c072028)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2980148019e02060067807f8019e0202006780828019e021e006780bc8019e01120067805a8019e070e00678033801ce0a8a007382a4801ce014e00738181801ce017600738355801ce03f200738207801ce044e00738305801ce0d4600738341801ce05620073811b801ce027600738201801ce08c2007381de801ce03c200738275801ce009e00738208801ce097a0073830a801ce097e0073803980346098a00d180348130201770565005dc104c017704d7005dc1664017704d5005dc1894017704c9005dc1a7c017704b7005dc12c40177047b005dc18ec01770457005dc117401770463005dc11a40177046f005dc14e4017703fd005dc11d401770477005dc11f401770483005dc122c01770491005dc12540177049b005dc128401770587005dc12ac017704a7005dc12cc01770051005dc002c017704af005dc12d40177055f005dc18fc017704b9005dc12ec017703cd005dc12a401770589005dc128c0177049d005dc125c01770493005dc123401770485005dc11fc01770479005dc11c40177046b005dc11940177045f005dc116c01770467005dc1afc01770417005dc1a1401770407005dc11540177069d005dc118401770555005dc1054017700b3005dc103c01770657005dc1a0c017701df009d402ce060600b38299802ce0abe00b381d4802ce06e600b3811c802ce0ce200b38165802ce062600b38188802ce05ea00b3817481572014f047b0053c18ec014f04570053c1174014f04630053c11a4014f046f0053c14e4014f03fd0053c11d4014f04770053c11f4014f04830053c1594014f04130053c135c014f05990053c1354014f06250053c1324014f069f0053c12dc014f04b10053c12a4014f05890053c128c014f049d0053c125c014f04930053c123c014f04890053c0004014f04050053c0f14014f03d30053c00a4014f01030053c03fc014f01010053c043c014f01790053c0224014f048d0053c1214014f047f0053c11e4014f04730053c0fb4014f06850053c101c014f00e30053c0f24014f058d0053c0f3c014f048b0053c1244014f04950053c126c014f04a10053c161c014f04a70053c12bc014f04b50053c157c014f05950053c18fc014f04b90053c12ec014f04710053c11ac014f04650053c117c014f04590053c14cc014f06670053c1124014f044b0053c19bc014f03d10053c002c014f01050053c02d4014f00670053c119c014f053d0053c14fc014f04190053c0264014f06ab0053c0bfc014f069d0053c1184014f05510053c08e4014f02b902cf4019e07da006783428019e0792006782c68019e07a2006780058019e08f60067831d8019e08ae0067822e8019e08c6006782348019e08de0067829c8019e07fa0067823a8019e08ee0067823e8019e0906006782458019e09220067824a8019e0936006782508019e0b0e006782538019e095e0067825a8019e0abe006782ca8019e0c7e0067825c8019e0976006781e78019e0aca006782098019e09ae006782cc8019e09aa006783128019e0992006780538019e08320067833d8019e0132006783558019e0d3a00668053c0e1c014f06850053c0f24014f058d0053c0f44014f03cf0053c1654014f03ed0053c14f4014f053f0053c02cc014f03030053c029c0177061f02e0402d608da00b58031802d60cea00788059c0fb4016706850059c0f240167058d0059c0f440167000b0059c11ec0167063b0059c115c0167045d0059c118c016704690059c11bc016705390059c0ff4016704750059c11dc0167047d0059c120c0167048b0059c1244016704950059c126c016704a10059c161c016704a70059c12bc016704b50059c157c016705950059c18fc016704b90059c12ec016703cf0059c0f34016704070059c038c016705190059c1594016704130059c135c016705990059c1354016706250059c13240167069f0059c12dc016704b10059c12a4016705890059c128c0167049d0059c125c016704930059c1234016704850059c11fc016704790059c11c40167046b0059c119c016704870059c1afc016704170059c158c016705610059c0ac4016704030059c13ec016700a70059c18cc016706ab0059c07e40167040f0059c182c016706a30059c1a0c016702370059c04ec016704610059c0ef4016701e10059c077c016704eb0059c013c016704110059c1054016704bd0059c012c016704bf0059c09f4016704c50059c1204016704c10059c028c016700690059c19e401bd00a780058029e0a7200a781fe8029e08ea00a7823d8029e0aca00a782098029e09ae00a782cc8029e09aa00a783128029e099200a7834f8029e096e00a782588029e095200a782c48029e094600a7824e8029e092e00a782498029e091a00a782428029e08fe00a7823c8029e08e200a782358029e08ca00a7822f8029e08b200a782998029e0cce00a782248029e089600a783378029e0c7600a7822b8029e08ba00a782318029e08d200a782378029e08ee00a7823e8029e090600a782458029e092200a7824a8029e093600a782508029e0b0e00a782538029e095e00a7825a8029e0abe00a7831f8029e097200a7825d8029e079a00a781e58029e08b600a782338029e090e00a7835f8029e082e00a783428029e080e00a7822a8029e0d3a00a783098029e018200a782308029e047200a782078029e0cae00a783418029e007e00a7809d8029e003a00a781de8029e03c200a780ef8029e090200a7820a8029e0ab2060e804cc159401330413004cc135c01330599004cc135401330625004cc13240133047b004cc18ec01330457004cc117401330463004cc11a40133046f004cc14e4013303fd004cc11d401330477004cc11f401330483004cc122c01330491004cc12540133049b004cc128401330587004cc129c013304af004cc12d40133055f004cc16540133063f004cc12e4013304bb004cc1a14013303c9004cc1634013303cf004cc19ec013303d1004cc002c01330407004cc103c013306a3004cc075c0275) (ReplayFast.packedGroup 3 0x1826b800060b320001826a800060c4a00018264800060d3e0001825b80006096200018254800060b120001825180006093a0001824b800060926000182478000609120001824680006090a0001823f8000608f2000182388000608d6000182328000608be0001822c8000608ce000182398000609160001824880006092a0001824d800060942000182c380006094e0001825780006096a0001834280006080e000181e4800060ac6000182b0800060a7a00018299800060abe0001829f8000607da0001828c800060002000b81e28002e080a000b81e98002e01c6000b82ca8002e0b1a000b831f8002e0cce000b81e78002e07a2000b825c8002e0892000b825d8002e0896000b83378002e0016))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13829a8004e0a760013829f8004e007e0013801e8004e06fa001380018004e043a001382268004e05f2001382278004e095a001382298004e002604508005c07e40017023303054000608f60001831d8000608ae0001822e8000608c6000182348000608de0001829c8000607fa0001823a8000608ee0001823e800060906000182b2800060826) (ReplayFast.packedGroup 0 0x4e0ab6001381c28004e0a6e))))
def a8 : List (Nat × Nat) := [(0,0xae0540270126028), (5,0x1fe0cf04f8274126091), (9,0xaac52b12604401fa09d04982400a0030010006402200e), (76,0xdb05801c00a804981fc05001d), (89,0x1fe0fd072038419e0c504f826412604f), (90,0x3781b1443c11e04f024c09e03e01d808003a00e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29829d800a60a7e00298110800a6043e002981be800a60d4e002981d2800a60052003580f4800d608aa00358060800d601f60035807f800fa0053038f0014c0eec005305370014c14e4005304810014c0954005300bf0014c15f4005300fb0014c0dac005301790014c0ef40bc1000b835f8002e082e000b80008002e0ab6000b81c28002e0c76000b829c8002e07fa000b823a8002e08f6000b82b28002e0826000b826b8002e0b32000b826a8002e0c4a000b82648002e0d3e000b825b8002e0962000b82548002e0b12000b82518002e093a000b824b8002e0926000b82468002e090a000b823f8002e08f2000b82388002e08d6000b82328002e08be000b822d8002e08ae000b822e8002e08ce000b83428002e080e000b81e48002e0a7a000b829d8002e0a7e000b81c38002e007a000b82078002e0016002981e8800a60b1a002981e0800a60d2a00298014800d6071200358049800d6012a00358110800d6045600358230800d608aa003581028173a005306850014c101c005303c90014c002c005303d10014c1634005303d30014c0f0c005305150014c1afc005304170014c00040053055b0014c18140053038f0014c0efc0053050d0014c1a540053040d0014c00f40053040f0014c0e1c0053047b0014c18ec005304570014c1174005304630014c11a40053046f0014c14e4005303fd0014c11d4005304770014c11f4005304830014c122c005304910014c1254005305650014c104c005304d70014c1664005304d50014c1894005304c90014c1a7c005304b70014c12c4005304a90014c1624005304a30014c127c0053049d0014c125c005304930014c123c005304890014c019c005303850014c1234005304870014c14f4005305370014c14d40053053b0014c14fc00530029001ac0884006b059f001ac08ac006b021f001ac1a9c006b03a7001ac0dfc006b03a5001ac07fc006b01e9001ac1204006b0255001ac02fc006b0569001ac03ec006b061b001ac05e4006b061d001ac1784006b01df020a400a607820029835f800a6082e00298000800a6007a00298207800a60ab6002981c2800a608f60029831d800a608ae0029822e800a608c600298234800a608de0029829c800a607fa0029823a800a608ee0029823e800a60906002982b2800a608260029826b800a60b320029826a800a60c4a00298264800a60d3e0029825b800a6096200298254800a60b1200298251800a6093a0029824b800a6092600298247800a6091200298246800a6090a0029823f800a608f200298238800a608d600298232800a608be0029822d800a60d0a00298203800a6046200298119800a60cb20029822a800a60d6e00298060800a6006200298091800a601fe002980bc800a6007e002981be81a92001706bf0005c105c001700010005c00f40017040f0005c0e1c001706850005c101c0017047b0005c18ec001704570005c1174001704630005c11a40017046f0005c14e4001703fd0005c11d4001704770005c11f4001704830005c122c001704910005c1254001705650005c104c001704d70005c1664001704d50005c1894001704c90005c1a7c001704b70005c12c4001704a90005c1624001704a30005c127c0017049d0005c125c001704930005c123c001704890005c156c001700670005c0eec0017048d0005c12140017047f0005c11e4001704710005c11ac001704650005c117c0017045b0005c119c001703c90005c14f40017053f0005c0c0c0017000b0014c1154005300c10014c025400530029001ac0f3c006b058d001ac0efc006b03c1001ac0f4c006b0605001ac1a54006b05c5001ac1434006b03c3001ac0f14006b038f001ac0a64006b059f001ac0dfc006b0515001ac08c4006b00fb001ac1184006b0101001ac0424006b01a7001ac02e4006b00bd001ac00d400e703ad0039c0e3400e700cf0039c0dac00e7061d0039c0dc400e704150039c104400e701470039c16fc00e70505002d4019e0a820067829f8019e0736006780718019e0932006781aa80a72007b055b001ec0e14007b053b001ec14fc007b02f7001ec08d4043d0029823d800a60c760029822b800a608ba00298231800a608d200298237800a60a72002981fe800a608ea0029823b800a608fa00298241800a60aca00298209800a609ae002982cc800a609aa00298312800a609920029834f800a6096e00298258800a60952002982c4800a609460029824e800a6092e00298249800a6091e00298244800a6091a00298242800a608fe0029823c800a608e200298235800a608ca0029822f800a608b200298299800a60bde002982ca800a60cce00298224800a6089600298337800a6091600298248800a6092a0029824d800a60942002982c3800a6095600298253800a6096600298028800a60d0a00298203800a608b600298000800a600160029822a800a6018200298181800a60d7e0029820b800a60ab6002981c2800a608ce0029829e800a60a760029829f800a60d4600298014800f608c2003d8118800f60442003d8309800f60b3e003d81be800f6072e003d82aa800f60556003d801f800f6082a003d8202800f601fe003d80ef800f60a2a06b48014c18ec005305390014c0ff4005304750014c11ec005305650014c104c005304d70014c1664005304d50014c1894005304c90014c1a7c005304b70014c12c4005304a90014c1624005304a30014c1274005304970014c124c0053048d0014c12140053047f0014c11e4005304710014c11ac005304650014c117c0053045b0014c002c005304550014c0c0c005303bb0014c1164005304570014c1174005304630014c11a40053046f0014c11dc0053047d0014c120c0053048b0014c1244005304950014c126c005304a10014c161c005304a70014c12cc0053049f0014c1afc005304170014c1a14005304070014c1444005300130014c03fc005300f30014c03ec005303bd0014c0784005305150014c1044005304990014c1a3c005303550014c0aac06d5) (ReplayFast.packedGroup 4 0x298245800a609220029824a800a6093e00298247800a6091200298000800a60ab600298033800a608e200298235800a608ca0029822f800a608b600298243800a60792002981e8800a6081a002982c6800a60066002980ab800a6077e002981e0800a607a600298302800a60786002981e2800a6071e0029814c800a60a2a00298014801ce006a007381ca801ce018600738060801ce017e00738208801ce08aa00738240801ce06e200738192801ce03ea007381b1801ce0a9a025a801ac1434006b00fb001ac0414006b0109001ac01dc006b00cf005e400a60d0a002981e4800a607a2002982c6800a60782002981e9800a6078a00298152800a6080e002981e1800a60a2a0029835f800a6082e00298000800a60ab600298302800a60532002981df800a60a1a002982b0800a6075200298005800a60ac60029831d800a608ae0029822e800a608c600298234800a60a72002981fe800a608ea0029823d800a60aca00298209800a609ae002982cc800a609aa00298312800a609920029834f800a6096e00298258800a60952002982c4800a609460029824e800a6092e00298249800a6091a00298242800a608fe0029823c800a608e600298236800a6081a002980ab800a6060a00298237800a608ee0029823e800a6090600298247800a6091200298019800a6010e00298245800a609220029824a800a6093e00298033800a6070a00298238800a608d600298232800a608be0029822d800a6090e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x29823a800a608f6002982b2800a608260029826b800a60b320029826a800a60c4a00298264800a60d3e0029825b800a6096200298254800a60b1200298251800a6093a0029824b800a6092600298246800a6090a0029823f800a608f200298239800a6001600298236800a6010e0029835f800a6082e00298237800a608ee0029823e800a60906) (ReplayFast.packedGroup 1 0xa60d0a00298203800a60c760029822b800a608ba00298231800a608d20029829c800a607fa))))
def a9 : List (Nat × Nat) := [(5,0x1fe0ae054027c126028), (20,0x3fc19c0ae054024c0c2028), (26,0x30016e0ae04f017808203e01e00dc06002f015008003e00e), (30,0xfd070827c13a093), (51,0x11d03fc1fa0bc049810407e02f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2981e2800a6054a00298203800a607860029828a800a60d7e0029820b800a60002002982ad800a60c0a0029814c800a6071e002981df800a600520089831d8022608ae0089822e8022608c600898234802260a72008981fe8022608ea0089823d802260aca008982098022609ae008982cc8022609aa008983128022609920089834f80226096e00898258802260952008982c48022609460089824e80226092e0089824980226091a008982428022608fe0089823c8022608e6008980058022608da00898043802260752008982378022608ee0089823e802260906008982458022609220089824a80226093e0089824780226091200898033802260776008982388022608d6008982328022608be0089822d8022608ce008981b880226065a008981b68022606d60089814380226068a008981d380226082a008980ef802260d6e008980bc8022600e60089822a802260176008981d28022602da008981d180226028e0089802a8118200e7002d0039c0304006900338014800ce0d0a00338203800ce0c760033822b800ce08ba00338231800ce08d20033829c800ce07fa0033823a800ce08f6003382b2800ce08260033826b800ce0b320033826a800ce0c4a00338264800ce0d3e0033825b800ce096200338254800ce0b1200338251800ce093a0033824b800ce092600338246800ce090a0033823f800ce08f200338239800ce001600338236800ce010e0033835f800ce082e00338237800ce08ee0033823e800ce090600338245800ce09220033824a800ce093e00338247800ce091200338000800ce0ab600338033800ce08e200338235800ce08ca0033822f800ce08b60033824d800ce0942003382c3800ce094e00338259800ce095600338299800ce0abe003382f7800ce0066007380ab801ce0b2a00738351801ce079a00738028801ce00e60089805c80226011200db822a8036e01a200db81de8036e03c200db80ef8036e082200db820a8036e065a00db82c18036e01ae00db817c8036e0aba00db81698036e063a00db80258036e068200db813180a0a01af055b006bc0e1401af0537006bc14ec01af0533006bc14fc01af021d006bc16d401af05c7006bc0df403e100d181c2803460a7600d1829f8034601e600d180538034601fe00d181d280346007e00d181be80872011300290044c17bc011300b90044c11ec0113063b0044c115c0113045d0044c118c011304690044c11bc011305390044c0ff4011304750044c11dc0113047d0044c120c011305650044c104c011304d70044c1664011304d50044c1894011304c90044c1a7c011304b70044c12c4011304a90044c1624011304a30044c1274011304970044c124c0113048f0044c1224011305950044c01cc011306a30044c1234011304850044c11fc011304790044c11cc0113000b0044c11b4011301570044c1a14011304070044c021c011306bf0044c105c0113048b0044c1244011304950044c127c011300010044c156c011300670044c02ec011303a50044c029c011301e10044402e60d0a00b98203802e6072e00b98286802e60a2600b9803281aca011300290044c10440113032d0044c1afc011304170044c0dc4011300010044c156c011300bb0044c1a14011304070044c11ec0113063b0044c115c0113045d0044c118c011304690044c11bc011305390044c0ff4011304750044c11dc0113047d0044c1594011304130044c135c011305990044c1354011306250044c13240113069f0044c12dc011304b10044c12a4011305890044c128c0113049d0044c125c011304930044c1234011304870044c120c0113048b0044c1244011304950044c127c0113048f0044c1224011300670044c12140113047f0044c11e4011304730044c002c0113046d0044c021c011301570044c17bc011306a30044c1654011300730044c18cc01130089005cc120401730517005cc062c01730179005c402ee070a00bb829d802ee0a7e00bb810f802ee03ea021c805cc104401730633005cc159401730413005cc135c01730599005cc135401730625005cc13240173069f005cc12dc017304b1005cc11ec0173063b005cc115c0173045d005cc118c01730469005cc11bc01730539005cc0ff401730475005cc11dc0173047d005cc120c0173048b005cc124401730495005cc126c017304a1005cc161c017304ab005cc129c017304b3005cc0144017303cd005cc0ea401730385005cc1afc01730417005cc1a1401730407005cc14cc0173055f005cc0e94017302f9005cc029c0173016f005cc12b40173055d005cc077c017303a3005cc163c01730415005cc012c01730629005cc18240173020b005cc18640ad50089835f80226082e008982ad80226070a0089831d8022608ae0089822e802260a72008981fe8022608ea0089823d802260aca008982098022609ae008982cc8022609aa008983128022609920089834f80226096e00898258802260952008982c48022609460089824e80226092e0089824980226091a008982428022608fe0089823c8022608e2008982358022608ce0089834280226080e0089829d802260a7e008980f480226043a0089811080226074a0089811e8022608c20089828880226014e008981de8022603c200888053c0ea4014f016b0053c05e401e50089835f80226082e0089820880226065a008981928022604fa033a8039c18ec00e705390039c0ff400e704750039c11ec00e705650039c104c00e704d70039c166400e704d50039c189400e704c90039c1a7c00e704b70039c12c400e704a90039c162400e704a30039c127400e704970039c124c00e7048d0039c121400e7047f0039c11e400e704710039c11ac00e704650039c117c00e7045b0039c115c00e7045d0039c118c00e704690039c11bc00e704770039c11f400e704870039c1afc00e704170039c1a1400e704070039c0e5400e700c30039c030400e700bf0039c104400e704550039c120400e703710039c0cb400e703250039c18cc0675) (ReplayFast.packedGroup 4 0x29831d800a608ae0029822e800a608c600298234800a60a72002981fe800a608ea0029823d800a60aca00298209800a609ae002982cc800a609aa00298312800a609920029834f800a6096e00298258800a60952002982c4800a609460029824e800a6092e00298249800a6091a00298242800a608fe0029823c800a608e600298005800a608da00298342800a6080e0029835f800a6082e00298237800a608ee0029823e800a6090600298245800a609220029824a800a6093e00298247800a6091200298000800a60ab600298033800a6070a00298238800a608d600298232800a608be0029822d800a608ce0029824d800a60942002982c3800a6094e00298257800a6096a00298259800a60792002982b1800a60a760029829f800a6075200298043800a60066002981e7800a60b1a002981df800a60782002981e9800a60c0a002981e1800a6071e0029828a800a60052008982088022603c200898061802260d6e0089807f802260212008980bc80226011200b9822a802e6005a00b98039802e6026600b9805e802e6007e00b980a9802e6071a00b981be802e6098200b9830e802e6043a00b98262802e6082a00b981d2802e60cb601668044c0ea40113055b0044c02ec011303a50044c0be4011304ad0044c04ac0113064d0044c059c011304610044c0e8c01130551002a400a60d0a002981e4800a60066002981e7800a60b1a002981e0800a607a6))
def a10 : List (Nat × Nat) := [(20,0x1fe0ae054024c0c2028), (57,0x1800b705702780bc04101f00f006e02f015008003e011), (83,0x30010006102f01700a004101f00e0060020), (93,0xdc05e0274126091), (104,0x6002f013a09304802000c205e028010407c038018008002200e), (107,0x10007e83d01e20dc04e824c12007c)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a10018c161c006304a70018c12bc006304b50018c0f240063055f0018c16540063058d0018c18fc006303cf0018c12e40063018f0018c00c4006704bb0019c00fc0067067b0019c0704006701b70019c06ec006701a30019c075c006701d50019c1054006706c502074004e076e001383428004e080e0013823d8004e0c760013822b8004e08ba001382318004e08d2001382378004e0a72001381fe8004e08ea0013823b8004e08fa001382418004e0aca001382098004e09ae001382cc8004e09aa001383128004e09920013834f8004e096e001382588004e0952001382c48004e09460013824e8004e092e001382498004e091e001382448004e091a001382428004e08fe0013823c8004e08e2001382358004e08ca0013822f8004e08b6001380008004e0d7e0013820b8004e0ab60013805d8004e08aa001380608004e0a7e0013829d8004e070a0013810e8004e06fa0013810f8004e0712001380058004e0832001380768004e08b2001382438004e0792001380f78004e09020013828b8004e0026003380198019e0b2a006782c68019e079a006781e78019e058e006780188019e06b60067801f8019e0b060067807f8019e082a00678289803ea006705170019c0304006705370019c14d4006705330019c0efc006703d30019c02dc0067050d0019c0f0c006705ab0019c028c006700ff0019c041c006701090019c043c0067003f0019c02bc006706a10019c037c006704e70019c13d40067044d0019c1144006704490019c114c0067044f02254004e0d0a001382038004e08f60013831d8004e08ae0013822e8004e08c6001382348004e08de0013829c8004e07fa0013823a8004e08ee0013823e8004e0aca001382098004e09ae001382cc8004e09aa001383128004e09920013834f8004e096e001382588004e0952001382c48004e09460013824e8004e092e001382498004e091a001382438004e00020013829f8004e0d7e0013820b8004e0ab60013829d8004e070a0013810e8004e03de001382408004e0a2e001382418004e091e001382448004e090a0013823f8004e08f2001382388004e08d6001382328004e08be0013822d8004e01760013822a8004e0182001381418004e073e001381db8004e06fa0013810f8004e0712001380058004e0832001380768004e08b2001381e48004e0a6e0013829a8004e0a6600138009800ce079e003382c6800ce077e003381e9800ce016e00338286800ce0786003382d5800ce014600338083800ce021200338087800ce015e00338056800ce0d420033806f800ce09ee0033827a800ce089a00338224800ce005200338225800ce09ce00338227800ce08a604508014c0eac005303d30014c0f0c005300a30014c0efc005300bd0014c02ac0053009b0014c06440053052d0014c06040053018302954004e0742001380058004e08320013823d8004e0c760013822b8004e08ba001382318004e08d2001382378004e0a72001381fe8004e08ea0013823b8004e08fa001382418004e0aca001382098004e09ae001382cc8004e09aa001383128004e09920013834f8004e096e001382588004e0952001382c48004e09460013824e8004e092e001382498004e091e001382448004e0916001382488004e092a0013824d8004e0942001382c38004e09560013835f8004e082e001380c78004e0242001380928004e094a001382088004e0bda001381918004e066e001382ca8004e0676001382ba8004e0bde001382bd80cd2001706bf0005c105c001700010005c156c001703850005c11ec0017063b0005c115c0017045d0005c118c001704690005c11bc001705390005c0ff4001704750005c11dc0017047d0005c120c001705650005c104c001704d70005c1664001704d50005c1894001704c90005c1a7c001704b70005c12c4001704a90005c1624001704a30005c1274001704970005c124c0017048f0005c12240017048d0005c12140017047f0005c11e4001704710005c11ac001704650005c117c0017045b0005c119c001704730005c122c001704910005c12540017049b0005c1284001705870005c129c001704b30005c127c001704ab0005c1a14001704070005c0f240017053b0005c14fc001700670005c002c0027046d0009c00a40027040f0009c0dcc002702f70009c087c0027021d0009c02ec002703890009c08fc0027037d0009c1154002704610009c00b4002700c10009c1444002700330009c16540027058d0009c0f2c002703cf0009c0f44002700130044c0d54011304050044c14540113018b0044c03fc011300430044c00fc011301150044c0474011304a50044c17b40959001382998004e0d7e0013820b8004e0002001382ad8004e0052001382078004e06e60013817b8004e0a7e0013829d8004e070a0013810e8004e0066001382ca8004e0cce001382248004e0896001383428004e0792001382c68004e079e001381e68004e080e0013823d8004e0c760013822b8004e08ba001382318004e08d2001382378004e0a72001381fe8004e08ea0013823b8004e08fa001382418004e0aca001382098004e09ae001382cc8004e09aa001383128004e09920013834f8004e096e001382588004e0952001382c48004e09460013824e8004e092e001382498004e091e001382448004e091a001382428004e08fe0013823c8004e08e2001382358004e08ca0013822f8004e08b60013805d8004e08aa001380608004e08e6001380058004e08da001380168004e08ce0013810f8004e047e001382308004e06fa001381c48004e08b2001382458004e09220013824a8004e0936001382508004e0b0e001382538004e09660013829b8004e06c2001381af8004e0b06001381d58004e058e0013820a8004e095a001380f88004e023a001381928004e00260089820880226032a008980c48022603ba05a68019c14dc006705390019c0f4c006706050019c0f0c006703c50019c0e3c006702990019c0d7c006702590019c15e404a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x31824e800c6092e00318249800c6091e00318244800c6091a00318242800c608fe0031823c800c608e200318235800c608ca0031822f800c608b600318000800c60d7e0031820b800c60ab60031805d800c608aa00318060800c60a7e0031829d800c6070a0031810e800c606fa0031810f800c6071200318005800c6083200318076800c608b200318233800c608e60031829b800c60a6a00318299800c60062003381df800ce07a600338286800ce07860033828a800ce01f60033807f800ce00760033801f800ce09ba00338015800ce005a00338226800ce08a200338236800ce08a600338118800ce089e00338230800ce08960033800281122006300010018c1afc006304170018c156c006300bb0018c14cc006305370018c14fc0063053b0018c0e140063021d0018c0df4006300130018c07c4006303b70018c1a14006304070018c11ec0063063b0018c115c0063045d0018c118c006304690018c11bc006305390018c0ff4006304750018c11dc0063047d0018c120c006305650018c104c006304d70018c1664006304d50018c1894006304c90018c1a7c006304b70018c12c4006304a90018c1624006304a30018c1274006304970018c124c0063048f0018c12240063048d0018c12140063047f0018c11e4006304710018c11ac006304650018c117c0063045b0018c1154006300c10018c087c006303890018c002c006304190018c03b40063048b0018c1244006304950018c126c0063) (ReplayFast.packedGroup 2 0x318342800c6080e0031823d800c60c760031822b800c608ba00318231800c608d200318237800c60a72003181fe800c608ea0031823b800c608fa00318241800c60aca00318209800c609ae003182cc800c609aa00318312800c609920031834f800c6096e00318258800c60952003182c4800c60946))))
def a11 : List (Nat × Nat) := [(5,0xff05702a0126028), (9,0x8003ec1b80cd05702a0126028), (20,0xdb84b815c07c03901b40c8051026010407c03001780b404400e), (24,0x8003ec1b80ae054024c0a0028)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53f0014c00a4005702210015c08cc0057023d0015c11b4005704610015c193c005700470015c05b4005706270015c05040057013f0015c1304005704b90015c12f4005704c50015c12fc09750029828a800a60a1a002980eb800a601da00298299800a603ea002980f4800a60d1a00298240800a60b4a00298236800a601460029827a800a602b200298224800a6006a002983398112a002706850009c101c0027047b0009c18ec002704570009c1174002704630009c11a40027046f0009c14e4002703fd0009c11d4002704770009c11f4002704830009c1594002704130009c135c002705990009c1354002706250009c13240027069f0009c12dc002704b10009c12a4002705890009c128c0027049d0009c125c002704930009c123c002704890009c002c002704190009c03b4002706bf0009c105c002700010009c156c002703850009c1234002704850009c11fc002704790009c11c40027046b0009c11940027045f0009c116c002704730009c121c0027048b0009c1244002704950009c126c002704a10009c161c002704a70009c12cc002703c90009c14ec0027053f0009c087c0027021d0009c02ec002703890009c0df4002704550009c0304002700130014c0ef4005300670014c03fc005301090014c00c4005300290015c103c005702350015c0de40057046d0015c10440057002d0015c061c005701250015c04bc005703cf0015c12b40057058d0015c07bc005700ab0240400a600260029829c800a607fa0029823a800a608f6002982b2800a608260029826b800a60b320029826a800a60c4a00298264800a60d3e0029825b800a6096200298254800a60b1200298251800a6093a0029824b800a6092600298246800a6090a0029823f800a608f20029831d800a608ae0029822e800a608c600298234800a608de0029823b800a608fa00298241800a6091e00298244800a600020029835f800a6082e002982ad800a60a7e0029829d800a6070a0029810f800a601760029810e800a606fa00298342800a6080e00298238800a608d600298232800a608be0029822d800a608aa00298060800a6077a002981c4800a600160029820c800a601da00298033800a601fe00298018800a6011200298084800a608b200298243800a6091600298248800a6092a0029824d800a60942002982c3800a6094e00298259800a60a6e0029829a800a60a6600298351800a6025a002981df800a607a600298256800a60786002980f7800a60a2a00298240800a60b4a002982cd800a601460029827b800a609ea00298014800ae0d42002b8224800ae005600ad8226802b6089600ad8228802b608a6044e804dc1afc01370417004dc0ddc01370375004dc103c013701330208402260d7e0089820b802260d0a00898203802260a1a0089828980226077e0089820a802260d46008981bb8103a00cf00f30033c13f401e90031831d800c608e200318235800c608ca0031822f800c608b60031822a800c607120031822c800c608ae0031822e800c608ce00318231800c608d200318239800c60a6e0031829a800c60a660031801d800c6007e0031826e800c6005600318016800c6089a00318228800c608da00318229800c6046200318227800c608c200318225800c6000a04488009c1a14002704070009c11ec0027063b0009c115c0027045d0009c118c002704690009c11bc002705390009c0ff4002704750009c11dc0027047d0009c120c002705650009c104c002704d70009c1664002704d50009c1894002704c90009c1a7c002704b70009c12c4002704a90009c1624002704a30009c1274002704970009c124c0027048f0009c12240027048d0009c12140027047f0009c11e4002704710009c11ac002704650009c117c0027045b0009c0004002706bf0009c105c0027055b0009c02ec002704550009c03040027053f0009c14ec002703850009c087c002703890009c08740027000b0009c1064002700ed0009c121c002700130018c0d840063035f0018c160c006303ab0018c1054006305130018c074c006300f30018c065c006300670018c0c94006300310044c10440113018700c94019e0756006781be8019e0a6e006782998019e0902006780f88019e0066006781638019e079a05948019c0f4c006703c30019c14540b350031831d800c60a72003181fe800c608ea0031823d800c60aca00318209800c609ae003182cc800c609aa00318312800c609920031834f800c6096e00318258800c60952003182c4800c609460031824e800c6092e00318249800c6091a00318242800c608fe0031823c800c608e200318235800c608ca0031822f800c608b60031835f800c6082e003182ad800c601760031822a800c60a7e0031829d800c6070a0031810e800c608ae0031822e800c608c600318234800c608de0031823b800c608fa00318241800c6091600318248800c6092a0031824d800c60942003182c3800c6094e00318259800c603de00318192800c6095a00318097810420027063b0009c14e4002703fd0009c11d40027047b0009c1594002704130009c135c002705990009c1354002706250009c13240027069f0009c12dc002704b10009c12a4002705890009c128c0027049d0009c125c002704930009c1234002704850009c11fc002704790009c11c40027046b0009c11940027045f0009c116c002700010009c1afc002704170009c156c002700bb0009c11540027053f0009c14ec002703850009c08740027037d0009c115c0027045d0009c118c002704690009c11bc002704770009c11f4002704830009c122c002704910009c12540027049b0009c1284002705870009c129c002704b30009c12ac002706850009c0f24002705370009c14cc002700130018c12b4006301f10018c00c4006703a10019c0474006701290019c04bc006703cf0019c1034006704a50019c10440067058d0019c035c006703250019c0f4c006705850019c0f140067068f0019c0d5c006703410019c0c640ad5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb0014c1064005300010014c1afc005304170014c004c005302f70014c103c005301d70014c1594005304130014c135c005305990014c1354005306250014c13240053069f0014c12dc0053047b0014c18ec005304570014c1174005304630014c11a40053046f0014c14e4005303fd0014c11d4005304770014c11f4005304830014c122c005304910014c12540053049b0014c1284005305870014c129c005304b30014c0be4005304ad0014c0e94005304b10014c12a4005305890014c128c0053049d0014c125c005304930014c123c005304890014c03b40053055b0014c0e140053048d0014c12140053047f0014c11e4005304710014c11ac005304650014c117c0053045b0014c1164005304670014c11cc005304870014c12bc005304b50014c0f24005305630014c15840053053b0014c157c0053053f0014c046c0053012d0014c1a8c0053040d0014c1154005303bf0014c0f04005303d30014c1434005303c30014c0f14005305150014c03e4005301010014c0414005301790014c00ac005300290016c0df4005b02210016c08cc005b023d0016c11b4005b04610016c193c005b00470016c05b4005b06270016c0504005b013f0016c1304005b04b90016c12f4005b04c50016c12fc0975002b81c4800ae010e002b8346811b2005300ed0014c075c0053050d0014c1454005300f90014c05e4005301050014c0404005303850014c0f24005305630014c15840053053b0014c157c0053) (ReplayFast.packedGroup 0 0x5306850014c101c0053))))
def a12 : List (Nat × Nat) := [(9,0xdc05702a0126028), (20,0x15c0a80498144060028), (25,0x1b705602000d804101c00bc05a00c), (51,0x50018008002080f8060020), (77,0x4041f20a80498144050011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb83128002e0992000b83428002e0792000b82038002e02f2000b835b8002e0b1a000b81e78002e08f6000b831d8002e08ae000b822e8002e08c6000b82348002e08de000b829c8002e07fa000b823a8002e08ee000b823e8002e0906000b82458002e0922000b824a8002e0936000b82508002e0b0e000b82538002e095e000b825a8002e0abe000b82ca8002e0c7e000b825c8002e0976000b83418002e0d3e000b825b8002e0962000b82558002e0966000b80288002e038e000b80008002e0952000b82c48002e0946000b824e8002e092e000b82498002e091a000b82438002e093e000b835f8002e082e000b82a08002e0a7e000b807b8002e0732000b828a8002e0a2e000b824c8002e0902000b81278002e0536000b83218002e076e000b81aa8002e0542000b801b8002e030a000b820c8002e0806000b80ce810520003063b0000c14e4000303fd0000c11d40003047b0000c1594000304130000c135c000305990000c1354000306250000c13240003069f0000c12dc000304b10000c12a4000305890000c128c0003049d0000c125c000304930000c1234000304850000c11fc000304790000c11c40003046b0000c11940003045f0000c116c000304570000c1174000304670000c118c000304690000c11cc0003046f0000c11dc0003047d0000c121c000304830000c123c000306bf0000c105c000306850000c101c000303c90000c15040003053d0000c14ec0003053f0000c1224000300010005c0e140017055b0005c002c002704190009c03b4002700130014c0bdc0053040f0014c075c005300290015c0e54005700c30015c0304005700bf0015c1044005704550015c1204005701e90015c0c94005702210015c096c005703890015c08cc0057023d0015c151c0057046d0015c1184005701590015c00ac005b01790016c05cc005b01c70016c05dc005b06b70016c17fc005b058d0016c17c4005b03cf0016c192c005b018f0016c1ae4005b01b90016c0ecc0519002b8005800ae0832002b8000800ae0d7e002b820b800ae0026002b817b800ae081e002b831d800ae08ae002b822e800ae08c6002b8234800ae0a72002b81fe800ae08ea002b823d800ae0aca002b8209800ae09ae002b82cc800ae09aa002b8312800ae0992002b834f800ae096e002b8258800ae0952002b82c4800ae0946002b824e800ae092e002b8249800ae091a002b8242800ae08fe002b823c800ae08e6002b8238800ae08d6002b8232800ae08be002b822d800ae0d0a002b8203800ae08de002b823b800ae08fa002b8241800ae091e002b8244800ae0052002b8060800ae08aa002b81c2800ae0ab6002b829f800ae0a76002b8243800ae017e002b8240800ae03d2002b8110800ae0466002b8236800ae02b2002b8233800ae047a002b8230800ae072a002b8061800ae0822002b8192800ae04b6002b82a3800ae0712002b80eb800ae0916002b8248800ae092a002b824d800ae0942002b82c3800ae094e002b8259800ae05f2002b8256800ae074a002b8255800ae02d6002b80b6800ae0742002b8093800ae0746002b80a3800ae094a002b820a800ae06ea066a8014c1a14005304070014c002c005304190014c0004005306bf0014c105c005300130014c0bdc0053040f0014c075c005303a50014c11ec0053063b0014c115c0053045d0014c118c005304690014c11bc005305390014c0ff4005304750014c11dc0053047d0014c120c005305650014c104c005304d70014c1664005304d50014c1894005304c90014c1a7c005304b70014c12c4005304a90014c1624005304a30014c1274005304970014c124c0053048f0014c1224005300ed0014c1234005304850014c11fc005304790014c11c40053046b0014c11940053045f0014c116c005304670014c11cc0053048b0014c1244005304950014c126c005304a10014c161c005304a70014c12bc005304b50014c12ac0053053d0014c14ec005300290015c00ac005b002d0044c00c4011300930044c0254011304610044c1154011300890051c05c4014703a30051c0154014702170051c1554014701e30051c1054014701430252402260d0a008982038022608f60089831d8022608ae0089822e8022608c6008982348022608de0089829c8022607fa0089823a8022608ee0089823e802260aca008982098022609ae008982cc8022609aa008983128022609920089834f80226096e00898258802260952008982c48022609460089824e80226092e0089824980226091a00898243802260002008981c2802260d7e0089820b802260ab60089829f802260a76008982418022609160089824880226092a0089824d802260942008982c380226094e0089825780226096a008982428022608fe0089823c8022608e6008982388022608d6008982338022600160089820c80226091e008982448022601da0089800980226074a0089817b80226081e00898014802260056008981108022608ca0089822f8022608b6008980eb80226005a0089801880226012a0089822a8022603d200898240802260a2e008980438022608da008981be80226093e008980bc8022602ea0089807c8022609fe00898286802260d66008980578022608060089805180226054604988018c019c0063017900b5400b60002002d835f800b6082e002d8009800b605ee002d8207800b60016002d820c800b60c76002d822b800b608ba002d8231800b608d2002d829c800b607fa002d823a800b608f6002d82b2800b60826002d826b800b60b32002d826a800b60c4a002d8264800b60d3e002d825b800b60962002d8254800b60b12002d8251800b6093a002d824b800b60926002d8246800b6090a002d823f800b608f2002d8239800b60d0a002d81e4800b602b2002d80aa800b60c72002d8236800b6079e002d834a81632005701d70015c157c005703890015c019c005701790015c05ac005701670015c0564005706510015c11b4005704bb0015c08c4005704b90015c050408c1) (ReplayFast.packedGroup 3 0x4130009c135c002705990009c1354002706250009c13240027069f0009c12dc002704b10009c11ec0027063b0009c115c0027045d0009c118c002704690009c11bc002703fd0009c11d4002704770009c11f4002704830009c122c002704910009c12540027049b0009c1284002705870009c12ac002704a70009c12cc002705950009c0144002705e90009c0e4c002704a90009c1624002704a30009c1274002704970009c124c0027048d0009c12140027047f0009c11e4002704710009c11ac002704650009c117c0027045b0009c11cc0027053d0009c14fc002706890009c1ab4002706b10009c11b4002704550009c1064002701f902e04002e0aca000b82098002e09ae000b82cc8002e09aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1382548004e0b12001382518004e093a0013824b8004e0926001382468004e090e001382418004e0916001382488004e092a0013824f8004e0d0a001382038004e0026002981cc800a60a2a0029828b800a6093200298321800a6049e04808009c1594002705390009c0004002706850009c0f24002704070009c1adc0027058d0009c0f440027) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1382378004e0a72001381fe8004e08ea0013823b8004e08fa001382b28004e08260013826b8004e0b320013826a8004e0c4a001382648004e0d3e0013825b8004e0962) (ReplayFast.packedGroup 0 0x4e00020013823d8004e0c760013822b8004e08ba001382318004e08d2))))))
def a13 : List (Nat × Nat) := [(0,0x5702a0126028), (5,0x2c20b8054024c10006101f00e0050020), (9,0xa002f815009304000e0050020), (24,0x38018008003081780b805002080f8060020)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d8235800b608ca002d822f800b608b6002d8342800b6080e002d81c4800b60056002d8041800b60116002d835781152005706bf0015c105c0057053b0015c14fc005703ed0015c156c005702f7010f4002e02f2000b80008002e0c76000b829c8002e07fa000b823a8002e08f6000b82b28002e0826000b826b8002e0b32000b826a8002e0c4a000b82648002e0d3e000b825b8002e0962000b82548002e0b12000b82518002e093a000b824b8002e0926000b82468002e090a000b823f8002e08f2000b82388002e08d6000b82328002e08be000b822d8002e08ae000b822e8002e08ce000b82318002e08d2000b82398002e08de000b823b8002e08fa000b82438002e0906000b82458002e0922000b824a8002e0936000b82508002e0b0e000b82538002e0966000b82558002e0d7e000b820b8002e0d0a000b82038002e0ac6000b82b08002e0a7a000b829d8002e0a66000b82af8002e0a7e000b82078002e0016002b81c4800ae010e002b8046800ae0126002b804a800ae08da002b81f6800ae08c2002b822a800ae0ab6002b8110800ae03ee002b80f4800ae03d6002b8114800ae0456002b8240800ae074e002b8117800ae060e002b81cd800ae0b52002b8156800ae0a2e002b82ca800ae0806002b81e6800ae00a2002b8286800ae0aba002b807c800ae072a05a08005c05e4001700010005c1594001704130005c135c001705990005c1354001706250005c13240017069f0005c12dc0017047b0005c18ec001704570005c1174001704630005c11a40017046f0005c14e4001703fd0005c11d4001704770005c11f4001704830005c122c001704910005c12540017049b0005c1284001705870005c129c001704b30005c12c4001704a90005c1624001704a30005c127c001704ab0005c1afc001704170005c1a14001704070005c15040017053d0005c14fc001706b70005c1654001700510005c002c0057039b0015c004c005703970015c1434005705130015c100c005702910015c0a3c005704150015c092c005703450015c15ac005704190015c039c005704990015c155c00570357014e4002e0aca000b829c8002e0002000b83428002e0792000b82038002e02f2000b835b8002e0b1a000b81e88002e0826000b826b8002e0b32000b826a8002e0c4a000b82648002e0d3e000b825b8002e0962000b823d8002e0c76000b822b8002e08ba000b82318002e08d2000b82378002e07fa000b823a8002e08ee000b823e8002e0906000b82458002e0922000b824a8002e0936000b82508002e0b0e000b82558002e094e000b82598002e0b2a000b80288002e0bd2000b81e78002e079a000b80e38002e0d7e000b820b8002e0a82000b829e8002e0a66000b82af8002e00ce000b81ca8002e0016002b8009800ae072e002b8286800ae0a26002b8201800ae0522002b8147800ae082a002b8125800ae0766002b81a2800ae0ad6002b820c800ae0b26002b8208800ae06ea002b818f800ae0676002b82ce800ae05a6055c8005c1594001704130005c135c001705990005c1354001706250005c1324001706850005c0f24001704070005c05e4001706b70005c1634001703cf0005c11ec0017063b0005c115c0017045d0005c118c001704690005c11bc001705390005c0ff4001704750005c11dc0017047d0005c120c0017048b0005c1244001704950005c126c001704a10005c161c001704a70005c12bc001704b50005c157c001705950005c18fc001704b90005c12ec001706830005c14cc001706670005c11240017044b0005c1a7c001704b70005c12c4001704ab0005c12cc001700510005c071c001701730005c0004001704a90005c1624001704a30005c1274001704970005c124c0017048d0005c12140017047f0005c11e4001704710005c11ac001704650005c117c001704590005c11cc001706bf0005c105c001705410005c14f40017000b0015c0e5c0057050d0015c144c005704030015c1054005700650015c0a84005702ad0015c0934005705830015c1064005704050015c11b40057028d0015c1aec005703b30015c0d1c005700b50015c164c005700370015c15ac005703ed0015c1044005703b70015c0c7c0057055b0015c0dd406c5000b831d8002e08ae000b822e8002e0a72000b81fe8002e08ea000b823d8002e0aca000b82098002e09ae000b82cc8002e09aa000b83128002e0992000b834f8002e096e000b82588002e0952000b82c48002e0946000b824e8002e092e000b82498002e091a000b82428002e08fe000b823c8002e08e2000b82358002e08ce000b83428002e0792000b82038002e02f2000b835b8002e0b1a000b81e78002e08c6000b82348002e08de000b823b8002e08fa000b82418002e0916000b82488002e092a000b824d8002e0942000b82c38002e094e000b82578002e096a000b82af8002e0b2a000b831f8002e0972000b825d8002e0d06000b80148002e08c2000b80e38002e0002000b824f8002e0a82000b829f8002e01ee000b8005800ae0732002b828a800ae0aaa002b82a8800ae0932002b820a800ae0806002b8154800ae04ae002b820c800ae0536002b80ce800ae076e00368014c14cc005306850014c101c005301790014c1adc005305950014c199c005304490014c112c005303c90014c1634005303cf0014c05cc005300010014c14e4005303fd0014c11d40053047b0014c1594005304130014c135c005305990014c1354005306250014c13240053069f0014c12dc005304b10014c12a4005305890014c128c0053049d0014c125c005304930014c1234005304850014c11fc005304790014c11c40053046b0014c11940053045f0014c11640053063b0014c115c0053045d0014c118c005304690014c11cc0053046f0014c11dc0053047d0014c120c0053048b0014c1244005304950014c127c005305110014c004c0053039b0014c03dc005305150014c1264005302a10014c0a9c005304030014c11b4005300470014c1aec00ed) (ReplayFast.packedGroup 4 0x77823c801de08e200778235801de08ca0077822f801de08b200778342801de0792007782c6801de079e00778299801de0b2a00778333801de089200778225801de0d76007781c3801de0c760077822b801de08ba00778231801de08d200778237801de08ee0077823e801de090600778245801de09220077824a801de093600778250801de0b0e00778253801de095e0077825a801de0abe0077831f801de09720077825d801de08e600778203801de070a00778030801de080a00778072802d200cb06850032c0f2400cb04070032c05e400cb000b0032c00b400cb06b70032c163400cb03d10032c000400cb063b0032c115c00cb045d0032c118c00cb04690032c14e400cb03fd0032c11d400cb047b0032c159400cb04130032c135c00cb05990032c135400cb06250032c132400cb069f0032c12dc00cb04b10032c12a400cb05890032c128c00cb049d0032c125c00cb04930032c123400cb04850032c11fc00cb04790032c11cc00cb06bf0032c105c00cb053d0032c14fc00cb046d0032c00f400cb02ff0032c07f400cb03ed0032c089c00cb05190032c0e6c00cb02ad0032c03dc00cb050d0201400b60002002d831d800b60a72002d81fe800b608ea002d823d800b60aca002d8209800b609ae002d82cc800b609aa002d8312800b60992002d834f800b6096e002d8258800b60952002d82c4800b60946002d824e800b6092e002d8249800b6091a002d8242800b608fe002d823c800b608e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7782cc801de09aa00778312801de09920077834f801de096e00778258801de0952007782c4801de09460077824e801de092e00778249801de091a00778242801de08fe) (ReplayFast.packedGroup 0 0x1de0a72007781fe801de08ea0077823d801de0aca00778209801de09ae))))
def a14 : List (Nat × Nat) := [(5,0x2c20e0054024c100028), (20,0xb082a012608002f00a0040019), (21,0x1c20a8050024c05001c), (22,0xe1054024c050021), (50,0x2c20a8049820005001e), (59,0xdb0478150093014008003e01d)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13823a8004e08f6001382b28004e08260013826b8004e0b320013826a8004e0c4a001382648004e0d3e0013825b8004e0962001382548004e0b12001382518004e093a0013824b8004e0926001382468004e090a0013823f8004e08f2001382388004e08d6001382338004e0d7e0013820b8004e0d0a001382038004e0a7a0013829a8004e0a76001382998004e00260025828c80096001e002582ca8009600ee002581e680096020a0025834480096072e00258289800960a220025820a8009608c2002582c18009606ee002581758009600a6002582ed80096069e002581bd80096058601e48007c1a14001f04070007c1464001f03850007c0004001f063b0007c14e4001f03fd0007c11d4001f047b0007c1594001f04130007c135c001f05990007c1354001f06250007c1324001f069f0007c12dc001f04b10007c12a4001f05890007c128c001f049d0007c125c001f04930007c1234001f04850007c11fc001f04790007c11c4001f046b0007c1194001f045f0007c116c001f04570007c1174001f04630007c11a4001f046f0007c11dc001f047d0007c121c001f04830007c122c001f04910007c1254001f049b0007c1284001f05870007c129c001f04b30007c1afc001f04170007c14cc001f03d30007c1adc001f03c30007c0f14001f01030007c018c001f05570007c003c004b044b0012c1124004b04f10012c01d4004b037d0012c0064004b00250015c008c005704550015c12b4005704810015c0c9c0057024f0015c09dc04bd001381c38004e0c760013829c8004e07fa0013823a8004e08f6001382b28004e08260013826b8004e0b320013826a8004e0c4a001382648004e0d3e0013825b8004e0962001382548004e0b12001382518004e093a0013824b8004e0926001382468004e090a0013823f8004e08f2001382388004e08d6001382328004e08be0013822d8004e08b20013822b8004e08ba001382338004e08c6001382348004e08de0013823b8004e08fa001382418004e0916001382488004e092a0013824d8004e0942001382c38004e094e001382578004e096a0013835f8004e082e001383428004e080e001381e48004e0a6e0013829a8004e0a66001382af8004e07da001380158004e0ab6001381208004e047e0013822a8004e08c2001382888004e00260065808080196020a0065802280196009200658032801ae0976006b825c801ae0c7e006b8277801ae0b2a006b81df801ae07a6006b8023801ae0786006b803e801ae00ba006b8035801b6000a006d8001801b608a2006d8224801b6089a006d8229801b6089e044a8032c011400cb00010032c159400cb04130032c135c00cb05990032c135400cb06250032c132400cb06bf0032c105c00cb06850032c0f2400cb00290032c0e9c00cb06750032c190400cb03cf0032c103400cb04190032c163400cb03330032c0dcc00cb06050032c0f4c00cb05a90032c0f0c00cb03c50032c0a6406d500498299801260cda00498017801260896004981e7801260892004982c68012609da0049800280126077e0049802380172005303870014c14cc005300290024c18840093044b0024c011c009304490024c0efc0093066702ca4011608f60045831d8011608ae0045822e8011608c6004582348011608de0045829c8011607fa0045823a8011608ee0045823e801160906004582458011609220045824a801160aca004582098011609ae004582cc8011609aa004583128011609920045834f80116096e00458258801160952004582c48011609460045824f801160d7e0045820b801160d0a00458203801160a820045829f801160736004580728011601de0045824c801160832004581aa80a72005303870014c14e4005303fd0014c11d40053047b0014c1594005304130014c135c005305990014c1354005306250014c13240053069f0014c12dc005304b10014c12a4005305890014c128c0053049d0014c125c005304930014c1234005304850014c11fc005304790014c11c40053046b0014c11940053045f0014c1164005305630014c1584005305370014c14d4005306210014c01e4005300490014c0114005304bd0014c1134005304bf0014c113c005304c50014c114c005304c10014c01b408a1001383428004e080e0013831d8004e08ae0013822e8004e0a72001381fe8004e08ea0013823d8004e0aca001382098004e09ae001382cc8004e09aa001383128004e09920013834f8004e096e001382588004e0952001382c48004e09460013824e8004e092e001382498004e091a001382428004e08fe0013823c8004e08e2001382358004e08ce001381f68004e00560013811f8004e08c2001382888004e08ca0013822f8004e08b6001381208004e08aa001380008004e08c6001382348004e08de0013823b8004e08fa001382438004e0906001382458004e09220013824a8004e0936001382508004e0b0e001382538004e0966001382558004e0d7e0013820b8004e07920013835b8004e002600298356800a60b2a002982c6800a6073600298301800a60a2e00298028800a607a200298033800a60902002982f4800a6019600298208800a606f20029816a800a6064a033a8005c18ec001704570005c1174001705390005c0ff4001704750005c11ec001705650005c104c001704d70005c1664001704d50005c1894001704c90005c1a7c001704b70005c12c4001704a90005c1624001704a30005c1274001704970005c124c0017048d0005c12140017047f0005c11e4001704710005c11ac001704670005c118c001704690005c11bc001704770005c11f4001704830005c122c001704910005c12540017049b0005c1284001705870005c129c001704af0005c12d4001706850005c101c001703c90005c157c001701790005c05cc0017000b0014c00b4005306b70014c16540053058d0014c18fc005303cf0014c12e4005304bb0014c0194005306750014c00a4010704610041c01dc010703ed0041c08fc0055) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3fd0032c11d400cb047b0032c159400cb04130032c135c00cb05990032c135400cb06250032c132400cb069f0032c12dc00cb04b10032c12a400cb05890032c128c00cb049d0032c125c00cb04930032c123400cb04850032c11fc00cb04790032c11cc00cb046d0032c000400cb06af0032c009400cb06850032c101c00cb06bf0032c105c00cb003d0032c0fb400cb05190032c11c400cb046b0032c119c00cb046f0032c11dc00cb047d0032c120c00cb048b0032c124400cb04950032c126c00cb04a10032c161c00cb04a70032c12bc00cb04b50032c0f2400cb05630032c158400cb053d0032c157c00cb053f0032c165400cb058d0032c018400cb063f0032c0f4400cb04050032c12e400cb02ff0032c07f400cb04bb0032c08a400cb06490032c1a4c00cb02390032c0ab400cb02b30032c118400cb04030032c106400cb04fb0032c00ac00cb04c10032c131400cb04bf0032c12f400cb004d0032c068401a9002b8034800ae035200dc8012c18ec004b04570012c1174004b05390012c0ff4004b04750012c11ec004b05650012c104c004b04d70012c1664004b04d50012c1894004b04c90012c1a7c004b04b70012c12c4004b04a90012c1624004b04a30012c1274004b04970012c124c004b048d0012c1214004b047f0012c11e4004b04710012c11ac004b04670012c1a14004b04070012c0e5c004b05110012c184c004b023902304004e0c760013822b8004e08ba0013829c8004e07fa) (ReplayFast.packedGroup 0 0xcb063b0032c115c00cb045d0032c118c00cb04690032c14e400cb))))
def a15 : List (Nat × Nat) := [(5,0x161054024c100028), (7,0xdb82a0126080014008003e01d), (9,0x38415009304000a004001f), (18,0x38415009f0498240072028), (20,0x1b1423c0a8049817807c028010007c03200e), (21,0x13a05d01fc0b603e01e00ec06401d), (34,0x1780a804980fc05001f), (36,0x155838011804c024c07002000f806402200f), (50,0xdb04e826c0e1054024c05001e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b30012c034c004b06230012c007c04910019835f80066082e001981f6800660ab60019820a800660b06001982a0800660a76001981e0800660aa6001982a78006607160019834280066080e001981df8006607a6001981e18006601c20019805b80066000600198207800660016001982b28006608260019826b800660b320019826a800660c4a00198264800660d3e0019825b8006608f60019831d8006608ae0019822e8006608c6001982348006608de0019829c8006607fa0019823a8006608ee0019823e800660906001982458006609220019824a80066093600198250800660b0e0019825380066096600198299800660246001983528006602d600198293800660a4a001980a48006601be0019825680066071e001980f7800660c0a0019812480066006e001981d98188a002700030009c103c0027000b0009c11ec0027063b0009c115c0027045d0009c118c002704690009c11bc002705390009c0ff4002704750009c11dc0027047d0009c120c0027048b0009c1244002704950009c126c002704a10009c161c002704a70009c12bc002704b50009c1594002704130009c135c002705990009c1354002706250009c13240027069f0009c12dc002704b30009c12c4002704ab0009c1a14002703c90009c158c002705610009c157c002705950009c1634002706a30009c18fc002703cf0009c12e4002704bb0009c1a0c0027016b0009c05a40027013f0009c0514002704bd0009c1294002704bf0009c17b4002704c50009c12b4002701490260400160c760005829c8001607fa0005823a8001608f6000582b28001608260005826b800160b320005826a800160c4a00058264800160d3e0005825b80016096200058254800160b120005825180016093a0005824b8001609260005824680016090a0005823f8001608f2000582388001608d6000582328001608be0005822d8001608aa000581c38001607060005800180016001600058000800160d0a000581e4800160a7a0005829f80016070a0005812280016000a001381e28004e07a6001382c68004e0132001381e88004e0832001380fe8004e056605c08002c0e1c000b00030002c103c000b000b0002c0004000b06bf0002c105c000b05630002c1584000b053d0002c14fc000b00610002c155c000b02a70002c08ac000b059f0002c07f4000b03a70002c0c1c000b040d0002c1814000b01230002c099c000b01690002c1874000b0147020a4000e00020003831d8000e0a72000381fe8000e08ea0003823d8000e0aca000382098000e09ae000382cc8000e09aa000383128000e09920003834f8000e096e000382588000e0952000382c48000e09460003824e8000e092e000382498000e091a000382428000e08fe0003823c8000e08e2000382358000e08ca0003822f8000e08b60003822b8000e08ba000382318000e08d2000382398000e0d7e0003820b8000e0d0a000382038000e0ac60003829e8000e0a7e000380098000e08da000383578000e007a0003822a8000e07da0003828c8000e004a000383568000e021a000380878000e00ca000381e08000e07a60003834a8000e0b92000381e18000e078a000382ab8000e000a000382758000e0022000380348000e0982000382628000e00060019820c8006606e6001983028006606aa001981808006604d6036a8008c040c002306850008c101c002303ed0008c1464002305330008c01d400230011000cc0064009b044b0224400160c760005822b8001608ba0005829c8001607fa0005823a8001608f6000582b28001608260005826b800160b320005826a800160c4a00058264800160d3e0005825b80016096200058254800160b120005825180016093a0005824b8001609260005824680016090a0005823f8001608f2000582388001608d6000582338001608c20005811c800160aa206128001c004c000706850001c101c000706bf0001c105c0007063b0001c115c0007045d0001c118c000704690001c14e4000703fd0001c11d40007047b0001c1594000704130001c135c000705990001c1354000706250001c13240007069f0001c12dc000704b10001c12a4000705890001c128c0007049d0001c125c000704930001c1234000704850001c11fc000704790001c11cc0007046d0001c00f4000703ed0001c1464000704710001c11ac000704650001c117c0007045b0001c0004000706af0001c1154000700250001c1ab40007010d0001c043c000700650001c0f4c000703c50001c0404000701030001c11640007046f0001c11dc0007047d0001c120c0007048b0001c1244000704950001c126c000704a10001c161c000704a70001c12bc000704b50001c14cc0007055f0001c0e0c000704eb0001c0134000704bb0001c12e4000700030002c005c000b044b0002c1124000b00190002c001400af006f002bc147c00ad000382758000e07060003829b8000e0a6a000382998000e00ba0003802d8000e000a00038001801ae0a3e006b8224801ae089a006b833b801ae0896006b8227801ae08a604508026c1afc009b04170026c18ec009b04570026c1174009b04630026c11a4009b05390026c0ff4009b04750026c11ec009b05650026c104c009b04d70026c1664009b04d50026c1894009b04c90026c1a7c009b04b70026c12c4009b04a90026c1624009b04a30026c1274009b04970026c124c009b048d0026c1214009b047f0026c11e4009b04730026c004c009b046d0026c00f4009b03ed0026c13ac009b00010026c14fc009b053d0026c1a14009b04070026c1464009b04710026c11ac009b04650026c117c009b045b0026c1abc009b04550026c0094009b06ad0026c0434009b010f0026c0194009b05c90026c07f4009b040d0026c0efc009b03d30026c0f0c009b00e10026c0f14009b06950026c0714009b046f0026c11dc009b047d0026c121c009b05610026c19ec009b04bf0026c12f4009b004d0035c068400d7001f0035c16c400d704810035c185c0c89) (ReplayFast.packedGroup 3 0x198250800660b0e0019825380066095e0019825a800660956001982b1800660ac20019829e800660abe0019829f8006607460019809f80066028a001980a38006602820019825e80066094a0019825c8006609760019825f80066098a00198260800660032002581d3800960d06002582e28009603fa040c800cc1afc00330417000cc0fb40033055b000cc105400330583000cc15040033053b000cc0f0400330553000cc153c0033038b000cc1a5400330387000cc1a1400330407000cc0efc003303d3000cc0f0c003300e1000cc0f1400330003000cc103c00330001000cc14f400330533000cc14fc00330539000cc0064004b040d0012c07f4004b05c10012c1064004b01a90012c00dc004b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x19823c8006608e2001982358006608ca0019822f8006608b60019822a800660d0a00198203800660a220019835680066038a0019808780066021a0019800280066070e00198009800660006001982078006600020019822b8006608ba001982318006608d2001982378006608ee0019823e800660906001982458006609220019824a800660936) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1982cc8006609aa001983128006609920019834f80066096e00198258800660952001982c48006609460019824e80066092e0019824980066091a001982428006608fe) (ReplayFast.packedGroup 0 0x19831d800660a72001981fe8006608ea0019823d800660aca001982098006609ae))))))
def a16 : List (Nat × Nat) := [(1,0x1c20a80498200050020), (2,0xa804f824c120080014008003a019), (8,0x2820bb05402701260280100068028011), (9,0x6d815009304000a0040019), (12,0x15009f049824010005901e00a0040019)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17832f8005e0586001781608005e00820017807f8005e00ce001781ca8005e01960017831e8005e08220017819480cf2001f00030007c103c001f000b0007c1a14001f03c90007c003c002f0595000bc1634002f06a3000bc0f3c002f0157009d4004e07020013831d8004e08ae0013822e8004e0a72001381fe8004e08ea0013823d8004e0aca001382098004e09ae001382cc8004e09aa001383128004e09920013834f8004e096e001382588004e0952001382c48004e09460013824e8004e092e001382498004e091a001382428004e08fe0013823c8004e08e2001382358004e08ce001380028004e08c2001380018004e081e001380058004e0002001382318004e08d2001382378004e08ee0013823e8004e0906001382458004e09220013824a8004e0936001382508004e0b0e001382538004e0966001382558004e0d7e0013820b8004e0d0a001382038004e0792001381f68004e0ab60013805d8004e047a001381d28004e05f2001383048004e095a001383008004e079e001382068004e0b1a001380fd8004e0782001382d08004e0aa2001382528004e0c0e001380938059a000b00030002c103c000b000b0002c18ec000b05390002c0ff4000b04750002c11ec000b05650002c104c000b04d70002c1664000b04d50002c1894000b04c90002c1a7c000b04b70002c12c4000b04a90002c1624000b04a30002c1274000b04970002c124c000b048d0002c1214000b047f0002c11e4000b04710002c11ac000b04650002c117c000b045b0002c1164000b04570002c1174000b04630002c11a4000b04730002c11bc000b04770002c11f4000b04830002c122c000b04910002c1254000b049b0002c1284000b05870002c129c000b04af0002c12d4000b06bf0002c105c000b06850002c101c000b03c90002c158c000b05610002c157c000b03830002c1444000b00130002c0efc000b03d30002c0f0c000b03c50002c0384000b06b70002c155c000b01010002c0414000b0005000bc11b4002f0047000bc193c002f000f000bc1884002f0627000bc0fb4002f0049000bc1304002f0455000bc1314002f0019000bc02ec002f04ef000bc0e94002f04b9000bc05b4002f04bb000bc04fc002f04bf025e400160d0a000582038001600260005835b80016038a0005808580016020200058081800160d7e0005820b8001607a6000581e2800160aae000581e1800160a2a000581df8001601c20005805b80016078200058288800160006000582078001600020005823d800160c760005822b8001608ba000582318001608d200058237800160a72000581fe8001608ea0005823b8001608fa000582b28001608260005826b800160b320005826a800160c4a00058264800160d3e0005825b80016096200058254800160b120005825180016093a0005824b8001609260005824680016090e000582418001609160005824880016092a0005824d800160942000582c380016094e0005825780016096a000582b0800160a820005829e800160a660005829f80016070e0005834a80016000a001780fb8005e0b8a001781158005e074e001781198005e07da001782758005e009e0017825e8005e00320017800b8008e01a6002382258008e08920023801180096090200258127800960c0a0025814f80096076e00368011c158c0047055f0011c13d4004700230012c141c004b006f0012c1484004b014b0012c12e4004b04c10012c12ec004b04c5025f400660d0a00198203800660a22001981c18006607920019802d800660c5a005c8002c1afc000b04170002c0014003303ed000cc156c0033063b000cc14e4003303fd000cc11d40033047b000cc159400330413000cc135c00330599000cc135400330625000cc13240033069f000cc12dc003304b1000cc12a400330589000cc128c0033049d000cc125c00330493000cc123400330485000cc11fc00330479000cc11c40033046b000cc11940033045f000cc116c00330455000cc004c00330695000cc0e1c00330685000cc101c003303bf000cc0f4c003303c3000cc0384003303c5000cc0f0400330511000cc000c0033040f000cc002c00330001000cc0e4c00330457000cc117400330463000cc11a40033046f000cc11dc0033047d000cc121c00330483000cc122c00330491000cc12540033049b000cc128400330587000cc129c003304b3000cc12ac0033053d000cc14ec0033053f000cc1ab4003300ff000cc040400330107000cc069c003301c5000cc0064004b00250026c05a4009b016d0026c04b4009b01310026c048c009b01330026c0e94009b04ad0026c1294009b040d0026c1044009b021d0026c07bc009b01fd0026c0cc4009b03230026c0df4009b04810026c1704009b00c90026c1064009b004d002bc174c00af026f002bc0edc00af0357002bc0a1400af0289002bc092c00af0037002bc15ac00af019d002bc161400af0415002bc026c0bc9004d80098013607a6004d81e2801360786004d81e080136077e004d834280136080e004d8288801360706004d835f80136082e004d81c7801360532004d82e58013606ba004d8280801360a06004d82c18013600b6004d806981952004b06bf0012c105c004b03ed0012c156c004b063b0012c14e4004b03fd0012c11d4004b047b0012c1594004b04130012c135c004b05990012c1354004b06250012c1324004b069f0012c12dc004b04b10012c12a4004b05890012c128c004b049d0012c125c004b04930012c1234004b04850012c11fc004b04790012c11c4004b046b0012c1194004b045f0012c116c004b04550012c0e1c004b03d30012c0f14004b00030012c103c004b000b0012c0004004b04570012c1174004b04630012c11a4004b046f0012c11dc004b047d0012c121c004b06850012c101c004b053d0012c14fc004b03a70012c1714004b037f0012c07f4004b040d0012c048c004b06a50012c0554004b037d0012c1064004b003f0012c1814004b00c90012c093c0901) (ReplayFast.packedGroup 4 0x40f000bc002c002f0463000bc11a4002f046f000bc11dc002f047d000bc121c002f0483000bc122c002f0491000bc1254002f049b000bc1284002f0587000bc129c002f04af000bc12d4002f04b3000bc1a14002f0407000bc0f24002f0563000bc14f4002f053b000bc14fc002f058d000bc1a8c002f03cf000bc00bc002f0157000bc05ac002f0169000bc0e94002f03a3000bc0874002f0017000cc084c00330397000cc1554003300d1000cc1054003300c9000cc196c00330481000cc1314003301ef000cc13040033014902564005e0a7e0017835f8005e082e001780078005e07da001782ad8005e0a76001780018005e081e001783518005e0016001783428005e0792001782c68005e079e001780ab8005e02d6001781d28005e043a001781be8005e0c760017829c8005e07fa0017823a8005e08f6001782b28005e08260017826b8005e0b320017826a8005e0c4a001782648005e0d3e0017825b8005e0962001782548005e0b12001782518005e093a0017824b8005e0926001782468005e090a0017823f8005e08f2001782388005e08d6001782328005e08be0017822d8005e00260017822a8005e005e001780008005e07a20017822b8005e08ba001782318005e08d2001782378005e08ee0017823e8005e0906001782458005e09220017824a8005e0936001782508005e0b0e001782558005e094e001782598005e0b2a001780288005e0bd2001781e68005e008a001782038005e06f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x413000bc135c002f0599000bc1354002f0625000bc1324002f069f000bc12dc002f04b1000bc12a4002f0589000bc128c002f049d000bc125c002f0493000bc1234002f0485000bc11fc002f0479000bc11c4002f046b000bc1194002f045f000bc116c002f0013000bc1154002f0457000bc1174002f0467000bc0014002f0461000bc000c002f) (ReplayFast.packedGroup 1 0x2f06bf000bc105c002f000f000bc0fb4002f055b000bc0114002f063b000bc14e4002f03fd000bc11d4002f047b000bc1594002f))))
def a17 : List (Nat × Nat) := [(2,0x15009304000a0040019), (7,0x2a0126080014008003e01d), (9,0x54024c122080014008003e01c), (11,0x6d815009304000a004001f)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3bf0008c1434002300030008c103c002304630008c11a40023046f0008c11dc0023047d0008c121c002304830008c122c002304910008c12540023049b0008c1284002305870008c129c002304af0008c12d4002305630008c15040023053d0008c14ec0023038f0008c094c0023024f0008c1204002300c90008c0074002305cb0008c0e2c002305010008c140c0023054f0008c0044002f0585000bc160c002f0069000bc15ac002f0415000bc1304002f024b000bc1314002f0293000bc196c002f03b300d24004e070e0013829e8004e0a7e001380fb8004e046e022a8007c18ec001f04570007c1174001f05390007c0ff4001f04750007c11ec001f05650007c104c001f04d70007c1664001f04d50007c1894001f04c90007c1a7c001f04b70007c12c4001f04a90007c1624001f04a30007c1274001f04970007c124c001f048d0007c1214001f047f0007c11e4001f04710007c11ac001f04670007c0014001f04610007c000c001f040f0007c0004001f04650007c117c001f045b0007c118c001f04690007c11cc001f046f0007c11dc001f047d0007c121c001f04830007c122c001f04910007c1254001f049b0007c1284001f05870007c129c001f04b30007c1afc001f04170007c1a14001f04070007c14f4001f053b0007c14fc001f046d0007c003c002703ed0009c004c002f055b000bc1154002f0017000cc0efc003303c1000cc0f4c003306b7000cc16a40033050d000cc1544003303c3000cc0f14003300ff000cc041400330107000cc0434003301a7000cc071400330025000cc1204003300c9000cc00640037038f000dc0a640037001b0011c008c006f012d001bc04cc006f04ad001bc1044006f02f9001bc0c8c006f021d001bc0d74006f035f001bc0df4006f03b1001bc160c006f0371001bc010c006f0415001bc1064006f037b001bc18d4006f0213001bc0e8c0349001b831d8006e0a72001b81fe8006e08ea001b823d8006e0aca001b82098006e09ae001b82cc8006e09aa001b83128006e0992001b834f8006e096e001b82588006e0952001b82c48006e0946001b824e8006e092e001b82498006e091a001b82428006e08fe001b823c8006e08e2001b82358006e08ca001b822f8006e08b6001b822a8006e0d0a001b82038006e0192001b81e98006e0786001b828a8006e08ae001b822e8006e08c6001b82348006e08e6001b82368006e08b2001b82998006e0cda001b800d800de08960037801c800de08920037827a8172a0033047b000cc18ec00330457000cc117400330463000cc11a40033046f000cc14e4003303fd000cc11d400330477000cc11f400330565000cc104c003304d7000cc1664003304d5000cc1894003304c9000cc1a7c003304b7000cc12c4003304a9000cc1624003304a3000cc127400330497000cc124c0033048d000cc121c00330003000cc103c00330485000cc11fc00330479000cc11cc0033046d000cc1afc00330417000cc003c003303ed000cc156c00330017000cc1a1400330407000cc1adc0033010d000cc071400330025000cc120400330107000cc0414003300ff000cc0f4c003303c5000cc11c40033046b000cc119c00330005000cc1184003303c1000cc154400330001000cc16a4003303bf000cc011400330465000cc117c0033045b000cc004c00330455000cc120c0033048b000cc124400330495000cc126c003304a1000cc161c003304ab000cc15040033053f000cc18140033029f000cc0064006f0419001bc0edc006f001b001bc0564006f0131001bc04cc006f01bd001bc1294006f0411001bc0674006f0415001bc0dd40cb9002581e980096078a00258000800960b52002581e080096077e00258022800960d7e0025820b800960a820025829f80096049e0025830280096053e0025820c80096076e002580ac80096003e00258069806f200370533000dc18ec00370539000dc0ff400370475000dc11ec00370565000dc104c003704d7000dc1664003704d5000dc1894003704c9000dc1a7c003704b7000dc12c4003704a9000dc1624003704a3000dc127400370497000dc124c0037048d000dc12140037047f000dc11e400370471000dc11ac00370465000dc117c0037045b000dc115400370459000dc115c0037045d000dc118c00370469000dc11cc0037046d000dc19b40037044b000dc112400370685000dc101c003703d3000dc0f0c00370515000dc0f1400370045000dc1afc00370417000dc0324003704f5000dc006c004b05cb0012c00ec004b038f0012c0364004b05df0012c1814004b007b0012c05640831002381e98008e078a0023831d8008e0a72002381fe8008e08ea0023823d8008e0aca002382098008e09ae002382cc8008e09aa002383128008e09920023834f8008e096e002382588008e0952002382c48008e09460023824e8008e092e002382498008e091a002382428008e08fe0023823c8008e08e2002382358008e08ca0023822f8008e08b60023822a8008e0d7e0023820b8008e07da002382ad8008e00020023822b8008e08ba002382318008e08d2002382378008e08ee0023823e8008e090e002382418008e0916002382488008e092a0023824d8008e0942002382c38008e094e002382598008e0d0a002382038008e0a760023829f8008e0032002381278008e0902002380648008e007e002381be8008e00420023810e8008e05f204ac800cc0f4c003303c5000cc0004003305a9000cc0f04003303bf000cc18ec00330457000cc117400330463000cc11a400330539000cc0ff400330475000cc11ec00330565000cc104c003304d7000cc1664003304d5000cc1894003304c9000cc1a7c003304b7000cc12c4003304a9000cc1624003304a3000cc127400330497000cc124c0033048d000cc12140033047f000cc11e400330473000cc11b400330045000cc1afc00330417000cc15040033053f000cc18140033029f000cc1064003303b7000cc056400330037000cc034c0c41) (ReplayFast.packedGroup 4 0x47b000ac1594002b0413000ac135c002b0599000ac1354002b0625000ac1324002b069f000ac12dc002b04b1000ac12a4002b0589000ac128c002b049d000ac125c002b0493000ac1234002b0485000ac11fc002b0479000ac11c4002b046b000ac119c002b0461000ac0f04002b0551000ac1434002b0001000ac118c002b0469000ac11bc002b0477000ac11f4002b0483000ac122c002b0491000ac1254002b049b000ac1284002b0587000ac129c002b04af000ac12d4002b055f000ac0e44002b00c9000ac0074002b0017000ac172c002b00d9000ac01d4002b0071000ac13cc002b04b9000ac12ec002b0651000a4005e07da0017835f8005e082e001782a08005e0a76001781c58005e0a02001782818005e0a9e001780378005e0b060017820a8005e0c6a05c28008c18ec002304570008c1174002305390008c0ff4002304750008c11ec002305650008c104c002304d70008c1664002304d50008c1894002304c90008c1a7c002304b70008c12c4002304a90008c1624002304a30008c1274002304970008c124c0023048d0008c12140023047f0008c11e4002304710008c11ac002304670008c0014002304610008c003c002303c10008c1544002300010008c1a54002300130008c184c002302310008c0fb4002304650008c117c0023045b0008c1154002306bf0008c105c002303d30008c0f14002305570008c1a14002304070008c0f0c002305150008c1adc002301a70008c041c0023))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x417000ac0f4c002b03c5000ac155c002b0685000ac101c002b03bf000ac0f0c002b00e1000ac1454002b063b000ac115c002b045d000ac14e4002b03fd000ac11d4002b) (ReplayFast.packedGroup 0 0x2b03ed000ac1afc002b))))
def a18 : List (Nat × Nat) := [(7,0x15009e0498200050020), (8,0x6dc1560a80498200050020), (9,0x17c0af04f8264126091), (10,0x6dc2fc17809604702200be054027012607f03d018405a0280100078030011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b90007c12ec001f05650007c0004001f06850007c0f24001f058d0007c0f44001f04130007c135c001f05990007c1354001f06250007c1324001f069f0007c12dc001f04b10007c12ac001f04b30007c0144001f05e90007c0f3c001f03cd0007c000c001f03bd0007c12a4001f05890007c128c001f049d0007c125c001f04930007c1234001f04850007c11fc001f04790007c11c4001f046b0007c1194001f045f0007c1164001f04730007c121c001f06bf0007c105c001f04070007c075c001f01e10007c077c001f00970007c1064001f04110007c1054001f05830007c0014001f046d0007c1aec001f000b0007c1204001f05170007c003c002303950008c0044002b05f5000ac0c8c002b0317000ac18ac002b056b000ac100c002b0353000ac03ac002b050d000ac0d8c002b0365000ac1744002b00fb000ac088c002b0405000ac0414002b00b501f6400460c760011829c8004607fa0011823a8004608f6001182b28004608260011826b800460b320011826a800460c4a00118264800460d3e0011825b80046096200118254800460b120011825180046093a0011824b8004609260011824680046090a0011823f8004608f2001182388004608d6001182328004608be0011822d80046000200118001800460d0a001182038004603c20011820880046001e0011813d8004608aa001181ca8004608ae0011822e8004608c6001182348004608de0011823b8004608fa00118243800460d7e0011820b80046077a001182ca80046079a001182418004609160011824880046092a0011824d800460942001182c38004609560011825380046096600118028800460792001182c68004607a2001180058004609020011822c800460a66001183338004608920011822580046079e001182398004603ae0011820c80046000a00118236800460d76001180ef80046082a001182c1800460d460011804b800460752001182f4800460abe00118256800460aba001180108004605a60011831480046063a0011801f800460ad60011803f8004606860011803b8004606a200118304800460aaa02468007c000c001f06850007c101c001f01df0007c1054001f01e10007c1044001f05650007c14e4001f00010007c0f24001f058d0007c0f44001f04130007c135c001f05990007c1354001f06250007c1324001f069f0007c12dc001f04b10007c11ec001f063b0007c115c001f045d0007c118c001f04690007c11bc001f03fd0007c11d4001f04770007c11f4001f04830007c122c001f04910007c1254001f049b0007c1284001f05870007c12ac001f04a70007c12cc001f05950007c0144001f05e90007c0f34001f03bd0007c1afc001f04170007c14cc001f055f0007c1674001f063d0007c012c001f02c502ae4002e0aca000b829c8002e0bd2000b82998002e0abe000b81928002e04f2000b82ce8002e0676000b816981572000b053d0002c14fc000b03870002c07f4000b02b302e04000e00020003831d8000e0a72000381fe8000e08ea0003823d8000e0aca000382098000e09ae000382cc8000e09aa000383128000e09920003834f8000e096e000382588000e0952000382c48000e09460003824e8000e092e000382498000e091a000382428000e08fe0003823c8000e08e2000382358000e08ca0003822f8000e08b60003822b8000e08ba000382338000e08c6000382348000e08e6000382378000e08ee0003823e8000e0906000382458000e09220003824a8000e0936000382508000e0b0e000382538000e0966000382558000e0d7e0003820b8000e0d0a000382038000e0792000382b18000e0ac20003829e8000e0a760003829f8000e0016000380018001607120005801680016081e0005804380016011a0005804980016012a000582368001607da000582308001608aa000582ad800160442000580fb800160026000580f5800160452000582d48001605660005825680016074e00058183800160b2a000582c7800160bee000582d0812920007000b0001c18ec000704570001c1174000705390001c0ff4000704750001c11ec000705650001c104c000704d70001c1664000704d50001c1894000704c90001c1a7c000704b70001c12c4000704a90001c1624000704a30001c1274000704970001c124c0007048d0001c12140007047f0001c11e4000704710001c11ac000704670001c118c000704690001c11bc000704770001c11f4000704830001c122c000704910001c12540007049b0001c1284000705870001c129c000704af0001c12d4000706bf0001c105c000706850001c0f240007053b0001c157c0007053f0001c000c000b040f0002c0014001f04610007c003c00230011000ac1654002b058d000ac1a8c002b063f000ac0f3c002b04b9000ac12ec002b0683000ac04ec002b016b000ac0fb4002b03a5000ac156c002b0231010f40046001e001181c3800460c760011822b8004608ba0011829c8004607fa0011823a8004608f6001182b28004608260011826b800460b320011826a800460c4a00118264800460d3e0011825b80046096200118254800460b120011825180046093a0011824b8004609260011824680046090a0011823f8004608f2001182388004608d60011823380046000a0011823080046000600118207800460002001182328004608be0011822d8004608c6001182348004608de0011823b8004608fa00118243800460d7e0011820b800460d0a00118203800460a820011829e800460a7e001181e08004607a60011834a800460d6e001182a880046078a001180818004601fe0011808380046021a001180d380046038a001182ab8004600260011822a800460c26001181188004600220015830280056053e0015820c80056076e0015800a8005e09020017800b80066074e001980aa800660b8a001980fe81032002f0419000bc1a14002f0407000bc0efc002f03d3000bc0f0c002f00e1000bc0f14002f03c1000bc0004002f001f000bc034c0379) (ReplayFast.packedGroup 3 0x11823f8004608f2001182388004608d6001182328004608be0011822d8004608aa0011822b8004608ba001182318004608d2001182378004608ee0011823e80046090e00118240800460d7e0011820b800460646001181cf800460006001181de800460a6e00118299800460b060011818b8004606ca0011806b800460ad6001182bf8004607da0011816480046003a01f28007c14cc001f05950007c199c001f04490007c112c001f047b0007c18ec001f04570007c1174001f04630007c11a4001f046f0007c14e4001f03fd0007c11d4001f04770007c11f4001f04830007c122c001f04910007c1254001f049b0007c1284001f05870007c129c001f04af0007c12d4001f055f0007c18fc001f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x55f000ac1054002b01d3000ac1064002b02fd000ac0c54002b0313000ac0e8c002b021b0177400460c760011829c8004607fa0011823a8004608f6001182b28004608260011826b800460b320011826a800460c4a00118264800460d3e0011825b80046096200118254800460b120011825180046093a0011824b8004609260011824680046090a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf000ac103c002b0685000ac0f24002b058d000ac0f44002b02cf000ac1654002b05ed000ac1afc002b0417000ac0bd4002b0003000ac0ef4002b0407000ac1584002b) (ReplayFast.packedGroup 0 0x2b))))))
def a19 : List (Nat × Nat) := [(1,0x54024c100028), (2,0xff06782bc13e093), (5,0x2000fd078839019e0c505782b4126070), (7,0x1b6054024c0c2028), (8,0x7c83c41d20e406e034019a0ac054024c120028), (10,0x36c0f806682a0126028)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1782098005e09ae001782cc8005e09aa001783128005e09920017834f8005e096e001782588005e0952001782c48005e09460017824e8005e092e001782498005e091a001782438005e0d7e0017820b8005e0002001780018005e077a001782ca8005e079a001782418005e0916001782488005e092a0017824d8005e0942001782c38005e0956001782538005e0966001780288005e0d0a001781e48005e0b1a001781e88005e0822001780058005e0902001782428005e08fe0017823c8005e08e2001782358005e08ca0017822f8005e08b2001782998005e0cce001782248005e0896001781e78005e08e60017800a8005e0832001780028005e08da0017835d8005e0022001782568005e001e001782078005e005a0017822d8005e0a6e0017829d8005e0a7e001781ca8005e04f60017822a8005e023a001780108005e007e001780f88005e00fe0017803b8005e07da001782ad8005e05ee021c800ac003c002b040f000ac1a14002b03c9000ac1634002b03d1000ac1594002b0413000ac135c002b0599000ac1354002b0625000ac1324002b069f000ac12dc002b04b1000ac11ec002b063b000ac115c002b045d000ac118c002b0469000ac11bc002b0539000ac0ff4002b0475000ac11dc002b047d000ac120c002b048b000ac1244002b0495000ac126c002b04a1000ac161c002b04ab000ac129c002b04b3000ac1654002b0051000ac157c002b0533000ac0f34002b0011000ac1574002b02d1000ac12b4002b002d000ac0f3c002b0003000ac0ef4002b0001000ac12a4002b0589000ac128c002b049d000ac125c002b0493000ac1234002b0485000ac11fc002b0479000ac11c4002b046b000ac1194002b045f000ac116c002b0459000ac119c002b0487000ac1afc002b0417000ac101c002b00f1000ac0754002b01d3000ac1044002b0415000ac002c002b004b000ac160c002b02e7000ac0c74002b0481000ac0e54002b027b000ac0d3c002b0517000ac1154002b0397000ac1554002b00fb000ac0474002b0021000ac1184002b00ff000ac0404002b010d000ac043c002b003f000ac012400c9001182b2800460a7200118000800460d0a001181e4800460b1a001181e88004608260011826b800460b320011826a800460c4a00118264800460d3e0011825b8004609620011823d800460c760011822b8004608ba001182318004608d2001182378004607fa0011823a8004608ee0011823e800460906001182458004609220011824a80046093600118250800460b0e0011825580046094e00118259800460b2a00118028800460bd20011800180046077a0011835f80046082e001182038004600220015800a8005e0832001780ea8005e0b3a0410800ac0044002b0015000bc003c002f040f000bc1a14002f03c9000bc1634002f03d1000bc0b3c002f0595000bc17b4002f06bf000bc105c002f02f5000bc00b4002f0533000bc199c002f0449000bc112c002f047b000bc18ec002f0457000bc1174002f0463000bc11a4002f046f000bc14e4002f03fd000bc11d4002f0477000bc11f4002f0483000bc122c002f0491000bc1254002f049b000bc1284002f0587000bc129c002f04af000bc12d4002f055f000bc18fc002f04b9000bc12ec002f0565000bc0004002f0413000bc135c002f0599000bc1354002f0625000bc1324002f069f000bc12dc002f04b1000bc12ac002f04b3000bc0144002f05e9000bc0f3c002f03cd000bc000c002f03bd000bc12a4002f0589000bc128c002f049d000bc125c002f0493000bc1234002f0485000bc11fc002f0479000bc11c4002f046b000bc1194002f045f000bc1164002f0467000bc11cc002f0407000bc0eec002f02fd000bc0014002f0019000bc0c54002f046d000bc100c002f02eb000bc1aec002f0675000bc03ac002f0461000bc18c4002f0029000bc005c00370681000dc17ac0037007f000dc18f4003700cd034d400460d7e0011820b80046002a001182c180046001e00118207800460d0a001181e4800460b1a001181e880046059e0011817a800460a66001182ca800460cce001182248004608960011823d800460c760011822b8004608ba001182318004608d200118237800460a72001181fe8004608ea0011823b8004608fa001182418004609160011824880046092a0011824d800460942001182c380046094e0011825780046096a001182af800460c7e0011825c800460976001181e7800460006001181de800460002001182b28004608260011826b800460b320011826a800460c4a00118264800460d3e0011825b80046096200118254800460b120011825180046093a0011824b8004609260011824680046090a0011823f8004608f2001182388004608d6001182328004608be0011822c8004608ce0011823980046080e001181ca800460022001b82088006e03aa001b820c8006e05fa001b80028006e062a001b81898006e08da001b81758006e0d76001b833a8006e08c2001b800c8006e0d02001b82ad8006e0482001b82dc809fa00330001000cc1a14003303c9000cc15040033053d000cc0abc00330553000cc0d140033062b000cc092c05250017820c8005e0d7e0017820b8005e0b06001780018005e077a001780008005e0d0a001782038005e069a001781a58005e0cca001781b48005e0ab60017815781a02002300150008c003c0023040f0008c1a14002303c90008c1634002303d10008c0b3c002306bf0008c105c002302f50008c1594002305390008c0004002304130008c135c002305990008c1354002306250008c13240023069f0008c12dc002304b10008c11ec0023063b0008c115c0023045d0008c118c002304690008c11bc002303fd0008c11d4002304770008c11f4002304830008c122c002304910008c12540023049b0008c1284002305870008c12ac002304a70008c12cc002305950008c0144002305e90008c0f34002300030008c0ef4002303af0008c002c002305f50008c09ec0021) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xf82468003e090a000f823f8003e08f2000f82398003e08de000f823b8003e08fa000f82418003e0916000f82488003e092a000f824d8003e0942000f82c38003e094e000f82598003e0956000f835f8003e082e000f83428003e080e000f81e48003e0a66000f82af8003e0b2a000f82c68003e079a000f80288003e07a2000f800780046081e00118016800460022001582ae8005605a20015800a8005e08320017817e8005e000a001782368005e002e001980668006603ba0019820a8006605ce0019800c8006e062a001b82018006e05ee001b80758006e0a1a001b81f68006e0a32001b803b8006e020a00fa800bc003c002f040f000bc1a14002f03c9000bc1634002f03d1000bc1594002f0413000bc135c002f0599000bc1354002f0625000bc1324002f069f000bc12dc002f04b1000bc11ec002f063b000bc115c002f045d000bc118c002f0469000bc11bc002f0539000bc0ff4002f0475000bc11dc002f047d000bc120c002f048b000bc1244002f0495000bc126c002f04a1000bc161c002f04ab000bc129c002f04b3000bc1654002f0051000bc157c002f0533000bc0f34002f0011000bc1574002f02d1000bc0004002f05e9000bc000c002f03bd000bc1afc002f0417000bc1044002f0017000dc18f40037033b000dc0c640037031f02b54005e08f60017831d8005e08ae0017822e8005e08c6001782348005e08de0017829c8005e07fa0017823a8005e08ee0017823e8005e0aca) (ReplayFast.packedGroup 2 0xf80018003e077a000f80008003e0c76000f822b8003e08ba000f82318003e08d2000f829c8003e07fa000f823a8003e08f6000f82b28003e0826000f826b8003e0b32000f826a8003e0c4a000f82648003e0d3e000f825b8003e0962000f82548003e0b12000f82518003e093a000f824b8003e0926))))
def a20 : List (Nat × Nat) := [(7,0xdb02a0126028)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x4210003c1104000f03df0003c0fac000f04390003c001c002300c70008c0244002300210008c00ec0023005f0008c0284002300590008c033c013d000f829a8003e0a6e000f81bf8003e0006000f81008003e0616000f81d18003e0742000f81e98003e0786000f80008003e077e000f82878003e0ac2000f829e8003e0a76000f82af8003e05e2000f832f8003e0706000f82eb8003e0baa000f810c8003e0712000f800780046085a00118210800460866001181ef8004607ea0011828a8004601c2001180628004600120011800e8004601f60011807f800ea001f00030007c197c001f053d0007c0e8c001f05610007c0c2c001f055f0007c0bc4001f053b0007c0e0c001f02190007c0e24001f05350007c14dc001f037f0007c0804001f05d50007c0e94001f03a10007c18dc001f000d0007c109c001f015f0007c05bc001f01c702db4000e0616000381d18000e0ac2000382af8000e05c60003800180bc2001b06370006c0dfc001b030b0006c0e84001b03d30006c0f0c001b00010006c0efc001b050f0006c1454001b01d70006c1074001b00c50006c0034001f02e30007c0bb4001f02d90007c0f64001f03e50007c10d4001f00070007c023c001f00210007c16ac001f00ff0020400360002000d80628003607a6000d81e1800360a2a000d81bf800360616000d81d1800360742000d81df800360a1e000d82b0800360a7a000d829b800360a6a000d829d800360abe000d82178003605e2000d81c1800360006000d81ec800360402000d832f800360012000d82eb800360432000d81f8800360712000d800e800360b56000d807f80102000703830001c0e94000705630001c14f40007055f0001c0b74000702090001c081c000705cd017d400060a820001829d800060a660001829c800060d0a0001835f80006080e0001820b8000600020003800180036077a000d8007800360782000d81e980036078a000d82ab800360022000d820880036002a000d820c8003603ae000d80e980036081e000d820a800360b06000d82a9800360a9e000d81c580036001a001b81248006e0636001b81908006e0032001b81a78006e0b66001b813a8006e061603368006c0044001b04110006c003c001b03d30006c0f14001b00010006c16a4001b00030006c0e44001b02790006c093c0019001982c18006606360019819080066069e001981a080066061605b2800bc155c002f0565000bc1504002f053f000bc14e4002f029f000bc0d8c002f0253000bc15c40ad5001581e980056078a001582ab800560b52001581e0800560aca0015829c8005607760015830280056065e001581aa8005604a6001581b6800560692001582b5800560b0a0015819080d8a002306bf0008c105c0023000f0008c0f4c002303c50008c155c002300010008c16a4002303c10008c000c002303bd0008c1a14002304070008c0754002301dd0008c1064002304150008c1814002303550008c1874002303450008c09a406d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4210008c1114002300110011c10b4004700c50011c0b6c004702df0011c0b94004705dd0011c10e4004704330011c0f7c004703f50011c00840047017d0011c00240047008b0011c0274004700a1001d4007e077a001f81dc8007e0b66001f81d28007e07a6001f81e18007e077e001f831b8007e001e001f816d8007e05ca001f81858007e0bba001f81868007e0bfa001f82fc8007e003a001f828a8007e03a6001f81fd8007e07ce001f821d8007e07b6001f81f98007e005e001f80428007e00c6067e800ec18dc003b03d3000ec0f0c003b03bf000ec106c003b0425000ec0f5c003b03ef000ec0f8c003b0423000ec0fe4003b0081000ec13ac003b0027000ec011c003b015d02f14006e0a8e001b82a58006e0b4602ba8008c151c0023054b0008c0ef4002304450008c1104002301df0008c0aec0859000f800780046084e001180e9810f2001f01d70007c07440851000381d28000e0ade000381de8000e0ae2000381d78000e066e000381d08000e067e000381988000e065e000381d68000e0a86000381c58000e0a9a000382a38000e0a96000382d48000e0726000381e08000e077e000381da8000e0d7a000381a78000e0766000381448000e0746000381858000e04e6000380018003e001e001181768004605b200118003800460c6e00118006800460576001182138004607ae001181f18004602be00118048800460b6e001180e3805ba000f00010003c0efc000f050f0003c0f04000f) (ReplayFast.packedGroup 3 0x1181d080046077a00118223800460842001182168004603b2001180ed800460b220011806280046088a0011822080046069e0011816d8004605be001181728004605d60011821c800460866001181ef8004607d6001180108004602fe0011800480046011e00118054800460162003a8001c0ef4000703d30001c16a40007001b0001c15bc000705710001c0ebc000703370001c0e840007033f0001c0cc40007032f0001c150c0007038b0001c1534000705470001c0f0c000700010001c0efc0007050f0001c0f04000705670001c1594000705610001c15040007053d0001c0ee4000700170001c16cc000703b70001c0a64000700030008c162c002302930008c0e340023026d0008c007c0023))))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2380f88008e070a021c8004c18dc001303a10004c0f4c001303c30004c0efc0013050f0004c0ef4001305150004c075c001301d30004c073c0013043f0004c110c0013041f0004c0b6c001302df0004c0b940013034f0004c0314001304370004c10c4001303dd0004c0bac001300210004c0024004703e90011c023c004700fb0011c03fc0075) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2180e580086039a002182d680086084e002181a78008605b6002181728008606160021817580086061200218187800860846002181eb800860b3e002180108008e003a) (ReplayFast.packedGroup 0 0x860856))))))
def a21 : List (Nat × Nat) := [(0,0x2a0126028), (1,0x6dc1fa0f107282ec1600af0540294126081), (3,0x1b707f03801980ac054026012609003f01600a0024), (4,0x36e0fc07a03c41d00d106002e015809304081fc082029), (6,0x6dc1f20f106e83641a20ce05c02b015009304782040fe041), (7,0x1f00e0060024c10207f), (8,0x7381fc0fc07a03c41d00d106002e015809304081f8052024), (10,0xdb84001fe0fd07882bc12607c), (11,0x4001fa0fa07a039817c0bb057829412607c), (12,0x8003f41f20f107703941c20bb05c01f00f0070), (13,0x37610006082f81600a5), (14,0xdb83381980c0056027813809804982400fe040), (15,0x1b707e83e01e80f1076034419c0c005f02ec1700ac049823810207f), (16,0xdb84001f80f407883a01a20ce06002f81780b8056026812c094049822810c08404081fc08002d)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s22 := by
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
  exact h22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 36, outRef (0+i.val)/2<869 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<36) : outRef i/2<869 ∧ newAt (outRef i/2)=i := by
  have h := routePg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<36 → wantedMask (newAt (0+i.val))=get4 s22 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<36 → wantedMask (newAt (64+i.val))=get4 s22 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<36 → wantedMask (newAt (128+i.val))=get4 s22 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<36 → wantedMask (newAt (192+i.val))=get4 s22 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<36 → wantedMask (newAt (256+i.val))=get4 s22 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<36 → wantedMask (newAt (320+i.val))=get4 s22 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<36 → wantedMask (newAt (384+i.val))=get4 s22 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<36 → wantedMask (newAt (448+i.val))=get4 s22 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<36 → wantedMask (newAt (512+i.val))=get4 s22 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<36 → wantedMask (newAt (576+i.val))=get4 s22 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<36 → wantedMask (newAt (640+i.val))=get4 s22 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<36 → wantedMask (newAt (704+i.val))=get4 s22 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<36 → wantedMask (newAt (768+i.val))=get4 s22 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 37, newAt (832+i.val)<36 → wantedMask (newAt (832+i.val))=get4 s22 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<869) : newAt i<36 → wantedMask (newAt i)=get4 s22 i := by
  by_cases he0_7 : i<448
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
    · by_cases he3_5 : i<320
      · by_cases he3_4 : i<256
        · have h := newPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · have h := newPg4 ⟨i-256,by omega⟩
          rw [show 256+(i-256)=i by omega] at h
          exact h
      · by_cases he5_6 : i<384
        · have h := newPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := newPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
  · by_cases he7_10 : i<640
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
        · have h := newPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h

end C6NextFresh
open Replay ReplayFast C6NextFresh
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
