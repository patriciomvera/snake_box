import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x444a4e0fb06ac5cc971b5bf824a096024e093057e5c696fd07a01ec08982291c041c41c141c11c0c702070013013e81320348582043010b042457415cc1080490125077412e04a415a0a5410306e828203f41b3000421a02241ac06a41a8058016c058415c021808102000f803cc0f2 else 0x31f88e623c4c7c5de07132978588161c3210ff84012be83fb1010afc0ff0be20ffcaf75dd975f5d0d7355c04c7b099426b099c266294d7425cd17002f941fd27ec2050804b33063418e0738b3b2cdc1cb2cd41ca2cd171c5bfc9f504fc1410508a4d03581152960114044ca510448a4f) else (if page < 3 then 0x44b4bf42fcd15e2ac4b092c20b0f3e24b0b44a8b073e20b0d3e1d13b22708fd23fc8fa24048fb1e9881020486491b0c6c13e0437f10304111028f795e1d7495c8d70709c0f283e74f9b07541d43e7817a05e41783be0ef73bc8ef13bc011a3c88f2102c00af3c280aa3bf0efa23a88ed else (if page < 4 then 0x3874e1c43390cd5fa51f436ecdbc3804e0342f0e003808e0442f91635ff178a5dfd7675c9970a4264d7f35e8d794748d12344cd61358d0943581093359109645057d35e2577e5d9974b5cf57255c2504b3280c99327cc9c3268c893219033321d0353220c8e40d8c8a32311722e40bf5 else 0x53712aa4a9d2a6283093524e49384e606fa4b6d2d515ad29f506929a14a53a20f283cb4b1534c4cd92fe06541504b712cf4b292854a0d2825ffce7746a11a946a91eb60098015ff97a05e317815da574e5ca170c435ce3d38e4e3738d98005ff578b5e017685d3573f5c9d70b3884e1e))) else (if page < 7 then (if page < 6 then 0x406504240e104558b0fdc4d4134e4d355d74c7d61258452b057bd5e53c44f173aaceb63ac14ae52c94543784dea3798de4378ce0d54a941234ecd463500d3c34f9560328d3b74eb150e4ead3b054dd3af54215072f40bdb2f54bd22f4d4e22cb0b292cad31d54853192bccaee2bc0aef else 0x48556c147c959b56755a059dd59c567d5a159e56af47a11e747911e55b091cc55e9580599157f598d6665a851c4469519e46851a0559d5695a8d53f54f963254f56304561148450d1444515516546d51458355195a6d136436d63958ed62858a909c51394524ee53bd58895f94d7501f) else (if page < 8 then 0xc543030bbc3a80b055c93bbd24148d921d47d51ec47511ca46c118345d9164455514243a10d242b90973fc8fa83e28cdb331cbf62d20b10298ca2327c89591c606c916544140ac823f075c181048123c48dd5c2570d5c557115c65ae95c75aed22e48b522c5a256b85b0d2194861217 else (if page < 9 then 0x1ef079d1e447841dd87661d5c7451f087361c8c67319b466c193463a18b061e183c60017b067517605c516ad10213910ff138d0fb13850f11380f4e1318e7f12f4dc312d0d1a313449d2ec049012088b111c87c1118867411443a70e903a20e843a00e0c3740da035a0d2833b0ca43aa else 0x3110c253064c0d2ff4baf2eb8bad2eacbaa2e18b7a2db4b5f2d3cad42b4cad02b38acd2ab8aa42a64a8b29f4a6d440c9dd44009dc43f09db43c89da3d3c9c43a089bb37109b226a0c4e266cbb1263897f22c08af22b48b422a889e222887f2194855210c83322cc8211f007bf1ef87bd)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x14d809814bc4a4116044511101c506b81a704340f703d008706f010702200706189859615585043f90fa43e50f643d50f443c10ef43b50eb3d34f4c3d2cf4a3d24e7e39f4e7c3a0ce7b39e8e593708dc13700dc536fcdbe3680d923464d18345cd1533d8ceb3380c4c312cc48313cc45 else 0x4c5d28b420d131420913047211ba46d51b42d10b473e9cb45457ca62298113c287cf0e3c349e82789162278513d44b0fa442e0594164d08f3c24f0813b04dd424107d41e418f06440682028bea20148081afcb041ae8d521aecb0114f8a2214dcd8d14e4a1d33540a328549a22614974) else (if page < 13 then 0x2f7c8ab22b8c432b3cc9d2b2cad2311cc4a07981fe28b4e3535ecab046752423250b1245a16c0541150257d169c531d4d75a7546c57cd3ca4fcd3f2598165559455a654e959854e55974fe94eb539d571539556f55ad4e449bd4de53354cc53253e94f4d3cd4aad2a04a252874a113db else (if page < 14 then 0x606d81a606580f603980a6019805600c03b47ccd5738cc4f93dbcde73868c95386406c16400be0278bda3204d5c09852be53193c91b9112004844274ae4d3a4f88cc637813f5377d62f3a8caf2151480724901bd4b201354b491a414051572f515fc4fecc7503443d4038066919b8671 else 0x449512442cd07741d90750acc4421104443469d15b45680430650f713dc0f7347691ea46c91b146cceba39d559437b9572352d2344871863618585f61618566149851613584b6129848611d84661158436109841610183e60f583c60ed83560d183301b80dd60ad82760998256091820))) else (if page < 17 then (if page < 16 then 0x3e2d0564155054414cf903c74f1c3850e133890e233324d823604ca942850a0291ca0e28350d4434d0de4374d4831ccc722f74bdc2bd4af424e916645f517c3ae0eb737b0deb205881525c897125c096f15bc52a47151c643a50af4451116419d08942307f31fc86a409ed11e44dd139 else 0xcc52493534d7535d005827cd46d4e9841b10a001e25b896d25ac96a25a4968259c96625949632588961257895b007044010fc43e10ec43810d8439107c422109803500d003100b802d00ac02600940222c74b242c9ca3e28d8a3d28c0a401bd455b1454514144819a06700e73e34f8c) else (if page < 18 then 0x27644df19acea218e04e2095cc0807c88e00284093005409d00609fa51081d90d8c1f907dc1f607714c0530c1d807d53c42425355140c0591b406cf32eccb637ed4bf536858409b03a937f13c349e424400f08f932140450120933050c049531555a492d292543124c4ad0afe0169031 else (if page < 19 then 0x6288e1237050c31180bf28aca2923c8ea004b08f337c0c9223a0336001cbd90f4c2682894bac1ff4c7a2ea0be12d78acc2c28af82e98bd817ec09c090c091142898d2e940132e44ba728a10ee289c6dc0e948f448805411af0e8018e4ea1351c26d2ea46cd345120c00e44de19a8581 else 0x61988df)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0x3e2014c040815b041a00dc04c802304aa00fc02d811d04ee073c07e8155000600040428059002a001c022801d001607dc10d801300620a140358061038e017c008804f005a0014010801b0452054c051807903a6025c0238041014e06e40fd8121009609ec00b8049019e009c01980fb024a01a400c8025 else 0xec13981bd00ba084c047803500c604bc061801f014a02fc01c814f005609a4041826b001a062c01e80290086003c033800902d200bc11d822d)
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x17c05f017c014017c05f017c05f017c05f0084002011405f015c020007805b00d402c017c05f00f805f007005f002c0080044029011c01000d8049017805100e80580014023010801b013c048001800000e001901500280060001002402b009001d011804b009c04400a801a00bc02e else 0x17c031001005f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f001c05f017c05f017c05f015405f014805f017c05f017c05f017c05f017c05f017c05f003c053005405f017c05f017c039004805f017c05f016405f017c05f017c02d013403d) else (if page < 3 then 0x17c05f017c05f017c05f017c05f017c05f017c043017c05f017c05f017c05f00f005f017c030005805f014005f017c05f017c05f017c05f017c05f017c05f017c05f017c05f015805f017c05f017c003017c00c017c034017c05f017c05f017c05f017c05f017c05f017c05f017c05f else (if page < 4 then 0x17c05f003405f009805f017c03f017c05f017c05f017c05f017c05f017c05f017c05f017c05f004c05f00c805f017c05f007c05f017c05f017c05c017c00e017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f012805f017c05f017c05f else 0x17c05f002805f00cc05f017405f017c05f013004e017c05f017c05f017c05f017c05f017c037017c05f017c05f017c05f017c05f017c05f017c05f010405f017c05f017c05f017c040017c017017c05f017c05f017c05f009405f017c05f016805f017c03b017c05f017c05f017c05f))) else (if page < 7 then (if page < 6 then 0x17c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c022017c05f else 0x17c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f) else (if page < 8 then 0x17c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f else (if page < 9 then 0x17c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f else 0x17c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x17c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f else 0x17c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f) else (if page < 13 then 0x17c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f else (if page < 14 then 0x17c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f else 0x17c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f))) else (if page < 17 then (if page < 16 then 0x17c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f else 0x17c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f) else (if page < 18 then 0x17c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f else (if page < 19 then 0x17c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f017c05f else 0x17c05f)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0xbc052027003ee02f014809e100f80740230807c03a0198f84763e1198f84463c09e02f008003e01a00b003a3c09e02f00f804001f00d003a3c09e02f00f804001f00b003a3c09e02f00f803e01a00b003bf010807c02f1d08cc742231c04e017007801d00d00500191c04e017007802000e80500190807402a00dba01d00d8036100f80740376c03e01b005db01d8074037d807403600bb601f00e806fb00f8074037f00e806c0171804c00e004001900b00500111804c016007002000c80580291804c016007002000c80500111604b015806c01800b804800d5c06e01f00bd700f805c00fb807c02e007dc032017003d700f806402fb807c032017f806402e00788024006002000880380180088802400a002000880380180088802400a0030010004401c00c8802400a0030010004401c0088802400a00300100044018008a20110078026780bc03e00f9e02f007801e780bc01e00b9e02f008803ef008803c00f7804401e00bb403a00d002da01d0088037a0110068016d00e80340176804401a00be804401a00bc4052011004c9014806401324052011004d20190088026480a40120059201100480169008802400b24052009003c9008802400f48044012007,0xe140de70dba0d8d0d600d4a0d340d1e0cba0c560bf20b8e0b610b4b0b350ad10a6d0a400a1209e509b70989095c092e090108d50871080d07a90745071706e906bc068f06610634060805a4054004dc0478041403e603b8038a035c032e030102d402a7027a024e022101f401c8019b016d013f011200e400b60089005b002d0000) else (0x1fc07e037017fe037017807ff80fc07601ffc076037017cec25b7607b01d806edc0ee037013db80dc04e017ee037013805e600b0038010006202e0140043880c4052011e20310168047880c405a029c405a029008f101880bc023c406202f014e202f0148047880c405e02dc405e02d008e202f01680a65e12d9784a65e11f9784765e111e206f01880be5c0ae03700c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003a5c0ae03700f805e02a013003bf01780ac04f2d08fcb423b2d088f103680c405b2c05600f006002d01500900192c05601b007803001680a80492c05601b007803001680a80192c05601b00780300168090019880bc05a02b9502a80d403a01600ac04400a9502a80d403a01700ac04400ad602f015802f580ec05e02bd603b01680afb01680ac017ac05e02d015de02d015802fb01780b40572908cca42232805401a007003001480980492805401a006002901300900112805401a007002901300900112805401a00700300148090011880bc0520279302980cc036014009c044006ce02f013801f380dc05e027dc05e027003e7014809c00f9c06e029013ee029013801f380bc052027,0xdcd0d9f0d720d440d170d010cd20ca30c740c460be20bb40b860b580b2b0afd0acf0aa20a740a470a1a0a0409ee09d809c209ac097e091a08b6085207ee07c107ab0795077f075106ed0689062505c10594053004cc049e04700442041503e703ba038d0377036102fd0299023501d101a40140011200e400b70089005b002e0000)) else (if page < 3 then (0xfa0710368197e81b40d602de206d03580b7e81c40da06bb403a00f00690330190090028f206902480a7881a4092029f207103480a7c81c40d2049e206903280a7c81c40d2065d206702480a7c81a40ce049e206903380a7881a40ce049f2071034819ebc0de030017c0b4056027007bf817c09e01ffe05f02b807ef815c09e01ffe05f02d807ef816c09e01fae03700c005d02d015009801cfa05d02a8077e81740b601dac03600c005902b0150090018f20590248066c815c092019f205902b8126a00d003801800a204c024004388144092011e205102780468813c092011e205102781269e12fa7847e9e119a784469c06e02f014009e04a023003b3c09e04b023e7814409e04bbe051027812f5813c09600bb604f025802f5816c09e04bd20490228026c812408a009a2049022802748144092045b205102481174812408e045b204902381168812408e0459e049023801f3813c092047ae04f024811f140ca045002e2815408a005c5032815408b8a0490228017140ca049022e28154092045fe03f017807ff80fc06e01f,0xc6c0c3e0c100be20bb40b500b220af40ac60a980a6a0a3c0a0e09e009b20984095608f208c408960868083a080c07a8077a074c06e806ba068c065e05fa05cc059e05700542052c0516050004ea04860457042803fa03cc039e03700342031402e602b8028a025c022e020001d201a401760147011800e900ba008b005c002e0000) else (if page < 4 then (0x2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f2040fa06d02efd03d81b40bb7b0aec081fc0fa07bbd03e80f807b03901a80b403abd03e80fc07b03901a80b403afe07b02d80eff81ec0d603bfe07b035816fe81ec0b603bfa07b03580eff81f40f603bfe07d03d816ff81f40f606bbc85c6f212fbc84b6f2129bc8466f2111bc03e010007903b01d00d0058bc03e010007903b01d00d0038bc03e010007903b01a00b0038bc03e010007903a01a00b00388103f81e40ef7607b01e00ee072033015806d7607b01f80ee072033015806dfc0ee05701bff03b819c06ffc0ee06702bf903b815c06fe40ee06702bff03c81dc06ffc0f207702bff03c81dc0cf710a7dc425f71096dc42537108fdc423b7108cdc42237007802000e206e03601a00a17007802000e206e03601a00617007801c40dc06c03401400617007802000e206e03601400617007802000e206e03401400617007802000e206c0340140061fc0de04f017ef033813c05ffc0de067027ef035813c05ffc0de06b027f1037813c05ffc0e206f017ff03881bc09fc40de067017f103781ac05f0207d03881b6d80ec03801b40d406402600b3e81c40da02d,0xdb20d4e0cea0cbb0c8d0c770c480be40b800b520b240af60ac80a9a0a6c0a3e0a1009fa09e409ce09b809a2098c092808c4086007fc07cd0769070506d706a9067b064d061f05f105c30595057f05690553053d0527051104fb04e50481041d03b9035502f1028d025f0231020301d501a70179014b011d00ef00c10092002e0000) else (0x1d20a905382979c16e0a7043f382a414e087b7054829c10fc80ac054029414408401270028413c09c04c0240041c00c0050827813809801070030014209e04e0240041820a104c82476813c09c04d824811401ad905082641134209904a82275813c09804b824810c016d705b825c10fae0b704c825edc132097043ea02701300950490210029820b10508247401400910470230110010d0058024411c08c04400428412208f044f6833415a08dcd056824411b9a091046822f2815409a047023011600ac80540260112086042002324152099044e482a4122089a904c824411352099044821f24122089043d48244112087c085df0010004081f00f00700300102040fa079038c081fc0f20718103f81f40e30207f03e81e6fe17dbf85e6fe171bf84eefe12fbf84b6fe129bf847efe119bf8446fc0fe04001fc0f4076037017afc0fe04001fc0f407603700fafc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafa179be85c6fa12fbe84b6fa129be847efa11dbe8466fa111be03f010007d03d01d00d803cbe03f010007d03d01d00b803c,0xd210cf20cc30c940c650c0f0bb90b630b0d0ade0a880a590a2a09d409a50976094708f108c2086c081607e707b80789075a070406ae067f0650062105f205c30594057e051a04eb04bc048d045e04480432041c040603f003da03c403ae03980382031e02ba025601f2018e01780162014c01360120010a00f400de00c800640000)))) else (if page < 7 then (if page < 6 then (0x77034019e0ca063023809dbe0cf063813f3c19608f027ef833c19604ffd076837419bd80dc068033419408c02676833418a08dd1066831411b9a0cb0628237b419a0cb062e7833419608beb0678334197b60cf066832f9c19e0c7043f3835c19e0c7e7067832418f9a0c504281175419a0c5022e082f81780b805802800810006082f81780b80580102000c105f02f01700a00204041820b1050c041820bd050fd02f81780bb05902a81357c0bc05d82c815409a01d7d02f81780bb05902a8075f40be05e02ec16409a01d7d02f81780bb0550268075f40be05d82c815409a01d7d82ec15603bfb05d82cc157ec0be05c02dc1640a604b5f02e016e0b2053025806dec0be05c02dc1640a601b7b02f81700b7059025806dec0b805b82c814c09601b7b02f81700b7053025806d010788304163e00b105702b0150090018788304162091f105882a4123e20c105882a7041620a9048f882c415a091f106082c415b820b10568247c41620ad054e082c415a0a9bc05802b41540a404600b3b01780b005682a814802cec05e02c015a0aa04600b3b01780ad055029011802cec05e02c015a0a404600b3b415a0ab052f502e815c0ac0558288055d40ae05602ac14408a0157502e815c0ab0510228055d60bb055822fac1760ad055dd82b415608be805c02c01520a605200a3a01700a90530290110028e805c02c01520a604400a3a01700b00548290110028,0x105710010fd20fa30f740f450eef0ec00e910e620e330e040dd50da60d770d480d190cea0cbb0c650c0e0bb70b870b570b010aab0a5509ff09a90953092408f5089f084907f3079d074706f106c1066b063c060d05de05af05800551052204f304c4046e041803c2036c031602e70291023b01e501b601870158010200ac00560000) else (0x1fa0fa07a03b01b80bc03e4041fa0fb07aff03f01f60f207503680f5f60eb06d82effc1f60db05dff83ec1d60bbff07d83ac1b7fa0fb06d82eff41f60eb05dff83f41f60bbff07e83ec1b7fe0fd07d83ae000f907b03d01d00b803c4001f20f607a0360170078f907b03d01d00d805c01e2000f907a03a01b00b803c4041fe0f907bfc03dc1e40e606b02d80edee0e706b82dffc1ee0e705bff83dc1ce0d7f907b839c16ff20f7073835ffc1f20f706bff83e41ee0e7fc07c03d41e40e406a01d2000f107703b01d00d00387883b81d80e806802c00e10007883b81d80d005801c2000f107703a01a00b00384041e20e9058c041e20ed058c041e20ed074fe83b419a0adf1076833415bfa0f10768337b41d60cd056f883b41d60cdfa07703b01d60ca05501abe01e00e90730390190068f007483981c80c805401a3e01d20e60720320150068f807803a41c80c805401a3e41d20c9054fc83c41d20a9e90738324153f20e90738327c41d20e7054fc83c41d20e7f607703a01ce0c6053019bf81c00df06d035813c05eff06f835c19ffe0df06d833ff41ba0d5066fe83741b60cdf807003641a80c804c0163e41b20c904cfc83641ae099d10668324123a20cf0668247c41a20cf066e8833c19a0c9ee06f034019e0ca063023bb81bc0d0067832818c04e,0xf250ecf0e9f0e490e1a0deb0dbc0d8d0d5e0d2f0d000cd10ca20c4b0bf40b9e0b470b170ac10a920a630a340a0509d609a70978092208cb0875081e07c7079707670737070806d906aa067b064c05f605a0054a04f4049e046f0440041103e203b30384032e02d802a9027a024b021c01c6019701680139010a00db00ac00560000)) else (if page < 8 then (0xe00480180046010e004f02400c001e00870027012006000e00438012609003000438012006000980438a0c4e2811202081ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f581afa40d3ce067df02fee8177640b3ae057cd026e5812f2409366033b1018d680b6ac05752029a7013d280968c047420219b00dcc80665c02f220118f007c680362c0171200987003c041fc0fc07c03c01c00808083f01f00f007003001010107c83c41830107e83c41830107e83e41830107f83c41830107f83e41830107f83e41e30107f83f41830107f83f41e30007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f83e81ec0ee06f02f80fd0107f83ec1bf0107f83ec1df0107f83ec1ef0007e83e81e80ec05e01f2000fd07d03d01b80bc03e4001fa0fa076037017807c,0x958091c08d3088a084e081207fc07e607d007bb07a60791077c07670752073d0728071306fe06e906d406bf06aa06950680066b06560641062c0617060205ed05d805c305ae05990584056f055a05450530051b050604f104dc04c70470041903e903b903890359032902f902c90299024201eb019501650135010500ae00570000) else (if page < 9 then (0x78038013807003000738019009c0300120039c00c004e018008001ce005d02700c003a00e7002d813806001b00738015c09c03000b8039c00ac04e018005801ce005402700c002800e70028c13806000e7002700c002300e70027813806000f0073f81c009803f0180031c00980398180031e00e004c01c00c0018e006402600c004800c70030013006002000638017409803000e8031c00b604c018006c018e005702600c002e00c7002b013006001600638015009803000a0031c00a304c0180031c0098030008c031c009e04c018003c018e004e02600c001c00c7f038012607e0307f03800fc060009fe038012607c0307e03800f8060009fc03801260780307c03800f0060009f803801260700307803800e0060009f003201260600247003200c0048009f003001260600207003000c0040009f002e812606001d7002e80c003a009f002d812606001b7002b81260600177002b80c002e009f002b01260600167002b00c002c009f002a00c0028009f0027812606000f7002780c001e009f0027012606000e7002700c001c009f0026012606000c7002600c0018009ff038012007e0300043f01c009003e0180021f00e004801e00c0010e004801cc0c0010f007002400e00600087003201200600240043801800900300100021c00ba0480180074010e005b02400c00360087002b812006001700438015809003000b0021c00a80480180050010e005182400c0010,0x1093104a10010fb80f6f0f260edd0e940e4b0e0f0dd30d8a0d410d050cbc0c730c2a0be10b980b4f0b060abd0a810a4509fc09b30977093b08ff08c30887084b080f07d30797075b071f06e306a7066b062f05f305b7057b053f050304c7048b044f041303d7039b0352030902c00284023b01f201a90160011700ce0085003c0000) else (0x1e00e005701c00c002ee006402b80c004801770030015c06002000bb801740ae03000e805dc00b6057018006c02efe07002b00fc0600167e038015807c03000b3e01c00ac03c0180059c00ac0398180059e00e005601c00c002ce006402b00c004801670030015806002000b3801740ac03000e8059c00b6056018006c02ce005702b00c002e0167f038015007e03000a3f01c00a803e0180051f00e005401e00c0028e005401cc0c0028f007002a00e006001470032015006002400a3801800a80300100051c00ba0540180074028e005b02a00c00360147002b815006001700a3801580a803000b0051fc0e005181f80c1fc0e003f0180047f80e005181f00c1f80e003e0180047f00e005181e00c1f00e003c0180047e00e005181c00c1e00e00380180047c00c80518180091c00c80300120047c00c00518180081c00c00300100047c00ba0518180075c00ba03000e8047c00b603000d8047c00ae051818005dc00ae03000b8047c00ac0518180059c00ac03000b0047c00a803000a0047fc0e004f01f80c001efc07002780f806000f7c038013c078030007bcc1c009e030007b8013c073030007b8019c09e030013803dc00c804f018009001ee006002780c004000f7002d813c06001b007b8015c09e03000b803dc00ac04f018005801ee005402780c002800f70028c13c06000f7002780c002300f7f038013807e0300073f01c009c03e0180039f00e004e01e00c001ce004e01cc0c001c,0x10e11098104f10060fbd0f740f2b0ee20e990e5d0e140dcb0d820d390cf00ca70c5e0c150bcc0b900b470afe0ab50a6c0a2309da09910955091908dd08a10865082907ed07b10775073906fd06c106850649060d05d105950559051d04e10498044f040603ca038e034502fc02b3026a022101d8018f0153011700ce0085003c0000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x2a807402bd00a8017a01900ae6013d804ee013a804eb00d802eb006802fc01a00b9c02e0079c012007b802400f140120059802e6007b002f002f40396eec36cec2357e98342ff03f01c007e03e0183f81f00e003f01e00c1f80f807001f00f0060fe07001f80e6060fc07001f00e6060f807001e00e6060fe07803800fc0700307e03c01c007c0380183e01e00e003c01c00c1e00e003981c00c1fc0e006401f80c0048fc07003200f80600247c03801900780300123801900730300123c01c00c80380180091fc0e006001f80c0040fc07003000f80600207c03801800780300103cc1c00c00300103801800730300103c01c00c00380180081c00c80600180090040fe07002e80fc06001d7e038017407c03000ebe01c00ba03c0180075e60e005d0180075c00ba0398180075e00e005d01c00c003ae006402e80c004801d70030017406002000ebf81c00b603f018006df80e005b01f00c0036f807002d80f006001b78038016c07003000db801900b6030012006dc00c005b0180080036e005d02d80c003a01b7f038015c07e03000bbf01c00ae03e018005df00e005701e00c002ef307002b80c002ee005701cc0c002e,0xd960d750d560d370d240d120d000cee0cce0cae0c900c700c500c310c100bfe0bec0bdb0bcb0bb30b9b0b830b6b0b220ad90a900a540a1809dc0993094a090108c5087c083307ea07ae0765071c06d3068a064e061205c90580053704ee04a50469042d03e4039b0352030902c00277022e01e5019c0153010a00c10078003c0000) else (0x14608b8b043fd03a8157e81d40cbe40ea055f2075032fd03c81d7d81cfb81cfa81cf5812c057ec0d602bf606b025ed03580afd81b40d7dc0ce027d2067013f7034819f2811404bb40ca045d2065022f3011eb011f3035e7011eb033eb032fb02d812fd81740b7dc0ae017be05700bf702c815ee815408b640aa045e6013b6013b6057b6055ae055a503280b404e026012c0154a06501a80b404c025802a8806402a01300900450027d01e8077e80f405be80b403be80ec03be4072019f2039014f202900cf901c80df901b8067901b80a7a8057a8096500af501cf2015e404bd80dc0674809400b680a404b9808eb011ca023,0x791077c076707460725070406e306c206ae069a0686066506440623060205e105c0059f057e055d053c051b050704f304df04cb04b704a3048204610440041f03fe03dd03bc03a803940380036c0358030102aa02530232021101f101d101b0018f016f014e012e010e00fa00e600d300bf00ac0099007900590039002600130000)) else (if page < 13 then (0x17004001fc0fa07102800c005e02d80830413c07e03c018003d0106082780fc07c030007a020c105701e00e00600174041820a803e01e00c0028b802000e206e03401400610106082a00f007003000a2020c105401f80f80600144041820ae03e01e00c002e80830415c07e03e018005d1c01e008003a01a00a00325803c01800b40540240064b80dc03e01800bc054026bf01fc0f4076037017807d7804001e40ec06802c00e2d007003481980c80480144001fa0f1077033c19a0b00385102481140860425c01e00cf04001c40d805f02780c25e0fc05602000fa07a03600f006002d0157e03c01d40e405e02c015a0aa05201b3f41f20f5f7073829fa41ce0a7e9073831fdc1d20e7f207503981c80a2eb051f5839fec1b609bf706b831fc81b40d606a024b6c127ae093db06bed83575c1abfa0c105ee082f415bfa0bd05dde82ec15b820bd05dfa02f01700b20520253d414b7a0a5f5059d98296f4167760b7059f282b414b5a0a5042d682a414b660a3ab051d2828ecc1273609395049e3829c10f8e097043e3822410f4e089043cb822410f46093,0xcbd0c4c0bf50b9e0b470af00a990a4209eb0994093d08e6088f083807e1078a073306cf069306220597051a04f804d604b4049204700434041f040a03e803c6038a03750360034b0336032102ff02dd02bb02990277022e0219020401ef01da01c501a30181015f013d0128011300fe00e900d400bf009d007b0059003700150000) else (if page < 14 then (0x7e83cdfc8797f80f27761a7ee834dd3064b920bf72217ddf42d3aa808604200180093ac1f407abf02000fe07d0370178076037bf02000fe07a03b013c07d1804c012407002000c8058029e60c80247982f81780bb04f0270075f80f004001f40f407403881b80d806802800f2e00f004001c40d806802780c2f80fc04001f40f405502280f28807d03881b40a80480228012f00f804001e40e805701c005f901680ac02200e805402400a00347008a03c0100074034005f1066830415a0aa04880b2fc07f03e81e80e205e01f00bf3c16e04f02280de5c06e01f00bc04600eb805802a414c0a40447f83c81de0e4067828bfc1e40df06a033c1253a03d00f807803b015006ba01c0c0d40648802400a002000e804401c00b0045f81fc08003f81f40f207203701980c805e02a00f8044012f806402e01320930447382f81700b704980dbe81820be05d82a8127820be05e02e0102031fe07e02f81780bb04980ebf01f00f5072024fc41820be05d82c412603ae2839419b00078830417c0bc05c02440815009301447809e03e010007c034016be02000fa07402d80f007601d8003801820be05e02e013c09c04c01000411c04e017007802000e8050017900a804982401131804c016004001900b0023201500980498226000fd07883b81d00cf06681c230098034812408a0380100064029fe0ec075833c1940bb05501abb01820ad0548230059c50668327d01820bb05b82901297004001c40d004f02480c005f1602b0078030017009001b4019a0b0054828814009204882380219e0c905b829813208e044021c00d0106082600f00700300062020c104c01f80f006000c4041fe0c104c01f00c0018,0x1353133c1325130e12f712e012c912b2129b12841245122011bc1165110110df10890ff20f8e0f2a0ec60e620df30d9c0d460ce20ca60c5c0c130bca0b810b2a0af80a8709c8097f093608ed08a4084e081207bc07990735071306bc065805cd0569052d04d6049a043603c50362031902f602ad024901f20175010500ae00570000) else (0xe5c7050720193961c0c1c8064dd86c306d016b6d1ac41a8054db06af06a0153611a641a8054afc5530490240024010afc555049004abe154c124012af40920097563a083c00e1d58e5a0ea03574038b83a80d55501140840050012a90228015a20cba0c802468632d8320091a10cde0c802476907e03e00f8078ed60f803c76a3a083c80e5da0e7e0f203975707901cb8a0ce02071409c040e202eb8803ae202db88036ed60fe03f76b07e01f3ab1cbf9f1c5f961c17751b0f6c1ac7581a27571a1f44197f43197742196f2f18df2e18d72d18cf3718c71b17ef1a17e71917df1817d6fd174efc1746fb173efa1736d315fed215f6d115eea9021000954810c00693045d8b84358b44338b04318ac42f8603f5,0x89808660834080207d0079e076c072006ee06bc069706650633060105c2059d056b0539050704c804a30471043f041a03f703d403be03a80392037c03570332031a030202ea02d202ba02a2028a0272025a0242022a021201fa01e201ca01b2019a0182016a0152013a0122010a00f200da00b50090007800600048003000180000)))) else (if page < 17 then (if page < 16 then (0x4301f883401940500254341fb83400a10c87ea0d00284301f983400a10b87e20d00284321fa8328095fb0f3418c046fd07960c60237983a105f02f007c03cf2873e0be05e00f8079e50e8417803cf2073e0bc01e74037505c02c8070032e806ee0b801c73c37505c00e3761a682c00611708660d802c45a21883600b1a60c8c14c026d3864a0a401269832305200924c11641d00de034017a4b115c1d00de034017a4c116c1bc05e92c45906f017b1a17dc16c036c6c5f905700bb1a17dc15c02ebf45d105600b2fc173c15802cbf45d105400a2fc173c150028c905f60a00104c224b83b81d806e0364c224c83b80dd30092e0ee03765e31a8300081970c660c002065e31a82e8075970c660ba01d5d22d3828813c02200f5d02d2828813c02200f5d22d48288045740b4e0a20115ce2d28288045730b460a20115f82d304b005afc16982500293a89820f403a4c307a01d38b1bac1c80e00320183821b641c00da030016b821b6c1c0060e046ed07001836d1abc1ac0d402b01536d1ac41ac056db06c306b015ad415fc13801cb4c57d04e0072d315f4130018b4811c00ee5c70307303900cc064e5c705073019b961c5c1cc066,0xda70d5b0d290cf70cc50c930c610c300bff0bb40b690b380b070abc0a8b0a5a0a2909f709c509940963093208e6089a08680836080407d207a0076e073c070a06d806a7065b062905f705c505930561052f04e3049704650433040103cf039e036d033b031602ca027e024c021a01ce019c016a0138010600d400b0006400320000) else (0x17106802b01500a004882380d003c01c00c005a02a01480433c144092048823c1097807c02000fe07d03c8124070037bc03e010007903b01d0092038bc03e010007d03c81c40b004901c5f825c0fe06782b810007f039019009e03e01b80c005e02d01300880240049402a009203801800a404c024fc07003741b40d404e66830415a0a3048d901c80d406603200e806c033011004b901a80cc06402d01580a80220097203501980c8022009002800c004bd81c80d4066032008aee07203501980c8022b681c80d4066032008ad207203501980c8022af81c80d4066032008aba07203501980c8022ac81c80d4066032008aa207203501980c8022a581c80d4066032008a8a07203501980c80229581c80d4066032008a4e07203501980c80228b81c80d4066032008a1207203501980c8022e405a02b015004401200500180098103901680ac0540095ec0e405a02b01500257703901680ac0540095a40e405a02b01500255903901680ac05400952c0e405a02b01500255d03901680ac0540094c416407201d00d806602200954416407201d00d80660220095ec16407201d00d806602200960404401200500180097b01100480140060025b404401200500180095d011004801400600256404401200500180094b01100480140060024ac044012005001800927011004801400600245c04401200500180092f07501e80dc06c03581280557107501e80dc06c03581280557f07501e80dc06c03581280557907301d80dc068033811804d2f07301d80dc068033811804d7107301d80dc068033811804d1107301d80dc068033811804d7f07301d80dc068033811804d7106d01e80bc05c02d81280351f06b01d80bc05802b811802d2f03a00f007003201200525a07401e00e006402400a47c0e803c01c00c804801488822809402a00d003801800b8f822809402a00d003801800b97821808c02600b00380100078683f506803280a004a8643f306803280a004a,0x167d15be1575150414a0142f133c12d8128f125311d6116710f810ae1064101a0fd00f860f3c0ef20ea80e5e0e140dca0d800d360cec0c7d0c330be90b9f0b550b0b0ac10a770a1309af094b090108b7086d082307d9078f074506fb06b1064d05e90585052104bd045903f50391032d02c90272021b01c4016000fc0098004c0000)) else (if page < 18 then (0x4041c00c103f01c00c002380838018207e038018002701070030413007e03801800310006082f81760b8054824408101070030417c0bb05c02a412207e03e018008001880838018207e03e01800273c07f03d01d80e205e01f008003e01a0075e01f00e005702000ec074034018007002eac04e00f007203001680a804001d00d00338015809c048018005802100fcb015803c01800b405401d002c7013803c0100074034011002cb015807203881bc07803001780b4054022009002800c004ac01e00c005a02a0100074034005e4071036819805a022009002800c004f805602000f2076038819407803801800b4054024e203e41920b805802a41335809002480f006002d01500900400110070032f00f8070024010007603a01a00c00370085e415803c01800b405402000e80680192f05600f006002d015008003a01a0064b02380ac01e00c005a02a010007403400c880240092030010004401c00cf2073039019a0bc05d82c015a0a40517903b41cc0cd056828a400a003c018008003a01a00a004401c00c8f82b013803c01800b405402000e8068019e40cd05d82e016e0b005682a4144099049703072038017c0bc05c02b813c09c04c01f80c8060027812408003101700b4041e40ee072037819e0cd06283041700b005682a41440910476682e016e0b0054828812409104682200e803c01c00c804001d00d0052aa02f81700b705902a410803600f806402e0048f02780fe04f01f00bc04001f00d7f027810007f03b013c07c02f010007c035c00c805702b012006002400c7801800ae05602400c0040018f9033417c0bb05c02c015a0a90488100077e40ef07383901700b005582a41480a2e706382e01600a90527f038016c09803f018003e0178f83c01700b005702a414808003881b80d805001f00bc05400ef207003341820bb05c02dc1600ad054826412006000871417604001df903341820bb05c02dc1600ad0548288132092cd056828812408d0435c02c015c0a90520240100071027812408a03e01800bc04001100770435795501c00d404f024010806002f01500a003e01d80c004001f0088038010004e086af07003500c005f02a013c03fd58e060e4037819009e02faa811004802100a004901800b40400110070012aa021009e01f0078013801a00c0058027813809104702300412805401a006002901300225e09e04801c80a8050027812407c030011007c03a01a0090044009e40f1077839019e0a2f907883b81d80d00587903c41d00e4070033c19a0c506002a414409e04e0248122084b805802a414808f043f883b01ce0d006782c0153e20cf06682a41440a00490244109e20d006682b412208e0447903c41c80e006783341800be050024410806002000c405355025812807003001580a804201a00c004902000f00700300150074009d58e060e403881bc0c804f,0x209b20441fed1f891f251e801e291d9f1d141c8a1c271bc31b5f1aa01a3019b4191018b9182217971719169b161015ac152f14e6145c13d113471245118710a210080f970f0d0eaa0e470dbd0d400cf70c940bc80b170ae70a500a07092f082007ad075406ba066e05f1059a04c10478042f0364031b02c5025501ff014100590000) else (if page < 19 then (0x3e01c00b705702b015009c04001fc0f807a03c81c40c005a02600ec06e03001700a804201f0057c03801760b705702b015009c04001fc0f807b03c81c40c004c01d80dc06002e010807f8019a0be05d82e015c09e04e018008003b018008003ff00e005702000ec074034018007803801900b804801480038019a0bc05d82e016e0ae05682640f807803000bbe015009c04001e40ec07203881a807c03c01b80c8060029013008804001d00d005802400a0035fc1f00a804001e40ec07101c00c00520268e83e015008003c81d80e203801800a404dc00cd05f02e015c09e04e01f40c004001d807f0417c0bc05c02b413209102054024007003001680a404c02000e804401c008e006682f81700ae04f02700fc06002000ec03f7c04001f40e807103580f00770007d03d01d00e206e03601a0078030e006682f81700ae04f02700c004001d80bc03fe20e006683001760a004c818008002c0084c0160088024010006802800c004f106682f015a0aa04880b34019a0b0051028013209204882380215c0a804001fc0f207101f00dc06002f014803aa00fa07103400ec07002f01680a404d01070030415807c03c018005901070034019e0c806082c01500a204c024411808403f018005002000ec041c00c105602a00fc06001880be020e006082b00f807003000b2020e006082a00fc06001880bc05b0007203801a80cf05f02b012407e03000d805901070030415007e038018005101070032018207e03881a40c00299601f40e203c01d80bc05a0298083801820ac03c01c00c002cfd06683041780ad0550244059f80e006082f81780b804881f00c00400160063c01800b405402000e806800b10048013c092030014808002200e9002800f006002000e806802200e002d401d00d003c01c00c80600290130090029c00c105881c00c002c011f003041620730380180059c80e206a03480a404401200500180096c03801b40d406402600b3e01c00c105881e00e00600167c02a010007903b0194070030014809a020e006081f80f80700305402000fa07a038819407803801800a404de80dc03e01e00ec06002f01500980350007c838019e0be05d82e016e09904801f80c0010e006682f81700ae054827813806002000ec03f0007f83c81c80d406782f816e0a204901fbe015809804001f40f2071036012407803801800b405402000c805af00f804001f40f207102480e0033c00cd06002f81740b804f02700c0040e0066830417c0b8054828012206002000630417c0bb05c02a41400910207b039c17c0b805b82c81520369702f01700b005702b415208c04400f806002f016003a020e006082b00fc07003000b2b813c07f02780f806002f015008003e01a8083801820b603f01c00c00368003f41f40f906682ec0f9180840260070028010007403201600800180090107003040f8070030004e020e006082600f80700300062020e006082f81700a904881f80e006002000dc03e017,0x21ba20871f6e1ebd1e0c1d5a1c271b9c1b111a7a1a17198018e918851808177116e71678162215a5150e1491142d134712d61272120111691105109410300fcc0f690ed20e710e000d830cf90ca30c4d0bd10b7a0b170a9a0a4309b9093d089808010776069e062d05b0052604c3046003ae034a02c0025c0205016d011600b20000) else (0x5701fc09c04001fc0f807a03b01800bc05a02a013007c03c0168074034014002fc02a010007f03d01e40e203e01b80c8060029013009004201f,0x1cb00cb0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1218 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<6246 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank) i else 0x1000000000000000000000004000000000000000000000001000000194400001441010005000200024100020
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6247 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6247 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6247 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6247 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6247 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6247 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6247 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6247 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6247 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6247 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6247 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6247 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6247 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6247 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6247 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6247 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6247 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6247 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<6247 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 2, refAt (1216+i.val)<6247 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1218) : refAt i<6247 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<6247, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1218) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6247, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1218
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x984b280026034e000980d88002603be000981098002607d6000980fe8002607aa000982e3800260b7e0009807d80026028200098028800260062000980198002608da0009820f8002608fa000980a9800260012001780018005e002e082e807dc0f1401f703e9007dc100401f703f9007dc102401f706c7007dc1b1401f7061f007dc0e3401f702cd007dc0f9c01f703c3007dc074401f7058d005b4029e07d200a781f18029e07da00a7811d8029e074a00a783a58029e07e600a781fa8029e05ba00a783568029e0be600a783168029e0dc200a781a68029e078200a783a78029e031e00a783488029e0ea200a780428029e014a00a7830c8029e054200a7816d8029e04ea00a78053803ee071200fb81c5803ee06ea00fb807b803ee07be00fb832b803ee078600fb8161803ee019200fb8315803ee036600fb8134803ee0dba00fb81ed80a0201ef02a1007bc186401ef062d007bc1a4c01ef029d007bc0bbc01ef02f1007bc185401ef02c3007bc234401ef062b007bc22cc01ef060d007bc0c0c01ef088d04534029e0c3200a781e08029e0e9600a781f98029e07ea00a7816e8029e0d2200a783568029e00ce00a784528029e087a00a7825d8029e0d8a00a783638029e11a200a781c68029e0ca600a7832680a1a014b023b0052c17cc014b03e90052c063c014b04730052c13ac014b04050052c129c014b04290052c0424014b013d0052c05bc014b068d0052c069c014b01b30052c077c014b08d30052c00c4014b00c70052c0054014b05690052c048c014b03bf0052c209c014b08770052c074c014b059d0052c1784011d0085811d802160be6008580c78021607c6008581f6802160302008582d480216010a00a581f580296040600a584b280296042600a580b780296033e00a580a08103a010b03e90042c063c010b03e30042c1d2c010b03f30042c019c010b01410042c0144010b019f0042c1084010b046f0042c11f4010b01a70042c077c010b06c50042c1b1c010b016f0042c00c4010b038d0042c048c010b03e700e94019e07d2006780c78019e0802006781fc8019e081e006783638019e0d8a0067809e8019e02de006781c68019e0cea006781f38019e0366006780ef8019e01920067846d8019e0786006782048019e0c3e02cc8028c0f8c00a301410028c007400a3019f0028c069c0065000b81e78002e1242000b84b18002e085a000b82558002e095a000b827d8002e0a06000b823a8002e099e000b82178002e00a2000b82d28002e12d2000b807d8002e12de000b82838002e0c6a000b80058019e078e0067816c8019e05b6006783378019e073e006781dc8019e0b420067827f8019e01d6006780738019e080e006782718019e1282006781378019e067a006781298019e08b60067814b8019e0af6006783118019e0c520067830d8019e0c3a006780418019e0e9a006781f98019e07ea006783a78019e0ea2006783488019e02ba006781848019e10fa0067827e8019e04b2006780848019e0296006780088019e049a006780248019e074e006780338021600ea008583358021600de008582b68257a0107033d0041c22ac010702c50041c0a2c010702890041c1d240107037f0041c192c0107065d0041c0c54010703130041c09f4010706410041c0d6c0107026501604002e12c6000b827d8002e12de000b82838002e0c6a000b84b48002e01f6000b82808002e0a06000b83a98002e0e82000b82178002e1242000b82678002e095a000b82558002e085a000b80058020e0e9a008381f98020e07ea008383a78020e0d5a008383488020e05be0083816e8020e02ba0083827e8020e020a008380838020e0212008383bf8020e0e1e008383cb8020e0ede008383bc8020e0e260083839b8020e0f4e008383998020e0e32008383968020e0f92008383e58020e0e560083838d8020e0e62008383d48020e0e6a0083838a8020e0ee20083844d8020e01060085827f80216073e008583558021605ae008582038021607720085800780216027e08a28041c10b40107042f0041c12ac010704ad0041c1e5c010707790041c1cdc010707330041c1cb4010707cb0041c1c6c010707a90041c1c54010707710041c226c0107070f0041c1dbc010707130041c1e9c010707190041c1f240107072b0041c1cc4010707350041c0574010704fb0041c141c010706350041c03ec010705010041c062c010701730041c04f40107005f0041c19bc010702d70041c0b64010703b90041c0974010704070041c003c1145005f81f78017e0472005f833a8017e045e005f810c8017e042e005f80f68017e03de005f80db8017e0372086a8005c258c001704fb0005c25bc001705070005c18d4001709690005c03ec001704750005c1694001700510005c2484001704cf0005c0f3c001708ab0005c1d1c001707490005c25ec001703b90005c01ec001702db0005c0b5c001704070005c0ac4001702a50005c0fc40017066f0005c0e74001704ff0005c138c001705870005c25f40017000b002fc006400bf00a5002fc1b0c00bf00f7005c4002e099e000b807d8002e0b16000b82718002e0b0e000b84c08002e0106000b80428002e02e2000b80dd8002e08ea000b803c8002e0b32000b81f78002e0b4a000b80288002e0a02000b82558002e085a000b802f8002e12f2000b82fa8002e0bee000b80ad8002e0b6e000b80ab8002e0436000b81138002e045a000b81188002e0126000b83618002e039e000b80538002e07a6000b842d8002e10d2000b80058053202b7047500adc169402b704cf00adc166402b701bb00adc05c402b704e300adc161c02b700fb00adc162c02b7098100adc021402b7008300adc017c02b7005100adc25fc02b700a700ad4017e09c6005f82808017e0956005f82168017e0b2e005f82be8017e00be085d84788217611c6085d80ed802ca02b703ef00adc140402b7047500adc12ac02b7042d00adc25e402b705f500adc17dc02b7086b00adc217402b7086900adc056c1305) (ReplayFast.packedGroup 3 0x691000bc1ab4002f0751000bc056c002f04a9000bc1394002f001700c5c187c0317037500c5c0e1c0317091303254056e0c5a015b81e08056e07c6015b83488056e0d5a015b83a78056e0c32015b81508056e05b6015b813a8056e02ae015b80a08056e0cea015b80d38056e0062015b81d48056e0d92015b81408056e0ca2033080abc0a8402af08ad02044005e07d2001782758005e080a001782158005e09520017809e8005e0d1a001783628005e0d8e001780d38005e03be001781c68005e0062001781f38005e024601d28004c08ec001301810004c0024002f016f000bc11f4002f00510207400260b52000980c0800260476000982f98002607c6000981f6800260e96000981f9800260346))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1783708005e0e96001783a78005e031e001780158005e07e6001781fa8005e05ba001783488005e0d5a001783a88005e079e001780538005e01fa001780048005e002e018b80b78062e0976018b82758062e0a1e018b830c8062e0542018b830f8062e11a2018b81ac8244a002f03e9000bc1d3c002f018f000bc0fcc002f03f5000bc0b74002f) (ReplayFast.packedGroup 0 0x1781f48005e07c6001781f68005e0476001781d28005e0be6001780058005e0c5a))))
def a0 : List (Nat × Nat) := [(4,0x1fe0f207203801a80cf06402f81780bb04e02400fc07d03c81c40dc060027813007403601800b404000e), (5,0x38019a0be05c02b813c09c030010007601f), (11,0x2020e0066830417c0bb05c02b815209e04e02400fc07d03c81c40c004001800bc04001f), (40,0x4802000e206e036013c06002d010007402200e), (47,0x1fc0f207203881b80d006402f01500a003e01d80c0044012), (51,0x1fe0fa07903901c00d4067832017c0bc05d82b812008003f01e40e8071030013c07c03a01800bc02000e), (65,0x1fa0f4079039019a0be05e02ec1700b205682ac14409204201f008003b), (66,0x1fe0f207203801a80cf06402f81780bb057027012007e03e81e40e206002780f807403001780b404000e), (82,0x70032018a0ae056027012007d03c81c40c004f02280f806002f01600a004000e), (123,0x7d83d01e40ee07603901bc0cf06683141820bb05c02b415202c), (125,0x2f012c07f83e81e40e4070035019e0be05e02ec12008003f01e40e806c034018007803a01b00c005a010), (171,0xf207003341820bb05c02b4152099048018006c010), (173,0xe283e01e40e0066830417c0bb05c02b415209e04e024010007103701a00c004001b00c004000e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfb807d808b6045a02698243809a60a2e0269800e809a60c3e02698019809a6017a0269805a809a60166026981e1809a60b2602698167809a6076e08cc8116c04bc045b022d0134c108404d3046f0134c247c08ed022d81e2808b607c6022d800e808b60066022d805e808b6034e022d805a808b60166022d80d0808b60786022d82c9808b607b6022d8466808b6076e022d8167808b60592022d830b808b60c4a022d81ba808b606ce022d81a78192a03ef012f00fbc08b403ef041900fbc07dc090d022d8097808b602a6022d80fb808b60842022d8237808b60d8a022d8363808b6071e022d81c8808b6069e022d81ba8192a03ef03b900fbc0f1403ef03c100fbc0f8c03ef001d00fbc00cc03ef00bd00fbc033c03ef01a700fbc02d403ef00b300fbc031c03ef01a100fbc0f0c03ef03bd00fbc164c03ef03bf00fbc0f6c03ef028500fbc233403ef026b00fbc0edc03ef036100fbc1894059d015382008054e07f2015383638054e0d8a015381c78054e0722015381a78054e06ea064a8097c1544025f04450097c130c025f06c50097c1b1c025f038f0097c0e44025f03750097c0ddc025f064b0097c0d5c0c8100fb849181022014b01410052c04f4081d0067803380296010a00a581cc80296083200a5803d8121a010b04830042c01ec0829006781f88019e00ce008581cc8021609060085802881052002f000b000bc18b4002f06e1000bc0f04002f074b000bc1d3c002f002b000bc0fcc002f03f5000bc0b74002f0691000bc1ab4002f0751000bc0f3c002f00170042c23e4010b02d70042c0b64010b03b90042c0a84010b00090042c0294010b042b0042c03f412950009811d80026031e000980158002603020009803380026010a0009807e8002200cf04190033c0144090d0017811d8005e0be6001781f48005e0016001783168005e0dc2001783a58005e0e9e001780c78005e07c6001781f68005e07e6001781fa8005e05ba001783488005e0d5a001783a88005e079e001781d28005e025e0017800b8019e07720067816d8019e0542006784768019e0302006782d48019e03de006780828019e02de006783468019e12ca00678033803ee036200fb80ef803ee042600fb82f8803ee07d600fb807e803ee03fa00fb807d8054e07aa015382e38054e00f60153820f8054e0842015382378054e02a601f78362807de0d8e01f7841e807de071a01f780a3807de07ce01d280f7c11f403df007b02074019e0b52006780c08019e0476006782f98019e031e006781f18019e07da006780158019e0e96006781f98019e0346006784b28019e0366006781098019e0be2006781f58019e0192006780fe8019e00ce01ef8051807be07aa01ef82e3807be0b7e01ef803d807be031601ef80fb8054a025f03e90097c0f8c025f03ed0097c08ec025f03a50097c1d2c025f03f30097c0fd4025f02dd0097c0b7c025f06910097c1ab4025f07510097c1d3c025f02ab0097c2454025f026f0097c04bc03df01ef0116c05bc045b068d0116c077c045b021b0116c1164045b041d0116c1154045b06c50116c21f4045b06c704624086e0476021b81f48086e0b46091a80f8c186403e30253014f407be055601ef821e807be097601ef8275807be0d8a01ef843e807be0d8e08c4802cc17c400b3059d002cc08ec00b305f3002cc0fa400b3018f002cc00ac00b30105002cc041c00b30109002cc1a3400b301ad002cc06cc00b301df002cc031c00b306cb002cc032400b301d1002cc246c00b3008b002cc022400b305e9002cc06fc00b300ef002cc106c00b30869002cc21ac00b300590353404be07d2012f81f1804be07da012f811d804be074a012f83a5804be07e6012f81fa804be05ba012f8356804be0be6012f81a6804be0c5a012f80c7804be0056012f816f804be0d22012f80c0804be0b52012f8097807be01fa01ef80f7807c602de01f180b5807c602c201f1823e807c60a7201f1821e807c6097601f1821d807c6097201f18231807c60a1e01f18362807c60d8e01f182bd807c60b4601f1830f807c604be01f18347807c6077a01f180f88086e06ea021b81c38086e1226064a80f8c187c03e303c500f8c0e3403e302cd00f8c0d6403e303c300f8c192c03e300b700f8c0f7403e3086d0406407be0b5201ef80c0807be047601ef82f9807be07d201ef81f1807be034601ef84b2807be03be01ef81f5807be037201ef821e807be097601ef8231807be0d8a01ef8363807be0b4601ef81c6807be07ce01d080dcc17cc0373018100dcc08ec037305a900dcc2594037303eb00dcc0f8c037301a300dcc077c037303e900dcc06e403df03c300f7c0b3403df061f00f7c117403df05a3048d406e607c601b980c0806e6047601b980d1806e603be01b980d9806e6036201b982d4806e6078a01b982f9806e607d201b9805b806e6019601b982c6806e6077e01b9848d806e603a201b9822e806e607ce01b9830f80af2025f05a90097c0604025f02ab0097c1d2c025f03f30097c0fd4025f02dd0097c1ab4025f05f30097c0fb4025f03e90097c0d34025f079d0097c08ec025f062d0097c063c025f02df0097c1a44025f00a70097c05bc025f016b0097c0584025f047d0097c14e4025f043d0097c12ec025f04b90097c118c025f06c50097c1b1c025f087d0097c15ec025f05a30097c1e1c025f025f0097c1e84025f06f30097c1bd4025f07e10097c1f94025f07ef0097c1bfc025f012f00dcc06cc0373021300dcc0324037301fd00dcc028c0373086700dcc080c037305c700c5c0fac03e1012f8380804be0e0a012f83dd804be07c6012f80cf804be0cb6012f80978062e0fa2018b83e78062e0e0e018b83de8062e05da07f48053c16a4014f01810053c08ec014f05f30053c0fa4014f062d0053c0f04014f03e30053c068c014f09650053c06cc014f03eb0053c031c014f00c90053c0efc014f03c30053c1adc014f02cd0053c1b14014f06170053c188c014f06c70053c0a1c014f038d0053c19340661) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3b900fbc23b403ef02a1016d403ee07e200fb8005803ee0c5a00fb8370803ee0e9600fb83a7803ee005600fb8348803ee07e600fb807d807de073201f78359807de083201f78265807de0a7e01f7827a807de0c3201f78150807de114a01f7816d807de01fa01f7813a807de11920516807dc002c01f7062d007dc1b8401f7074b007dc1d3c01f7002b007dc1a4401f703f3007dc105401f704f1007dc111401f704c3007dc14ec01f70619007dc0a8401f708a5007dc0b6c01f700fd007dc09d401f708c902894019e0c5a006783708019e0e96006783a78019e031e006780158019e0ea2006781e28019e0302006782d48019e00ce00fb816b803ee077200fb813a803ee025e00fb80fb803ee01fa) (ReplayFast.packedGroup 2 0x67800b8019e0016006783168019e0dc2006781f68019e0e96006781f98019e07ea0067816e8019e0d22006783568019e0ea2006783a78019e014a00678033803ee03ee00fb807d808b605b2022d8097808b60542022d827a808b60856022d8254808b60d8a022d8363808b6071e022d81c8808b6069e022d81ba8192a03ef))))
def a1 : List (Nat × Nat) := [(4,0xf207203801a80cf06402f81780bb057027012007e03e81e40e2060027813007403001780b404001f), (11,0x38019a0c105f02ec1700ae054827813807e03e81e40e206002000c005e01f), (44,0x38018a0ae04c01f40f607903881a00c004f024811407c03701800bc04001f), (51,0x38019a0c105f02ec1700ae054827813809003f01f40e206002000c005e01f), (66,0x7c038013809003c018004201f), (82,0x38019009003881800a204f), (83,0xff07903901a80cf064030417c0bb05c02c015c0a903f01f40f207103701a007c03a01800bc05a00e), (151,0x8003e01e40e4070035019e0be05d81f80f0060), (169,0x2000ff07c83c81c80e006a033c17c0bb04801f80c0010), (197,0x5e80fc07b03901a80b403a), (220,0x7002f81780bb05c02b813007d03c81c40dc068030012407403601800bc05a00e), (247,0x700320138090030012004201f), (248,0x6682f01600ad05502a412202c), (251,0xe006082f81780b8054827012006002000b004201f), (269,0x2f007d03c81c4092019)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd80158003604fa000d81428003602f2000d80bf800360196000d826b80036081e000d84a380036001a02c3833a80b0e034e00308142c0294050b023b0142c0f8c050b019f0142c0a14058701a70161c135c0587040f0161c00340061027d81f4809f607c6027d81f6809f60476027d81d2809f60d8a027d8052809f60be6027d80c7809f60056027d8161809f602f2027d80bf809f60196027d826b809f608fa027d8207809f60876027d825c809f6128e027d82d0809f60cea027d80d3809f603be027d8018809f60066027d80e8809f6039a027d8000809f6000e027d800a809f607a6027d82de809f60b82027d841680532019706c50065c0294019703e90065c063c019703e30065c00ac0197016f0065c1a340197032b0065c09f4019701b30065c17bc019703e70065c0e34019703750065c0ddc0197064b0065c1904019703d90065c0f44019702e30065c0c74019703bf0065c031c019700cb0162c03f4058b05830162c2194038d02c3805280b0e07d202c381f180b0e07da02c3811d80b0e074a02c382f980b0e033e02c380d380b0e03be02c3814280b0e09ae02c3823e80b0e081e02c3821d80b0e097202c384a380b0e0b4202c3801880b0e006602c380e880b0e039a02c3800080b0e000e02c3800a80b0e07a602c382de80b0e0b8202c3841680532050b023b0142c0f8c050b019f0142c069c050b05f30142c05bc050b027d0142c0f9c050b038d0142c0fac050b09650142c16ac050b04710142c24ec07f5027d80ef809f6034e027d81f4809f603a6027d80e8809f60246027d82d0809f6006204028004c08ec001303e90004c18b40013074b0004c1d3c0013018f0004c0f8c001303ed0004c1d4400130009013ec09a404fb03a5013ec09ac04fb022d013ec0e2c04fb06c5013ec183c04fb06110165409ae0712026b8363809ae0c2a026b830b80b3204d302d90134c097405ad022d81f4808b607c6022d81f6808b60476022d81d2808b60b52022d80c0808b60be6022d8316808b6045a0269826b809a6128e026982d0809a60346026984b2809a603be026981f5809a603a2026981f380e32045b05a90116c0604045b03c50116c08ec045b05f30116c0fa4045b03e30116c04f4045b016f0116c067c045b09650116c06c4045b01df0116c0fac045b038d0116c0f9c045b01d10116c1634045b05a10116c1674045b00b70116c1344045b03c30116c187c0599005982d48016603020059811d801660be6005980c7801660056005983a58016607ea005981f98016602de005984b28016603720059807e80162001303c50004c18b4001303e30004c1d2c001307510004c1d3c001300090116c0acc045b03b9016d4005e0016001783a58005e0e9e001780c78005e0056001781f98005e07ea0017816e8005e05be001783488005e0d5a001783a88005e002e022d8290808b6086a022d8259808b60962022d8219808b60a3e022d823c808b60a36022d8293808b60d8a022d8363808b60ea6022d82d5808b6020a022d8083808b60212022d809e808b60e82022d8387808b60efe022d83b7808b60e26022d83d3808b60e32022d8390808b60f62022d8398808b60e6a022d8109808b60a46022d811d808b602de022d8033808b60d1a022d81ef808b60302022d80d3808b609ce022d8150808b60c66022d8349808b605b6022d81d6808b604a6022d81dc808b60066040a8109c0e640427038f0109c0e440427034f0109c0d440427064b0109c0dcc0c81006783bb8019e0f2e006781f18019e07da006781f48019e0be60067811d8019e02de006784b28019e033e006781f58019e03be006781098019e071a006780fe8019e07ce006782e38019e03a6006783cc8019e028e0067831d81e4a002f03ed000bc002c002f074b000bc0fcc002f03f5000bc0b74002f02df000bc1a44002f06ad000bc1d44002f074f000bc18b4002f06e1000bc005c00cf00670116c0ec4045b02ab0116c0c24045b09150116c23e4045b03b90116c09bc045b022d0134c09a404d703990135c1acc04d704cb0135c13d404d7087d0135c094c04d701f10135c096404d702890135c09040cb902698155809a60aa202698278809a6088a02698261809a60d8a0269843e809a60d8e08c48116c1a0c045b03f10116c18b4045b018f0116c0f8c045b03ed0116c00ac045b074b0116c0fd4045b03f30116c0f14045b01810116c16a4045b022d0134c0e6404d306b30134c121c04d304c90134c132c04d3044b0134c153404d307450134c14fc04d3057b0134c1d5c04d301050134c041c04d301090134c04f404d3055b0134c1c3c04d3019f0134c1df404d3076f0134c06a404d301b10134c06cc04d302130134c1e5404d307130134c156404d307a70134c1ddc04d307190134c1cd404d307210134c1cc404d307290134c1cac04d3072f0134c1c8c04d305550134c1c6c04d307750134c1ea404d3073b0134c1c5404d3079b0134c1dc404d300fb0134c03f404d305170134c187c04d308c10134c1b9404d3058d0134c164404d300b70134c080c04d303c30134c0fac0599022d82d4808b60302022d81e2808b6031e022d81f1808b607da022d8015808b60e96022d81fa808b607e6022d8241808b60886022d8222808b60986022d83ac808b60982022d829d808b60a92022d82bd808b60eae022d8082808b6020e022d8084808b6027a022d82ad808b60e1e022d80cf808b60efa022d83b7808b60352022d80d8808b60366022d8109808b60f2a022d8389808b60ab2022d83d3808b60eee022d838c808b60e6a022d8390808b60e62022d8394808b60e56022d8397808b60e46022d82aa808b60e36022d83ba808b60f52022d839d808b60e2a022d83cd808b60ee2022d807d808b601fa022d8289808b60c3e022d8460808b60dca022d82c6808b60b22022d805b808b60406022d81e1808b607d602cc807dc156c01f700c7007dc032401f700a1007dc028c01f70765007dc1d9c01f705fd007dc191c01f706ed007dc02340f01) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd800680a160842028581fc80a160d520285821e80a1600f6028584a380a161276028580d381a32001b062d0006c1b84001b03e90006c0f8c001b03ed0006c08ec001b03a50006c09ac001b05f30006c1d2c001b03f30006c1b14001b00cb0006c0034050b01ef0142c05bc050b068d0142c0cac050b01af0142c077c050b027d0142c1684050b08790142c0734050b03e70142c048c050b038d0142c225c050b03750142c0ddc050b03bf0142c0204050b064b0142c1904050b02e3018e409f608e2027d803d8100a019705ff0065c1854019706170065c0b34019702cf0065c0ddc019703b701364003607d2000d81f18003607da000d811d80036074a000d836280036014a000d82f980036031e) (ReplayFast.packedGroup 2 0x2c3836280b0e047602c382f980b0e07d202c3831680b0e07c602c380b780b0e0d1a02c3819580b0e035e02c380ef80b0e043602c3814280b0e0b4202c3843c80b0e039a02c381f380b0e024602c381c680b0e112e02c381ba80b0e06ee02c381df80b0e010202c3832580b0e0c8202c3817180c72050b04570142c25b40999000d811d800360056))))
def a2 : List (Nat × Nat) := [(4,0x7903901c00d4064030417c0bb05c02b815009c03f01f40f2071030013008003a01800bc05a01f), (6,0x8083901c00d406783201820be05d82b815009e04e02400fc07d03c81c40c004f01d00c005e01f), (11,0xe0066830417c0b805702a413c09c03f01f40e206002000c005e01f), (44,0x38017c0bc05d82e015c09803e81e40e2060027812407403001780b404001f), (51,0x3821abc1fe0ee07003781a80be03f01f40f207103701b00c00540280124078030), (101,0xff05f02f01760a304f027012403a), (125,0x74038b955025c0ae04201b807c03001780b401c004), (265,0x7f83e41e40ee07203781a80c105f028812407e), (278,0x4041dc0e006f03201820be05d82a00fc07d03c81c40dc06002780e806002d), (308,0x4001820be05e02e0122040), (309,0x2020ff07903bc1c80cf05f02f017603a), (318,0x7002a013809003000a004201f), (322,0x70030417c0bc05c02a012206002000b0050018), (353,0x7f83c81dc0e4070035019e0c806082f81760b8054028812409103f01f40f2071030013c09204502000c005e02c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x583a780016031e0005800280026096e000982978002608720009829680026096a0009828c80026086e0009823d800260a520009829a800260d8e00098362800260ea60009808280026020e0009808480026027a000983a0800260efe00098387800260ede00098389800260f4e0009838c800260e42000983da800260e620009839a800260eee00098450800260ab2000983ca800260efa000980048005e0a620017800b80616071e018581c880616069e018581ba8192a002f03e3000bc0fc4002f035f000bc0e34002f03eb000bc0dd4002f0377000bc1da4002f0799000bc05e4002f0127000bc014c002f014f000bc204c033d00098297800260a5a000983a9800260e82000983a58002607e6000981fa80026020e000983bf800260e9e0009809e80026020a0009823d800260b560009829a800260ea20009821c800260d8a0009825b800260d8e0009828c8002607c6000981f68002607d20009811d8002600ce000981d180026030200098006800260c5e04e88002c002c000b074b0002c1d3c000b018f0002c0f8c000b03ed0002c0fcc000b03f50002c0b74000b06910002c1ab4000b07510002c005c000b00050004c1484001304350004c12cc001304b10004c147c001304790004c146c001305270004c134c001306c50004c1b1c001305ab0004c041c0013013d0004c05cc001302130004c148c001305f30004c08ec001305a10004c1a34001301af0004c077c001301d10004c0734001303e70004c1704001301230004c0e34001308970004c0fac001300810004c01f4001306df0004c071c00130179043240016002e00058005800160e96000583a780016031e000581f1800160056000581f98001607ea0005816e800160d2200058356800160ea200058316800160dc20005800480016000a018580978061605ae01858134806160772018580528061605860185820c8061609c20185829f8061602e60185849d80616034e018580ce80616030a01a08161c0294058706e10161c0f8c0587000d0161c054c058706a90161c10f4058701730161c24ec058701a70161c06740587018500d0400160c5a000583a5800160e9e000580c78001607da000580158001607e6000581fa8001605ba0005816f800160d2200058356800160ea2000581f8800160586000581d880016061200058162800160d66000582438001609920005827080016099600058225800160a9a000583a2800160a7e000582d580016128e0005843e800160eae0005808280016020e00058084800160d1a000582ad800160e1e000580d480016035e000580d8800160366000583be800160ede000583ca800160e26000582ac800160f4e000583bb800160e320005839a800160e4200058398800160e5200058395800160e5e00058391800160aaa0005838d800160eea000583d4800160e760005838a800160f36000583b880016000a02e3827a80b8e054a02e3812980b8e12da02e3816d80b8e04b202e3834180b8e075202e3812680b8e0af602e382cf80b8e0c0a02e3830180b8e05c602ed81dc8013205c7003b0171c22c405c7061f015f40016078a000580c0800160b0e0005807d80016016e00058050800160186000583b280016112e000582fe80016000a06ec8162c1d2c058b07510162c1d3c058b06910162c0b0c058b03090162c0ec4058b03f10162c18b4058b018f0162c00ac058b03f30162c0fd4058b02dd0162c0b7c058b06ad0162c09ac058b03990162c120c058b04dd0162c110c058b04450162c130c058b07590162c1304058b053b0162c1524058b05ab0162c251c058b06c50162c21f4058b07570162c0414058b01070162c0424058b068d0162c156c058b070f0162c06bc058b01b10162c06cc058b077d0162c1dbc058b07950162c1c4c058b05590162c1e9c058b07770162c1c64058b07350162c1c84058b07310162c1ca4058b072b0162c1cbc058b07230162c1554058b071b0162c1dd4058b07a90162c1cec058b07150162c1e6c058b07710162c0b1405c704f10171c0a9405c702530171c25b405c702590171c1a0c05c703a90171c093405c7059f0171c181c05c700930171c0c0c05c703bd0171c0bb4052d02c581e280b16030202c582c380b1601f602c5805b80b1601fa02c581e180b16014602c5828980b160ece02c5830f80b1606ea02cc8161c0fc40587002b0161c0b0c058b03990162c1064058b04870162c1384058b053f0162c01ec058b09470162c24ec058b01a7034640b0e07e202c3801580b0e09ba02c3829d80b0e082a02c3804280b0e128e02c3849d80b0e034e068c8004c18b4001300170004c002c0013074b0004c1d3c0013002b0004c0fcc001303f50004c0b74001306910004c1ab4001307510004c0fa40013023b0004c0024058702d70161c09a4058703b90161c09d4058702950161c00340587069f035d40a5608320295827080a560a7e029580b880a561276029580d381a32001b06e10006c1b14001b00cb0006c1b1c001b038f0006c0e44001b03750006c0ddc001b064b0006c0d5c0c81000981e7800260016000983a5800260d5a000983488002607e6000981fa8002605ba0009800b800260c5a00098370800260012000d81f48003607da000d82f980036069a000d83a8800360e9e000d800680a5607620295818480a5605860295830780a560c1a0295830880a560c7e0295821580a560c560295816780a5610e20295815280a5604a6029584b680a56052a02c5817a80b160d3602c5817d809620587074b0161c1d44058703090161c0ec4058706ad0161c18b4058706e10161c0fa4058703e30161c0fb40587023b0161c0e940587026b0161c0fcc058703f50161c0b74058702df0161c1a440587074f0161c1b14058700cb0161c21f4058702c30162c135c058b04eb0162c251c058b02a50162c094c058b096d0162c0cac058b02590162c0ea4058b024d0162c1814058b06070162c0c0c058b02e70162c0ba4058b06410162c192c058b03d90162c0d5c0639) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x71500c2c0b7c030b010900c2c1c3c030b044100c2c1dcc030b007b00c2c1dc4030b076f00c2c1c4c030b07a700c2c1c64030b072100c2c1ca4030b072f00c2c1554030b077500c2c1cec030b079b00c2c16ac030b03f100c2c18b4030b03c500c2c0074030b089d00c2c0194030b00bd00c2c033c030b020500c2c03ec030b00fd00c2c242c030b061f00c2c005c030b03df00c2c05f4030b076700c2c0ba4030b037500c2c1a54030b02cb00c2c0f0c030b03b7046a4005e078a001781f68005e04060017805a8005e07d6001781e180b320013055b0004c064c001301970004c1d9c0013064703c0400160016000583a58001607e6000581fa8001605ba0005816f800160d2200058356800160ea2) (ReplayFast.packedGroup 2 0x30b08fd00c2c23fc030b039b00c2c12fc030b074b00c2c0fcc030b03f500c2c0b74030b069100c2c14dc030b010500c2c1ab4030b010700c2c156c030b077d00c2c1e54030b055900c2c1ddc030b073500c2c1cc4030b072b00c2c1c8c030b071b00c2c1ea4030b))))
def a3 : List (Nat × Nat) := [(2,0x38019a0be05c02b813c09c03f01f40e206002000c005e01f), (4,0x74038b81bc09e02f), (6,0x10007f83901a80cf05f02f017609e04e02480fc03a), (11,0x5f02580be05e02ec16408003e81d00d803c01d00c005a00c), (194,0x74008083fc1c00cf066830417c0bb05702400fc07d03a01c00dc06002800e806002f016807c03a00e), (330,0x3f81c00c8054024010007e03c81c40c004f01800bc04000e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1598397805660e46015982aa805660e36015983ba805660f520159839d8056602aa0159838a805660f3601598004805660f760159811d8056602b2018580c281f0202b3074b00acc0fcc02b3069100acc0fd402b302df00acc0b7402b3002b00acc18b402b305f300acc16ac02b302b500acc0c1c02b306ad00acc041c02b3055b00acc1df402b3079500acc041402b308ff00acc23f402b3010900acc1c3c02b3076f00acc1c4c02b307a700acc1c6402b3072100acc1ca402b3072f00acc155402b3077500acc055402b303e900acc1b8402b303ed00acc0d3402b3079d00acc224c02b3073b00acc1e6c02b3000900acc1eec02b3023b00acc156402b3077700acc1cd402b3073100acc1cac02b3072300acc1c6c02b307a900acc1c5402b301bd00acc0564121d023b8385808ee0772023b81f8808ee07d2023b843e808ee04de023b83c3808ee11f6023b82d1808ee0af6023b80a5808ee04be023b80e3808ee0622023b83d0808ee0fbe023b8379808ee0ff6023b837a808ee0fc2023b83f2808ee0fd6023b837e808ee0ff2023b83ee808ee0fa2023b817e808ee05f2023b83f8808ee0262080080acc002402b308fd00acc1dc402b303b900acc1d2c02b303f500acc0fcc02b3010900acc1c3c02b302b500acc16ac02b303f100acc17cc02b3062d00acc00ac02b3077300acc09d402b3013f00acc007402b3089d00acc0564047700bd011dc033c04770205011dc0f6c047700fb011dc0d24047700fd011dc0f7c0477090b011dc187c002d01bd8183806f60c3201bd819d806f6111608d080acc04fc02b3000900acc156c02b302b500acc1d2c02b303f500acc0fcc02b3010900acc16ac02b303f100acc17cc02b303e900acc18b402b3002b00acc0f1402b3001d00acc227402b300bd00acc033c02b301d500acc081402b300fb00acc03f402b3090b00acc187c02b3001700acc0f7c02b3088b00acc1e0402b3011300acc0564037b01d100dec205c037b058d00dec030c11b9015981f380566037a0159815d8056604c6078e8034c001400d308fd0034c23fc00d303f10034c002c00d3074b0034c0fcc00d303f50034c0b7400d306ad0034c0fa400d3062d0034c1b8400d303ed0034c17cc00d3034d0034c1e7400d3074f0034c00ac00d302df0034c1a4400d307510034c09ac00d3039b0034c11fc00d304bf0034c110400d305410034c14dc00d305ab0034c1b1400d307530034c041400d301070034c042400d3076b0034c1c3c00d3055b0034c1dbc00d3077d0034c1c4c00d307950034c1e9c00d305590034c1c6400d307770034c1c8400d307350034c1ca400d307310034c1cbc00d3072b0034c155400d307230034c1dd400d3071b0034c1cec00d307a90034c1e6c00d307150034c1dc400d300090034c1eec00d301550034c056400d307c10034c168400d301750034c0cac00d307d50034c1c1400d301850034c0c2400d3087d0034c1e1c00d306ef0034c1bc400d3023b0034c095400d307f90034c1bf400d307eb0034c1f9400d306f90034c0b0c00d3090f0034c161c00d302ab0034c026400d302770034c01e400d300d50034c076400d307d90034c23ec00d300c70034c21e400d301cd0034c1bcc00d300fd0034c01a4058b05c10162c242c058b07a30162c098c0f1d02c383a880b0e061202c381d880b0e07e602c381fa80b0e05be02c3834880b0e12da02c3812980b0e054a02c3847d80b0e04b202c383f080b0e002202c3812680b0e0c0a07da8155c1be4055706f10155c0f14055705870155c09dc055707d90155c1f5c055707bf0155c0b540fc1025580ba809560b42025581f48095602420255808e80956112e025580ec80732047703bf011dc02040477007d011dc01fc04770781011dc242c047706ed011dc0d64047702e5018e4061602ea018582d08061611fa018581f88061607d201858015806160ee60185803d80616001e0185849d806160136018580ea80616112e0185843c80616077e0185803e8061607ce01858485806160c3e02bc80acc002c02b3074b00acc0fcc02b303f500acc0b7402b3075100acc18b402b306e100acc001402b3039b00acc110402b306c500acc1ab402b303e900acc0fb402b305f300acc0d3402b3079d00acc09ac02b3074f00acc150402b3075300acc1dac02b3069100acc14dc02b3010700acc041402b308ff00acc12fc02b308fd00acc0b7c02b3010900acc1c3c02b3076f00acc1c4c02b307a700acc1c6402b3072100acc1ca402b3072f00acc155402b3077500acc1cec02b3079b00acc002402b307bb00acc156c02b3077d00acc1e5402b3015500acc1f4402b3047f00acc16ac02b303f100acc00ac02b3018500acc0aac02b3030900acc245402b3087d00acc0ee402b3026f00acc1e1c02b308fb00acc168c02b3057b00acc052c02b3025f00acc1e8402b301c700acc0c4402b306f300acc1f7402b306f500acc1fe402b307e100acc1bf402b307eb03f2405560ab2015580aa8056602b2023b83bd808ee0c76078e80e3c052c038f05a300e3c0fa4038f012100e3c047c038f004900e3c075c039901858005806160e96018583a780616073601858002806160c5a01858370806160a82018583a9806160ed6018581f98061607ea01858348806160a6e01858083806160d5a018580828061605ba0185847f80616097e0185847e8061608820185816f80616021201858387806160ede01858389806160f4e0185838c806160e4201858394806160e5e018582aa806160eea0185839d806160f3601858004806160ab6018583be806160f2a018582ac806160eee0185839a806160e6201858395806160e460185838d806160f520185838a806160ee20185823f806160056018583a8806160ee60185803d80616027e018580c28071e121e01c7830c8071e054201c7816d8071e04ea01c784648071e121601c7807e8071e038e023b814f808ee04aa029c80e3c04fc038f002b00e3c0f0c038f028900e3c0324038f076500e3c013c1129) (ReplayFast.packedGroup 3 0x18582708061609ea018582d08061602ea01858007806161276018582c3806160136009280acc1abc088100698005801a60e96006981f9801a607ea0069816e801a60d5a006981f4801a60c5a00698370801a607da006982f9801a6069a006983ce801a6000a006983a7801a600560069816f801a60d22006983a8801a607e20069847f801a611fa00698034805660d6601598243805660996015982a6805660e8a0159829f80566074a015982d5805660eae0159808280566020e0159808480566056a01598183805661126015982ad805660e1e0159816d805660efa015983b7805660f2a01598389805660ab2015983d3805660eee0159838c805660e6a01598390805660e6201598394805660e56))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x69816e801a60d2200698356801a60ea2006980348061605b20185816b8061604d2018581dc8061602b201858006806160a7e018582a38061608320185815680616054e) (ReplayFast.packedGroup 0 0x698316801a6000a00698005801a60e96006983a7801a60056006981f9801a607ea))))
def a4 : List (Nat × Nat) := [(52,0xe0066830417c0bb05c02b813c09c03f01f40f206002000c005e01f), (170,0x6ec361817c09e01f), (172,0xe006082f81760b104981c00c003a), (222,0x3c81e20e406783341780bb05802b41520a2), (227,0x13008003c81d00a20490228080032014), (298,0x15008003c81d00a204902280c0052026)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2dd0034c1ab400d307510034c01a4024304b70090c14bc024304390090c14d4024306c70090c1b140243012100ecc0e3c03b3039100ecc0dd403b3037700ecc192c03b303570320404860e96012183568048607e6012181fa804860d220121829480486020e0121816e80486020a0121825a80486096e0121821b8048608720121816f80486021201218387804860ede01218389804860f4e0121838c804860e42012183da804860e620121839a804860eee012182ac804860f2a012183be804860a5e01218296804860ea6012183a0804860efe012183cb804860ef20121839b804860e66012183db804860e460121838d804860f520121838a804860ee20121823d804860b560121829a804860ea201218362804860d8e01218295804860e9e012180158048607e2012181cb804860a62012182f980486024201d98310807660c4e01d983178076609d201d9813b80766048e01d9826a807660b4201d980ba807660b0e01d980ec8083610f2020d80e68083607ce020d809180836071a020d804980836041a023a80ecc13a403b304d500ecc161c03b3043700ecc12d403b3052d00ecc076404e701db0139c21cc04e708830139c020404e7007f0139c028404e700a304344091e10fa024781838091e111e024781578091e1112024781908091e0772024781398091e0c960247844c8091e048e02a3817480a8e04a202a3836480a8e060602a383058197204ef04e9013bc14c404ef05f3013bc1d2c04ef03f5013bc0fcc04ef0109013bc16ac04ef052f013bc14b404ef0753013bc14d404ef074f013bc103404ef007b013bc04fc04ef001d013bc227404ef01d5013bc081404ef023b013bc0e3404ef03e7013bc21e404ef058d013bc163c04ef08dd013bc233404ef03c3013bc0edc058d01218295804860a6a012181cb804860a62012182f98048607e2012183a5804860ea2012181838048608f6012182d58048607e6012181fa8048605ba0121829780486087201218362804860d5a0121825b804860d8e01218348804860a52012183a78048600560121816f8048605460121826a8048602ea012181558048607620121843e80486024202778161809de07720277803c809de12b604608090c1d2c0243074f0090c00ac024304390090c12dc024307510090c0fcc024303f50090c0b7c0243087d0090c1e1c024306ef0090c1bc4024305350090c0e5c024303f10090c0c1c024303410090c0d0c02430121013bc0aa409d1012183a5804860d2201218294804860a620121826a8048602ea012181f98048607ea0121816e804860a6a012183a8804860a5e0121821c804860d8a01218356804860e9e01218296804860ea60121808380486020a0121825a80486096e0121821b8048605be01218084804860e1e012183b7804860e26012183d3804860e3201218390804860f6a01218398804860e6a012183bb804860ab2012183ca80486113e012183638048607da012182f980486069a012183ce804860f76012183a0804860efe01218450804860faa01218382804860b42012183be80486078a012182c38048604ee012183eb804860dee012183f1804860fd20121837d80486023a012183fb804860ff201218381804860dfa012183e9804860fd6012183f6804860f72012183de8048601fa012183cf8048602fa01218286804860ed20121830f8048605d2012181ba804860fce012183ff804860dd60121841b804860b92018a808ec05d4023b05a1008ec0484023b011d0162c024c058b01d900e640b0e060e02c3844c80b0e05e602c3817780b0e069202c3818180b0e0c9e032c8155c14c4055704d50155c05d4055705a10155c00ac0557040d0155c01ec0557000f0155c24ec0557009b0155c0754055708970155c21e4055703bf0155c01f4055703e70155c14340557061f015e40a8e0a6a02a381cb80a8e0a6202a382f980a8e07e202a383a580a8e0d5a02a381f980a8e07ea02a3834880a8e0a5202a3808380a8e05ba02a3808280a8e096a02a3825b80a8e086e02a3821c80a8e05be02a3808480a8e0e1e02a383b780a8e0e2602a383d380a8e0e3202a3839080a8e0f6a02a3839880a8e0e6a02a383bb80a8e0ab202a383ca80a8e0efa02a3829780a8e0a5a02a383a980a8e0e8202a383bf80a8e0f2e02a383bc80a8e0e6e02a3839980a8e0f6e02a3839180a8e0e3602a383d480a8e0e2a02a383b880a8e0e9e02a3845080a8e0ea202a3818380a8e08f602a382d580a8e0d8a02a3836380a8e037a02a3827480a8e054602ab843e80aae111e02ab815780aae111202ab819080aae067e02ab81dc80aae0c9602ab844c80aae07ba02ab817480aae06ea02ab81d680aae04a202ab834a80aae060602ab81c680aae0eca02ab81e180aae0c8602ab802780aae119602ab83c980aae11de02ab803880aae11b206d68151c10340547007b0155406f6054601bc8155c1d2c0557074f0155c10340557013f0155c14c4055705f30155c0fd4055703f30155c0424055705ab0155c14bc0557052d0155c1d4c055705350155c0f140557001d0155c2274055701d50155c08140557023b0155c0e34055703e70155c21e40557058d0155c1674055708dd0155c1434055703c30155c187c0599023b81f6808ee07d6023b81ba808ee0406023b80be81da200d300050034c002c00d3074b0034c1d3c00d3002b0034c0fcc00d303f50034c0b7400d306910034c1ab400d307510034c18b400d306e10034c01a404770185011dc0b64047702d7011dc09a404770159011dc0ee40477000d011dc121c047704c9011dc132c0477044b011dc15340477053f011dc151c04770419011dc16ac04770107011dc042404770307011dc224c047702ad011dc0a9c047704e1011dc13d40477000f011dc24ec04770587011dc00740477009b011dc02f4047708dd011dc02cc047700a1011dc028c047703df011dc0d2c047703db011dc225c04770081011dc01fc10d1018580c2808ee0aa2023b81d08151a030b039b00c2c0e640a85) (ReplayFast.packedGroup 3 0x1218391804860f620121838d804860e62012183d4804860e6a0121838a804860eee01218450804860ee2012182ac804860f2a0121844f80486024201d983198076609ce01d980ec808360562020d81a380836068a020d819a808360c9a064a80ecc03f403b3074b00ecc0fd403b303f300ecc042403b3010700ecc147c03b3043300ecc12c403b3002b00ecc102c03b3007b00ecc04fc03b3089d00ecc01cc03b300cf00ecc01b403b3006f00ecc032403b300c700ecc010403b3004f00ecc028c03b3008b04344048605b20121816b8048604d20121815680486054e012181dc804860816012183e08048609ce012180078048600fa096a8034c001400d3000b0034c1d2c00d303f30034c0fd400d3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x121828f8048608f20121828d804860a4e0121828e804860d8a01218363804860ea60121808280486020e0121808480486073601218183804860426012183a0804860efe0121838780486123e012181c7804860a46012183cb804860ede01218285804860b3a012183bc804860e260121839b804860f4e01218399804860e32012183d9804860e42) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x580158001607e6000581fa8001605ba0005816f800160d2200058356800160ea200058002801a600d20121848c804860a420121821a80486096601218258804860866) (ReplayFast.packedGroup 0 0x160016000583a5800160e9e))))))
def a5 : List (Nat × Nat) := [(2,0x1c00cd05f02e015c09e04e01f80fa06002000c005e01f), (142,0x3e015008003c81d00a204902280c0052024), (194,0x4041c00c103f01e00e0060), (222,0x1e40f1072033c19a0bc05d82b41520a2), (285,0x1d58e5a17c07f83ec17608003e81d007802d), (291,0x3c81e20ee07203801bc0cf06683141800b8054829014409e04e0248122084), (353,0x7c03c41dc0e4070037819e0cd06403141800b0054027813809104701c00d0020)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35703204012e000a004b80058012e0e96004b83a78012e0056004b81f98012e07ea004b816e8012e05be004b83488012e0d5a004b83a88012e0c5a004b83708012e00960069816c801a605ae00698134801a607720069813a801a600d2009782438025e0992009782268025e0996009782258025e0a9a009783a28025e0a7e009782a98025e0832009783ab8025e020a009780838025e0212009782ad8025e0e1e009783be8025e0ede009783ca8025e0e26009782ac8025e0f4e009783bb8025e0e320097839a8025e0e42009783988025e0e52009783958025e0e5e009783918025e0aaa0097838d8025e0eea009783d48025e0e760097838a8025e0f36009783b88025e01fa009782a38025e00120097819c8025e060e009784498025e055a009781538025e0696009782708025e09ea009781ed8025e0b0e009780078025e1276009782d38025e003a0097846e8025e0136009780678025e012e00c38061803ea01fb074b007ec0fcc01fb03f5007ec1a4401fb06ad007ec0b7401fb062d007ec01a401fb053f007ec041c01fb0105007ec132401fb04cb007ec112c01fb044d007ec0b7c01fb0109007ec1c3c01fb076f007ec1c4c01fb07a7007ec1c6401fb0721007ec1ca401fb072f007ec155401fb0775007ec1cec01fb079b007ec153401fb06e1007ec1d1401fb0757007ec156c01fb0553007ec03f4024303db0090c05bc024301630090c04bc024307810090c2424024306550090c0d9c024303530090c0dc40c8100fd83a5803f60d2200fd8052803f6031e00fd8225803f6089a00fd8264803f6099600fd81f9803f607ea00fd816e803f60a7e00fd8082803f60d5a00fd8083803f60a9a00fd8316803f60dc200fd83a2803f60eae00fd82ad803f60efa00fd83ca803f60ab200fd83bb803f60e6a00fd8398803f60e5600fd8391803f60e3600fd83d4803f60e2a00fd83b8803f6021200fd820c803f6005600fd816f803f601fa0121827a8048605420121827080486001e0121849d8048601360121844b80486077e0121803e8048600fe0121828b804860dda0121830f8048604c202be807ec0f8c01fb044b007ec113401fb04c9007ec132c01fb074b007ec0fcc01fb03f5007ec0b7401fb0691007ec14fc01fb0105007ec1ab401fb0107007ec153401fb06e1007ec1d1401fb0757007ec156c01fb077d007ec1e5401fb0559007ec1ddc01fb0735007ec1cc401fb072b007ec1c8c01fb071b007ec1ea401fb0715007ec1dc401fb02df007ec042401fb070f007ec1dbc01fb0713007ec1e9c01fb0719007ec1c8401fb0729007ec1cbc01fb0555007ec1dd401fb073b007ec1e6c01fb0419007ec154c01fb089d007ec033c01fb01a7007ec03ec01fb01a1007ec03f4024303df0090c05ec024305170090c1d9c0243061f0090c0dbc024303810090c0b34024302cb0090c0c4c0243028d0090c0edc04d900698006801a60c1e00698308801a60892006981b680b2a0097000b0025c18b4009706e10025c00140097074b0025c1d3c0097002b0025c0fcc009703f50025c0b74009702df0025c1a44009706ad0025c1d44009703f10025c24a4009708f50025c063c009700690025c121c009704c90025c1134009704cb0025c1534009707450025c14fc009705530025c1d5c009701050025c041c009701090025c0e740097055b0025c1c3c009705510025c1df40097076f0025c05bc009707950025c1c4c0097068d0025c1564009707a70025c06a4009701af0025c06cc009701df0025c1ddc009707190025c1cd4009707210025c1cc4009707290025c1cac0097072f0025c1c8c0097004b0090c15540243071b0090c11a4024307750090c1ea40243073b0090c1c540243079b0090c1dc40243012100adc0ec402b7030900adc21f402b708f700adc25b402b7026f00adc138402b704f500adc168402b7058700adc169c02b700fb00adc21fc02b700c3043940486089a012183b8804860a7e012180b7804860d1a012180d3804860e1e0121809e804860056012183b98048600f60121844e8048600660121814a8048609ea012181d680486067a06928034c002c00d3074b0034c1d3c00d300050034c24a400d3018f0034c23d400d303f10034c18b400d306e10034c00ac00d303f30034c0fd400d302dd0034c0b7c00d306910034c1ab400d307510034c0e5400d303990034c121400d307430034c14f400d3054b0034c131400d304490034c131c00d3054f0034c1d5c00d301050034c041c00d301090034c05bc00d3055b0034c1c3c00d3068d0034c1df400d3076f0034c06a400d301af0034c06cc00d301df0034c1e5400d307130034c156400d307a70034c1ddc00d307190034c1cd400d307210034c1cc400d307290034c1cac00d3072f0034c1c8c00d305550034c1c6c00d307750034c1ea400d3073b0034c1c5400d3079b0034c1dc400d300690090c0ec4024303090090c21f40243004b0090c1a04024308f70090c24fc0243096d0090c09bc024307c10090c169c024300fb0090c1684024305870090c21fc024300c304394012e076a004b803c8012e0b46004b82bd8012e0296004b802580486039e012181d9804860076012181f3804860f9a0121830f80aea00d300050034c23d400d303950034c112400d304c50034c131c00d3000b0034c1d2c00d303f30034c0fd400d302dd0034c1a4400d3053d0034c041400d306ad0034c041c00d3054b0034c18b400d306e10034c1d0c00d307570034c156c00d3077d0034c1e5400d305590034c1ddc00d307350034c1cc400d3072b0034c1c8c00d3071b0034c1ea400d307150034c1dc400d302df0034c042400d3070f0034c1dbc00d307130034c1e9c00d303f10034c24a400d3074f0034c0e6400d3054f0034c05bc00d3068d0034c06cc00d301a70034c04f400d304850034c063c00d3002b0034c1dcc00d3007b0034c227400d3093b0034c00cc00d300310034c1f1400d306710034c0eb400d303a90034c0a8400d3015b0034c03f41221) (ReplayFast.packedGroup 3 0x6980d3801a6036a006980ef801a60f6e00698390801a60e46006983da801a60e3600698398801a60f520069839a801a60e2a00698450801a60ee2006980348025e06120097843e8025e012e00c380e98030e0b220662804bc051c012f0119004bc1e4c012f0133004bc190c012f03cd0181401a60c6200698206801a600f60069844e801a6127600698019801a609d20069826a801a6075a0069800a801a6067a0069830c801a605320069814481d92009700050025c002c0097074b0025c0fcc009703f50025c0b74009706ad0025c1d440097004b0034c148400d304350034c149400d304b30034c149c00d306c50034c1b1c00d303950034c0e3c00d303910034c0da400d3036b0034c192c00d3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x698299801a60d8e00698362801a60ea600698082801a6020e00698084801a60c62006981b6801a6071a006983a0801a60efe00698387801a6001a006981f3801a606be006983cb801a60ede006981f8801a6072600698298801a60ef200698389801a60a560069839b801a60f4e006980c7801a6027a006980b7801a60d1a00698399801a60e32) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5816f800160d2200058356800160ea2000580028012e00960069825b801a60a5e0069821c801a60a5a0069825a801a60a320069821b801a608f600698294801a60a6a) (ReplayFast.packedGroup 0 0x160016000583a5800160e9e000580158001607e6000581fa8001605ba))))))
def a6 : List (Nat × Nat) := [(2,0xe006682f81700ae04f02700fc06002000c005e01f), (97,0x5e01f008003c81d80d0058)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf82fe802fe00c600bf83ca802fe0ab200bf805f807de0b5a01f78498807de02a201f78027807de0d4201f7803b801ba017f055f005fc0434017f0763005fc1ddc017f076f005fc1cd4017f0713005fc1d7c017f07a7005fc1ca4017f0721038c4018e0e82006383be8018e0f0a0063832381da2003f05ab000fc08dc003f0103000fc0fbc003f03c5000fc0604003f0587000fc07dc003f005b000fc0834003f057d000fc007c00c7010d0031c02cc00c700bf0031c030400c702290031c018c04e7006b0139c1b3c04e702170139c171c04e705c504354083610aa020d82d58083607da020d82d6808360afe020d80a8808360bf6020d80fe808360412020d8105808360422020d80318083600d6020d8063808360032020d82b5821a203ef018100fbc0f1403ef05ab00fbc08dc03ef010300fbc0fbc03ef01d900fbc15f403ef001f00fbc043403ef00b300fbc02fc03ef00c100fbc08a403ef006100fbc01b403ef06cf00fbc085c03ef05c700fbc171410d501d9842a807660b5601d981f6807660b5a01d982bf8076602a201d982fd8076603fa01d9810480766041601d98108807660d4201d9803680766018e01d982b5821a202ef05d700bbc0f6c02ef05ab00bbc12e402ef043b00bbc14e402ef03ed00bbc0fbc02ef03c100bbc245402ef017700ecc073c03b303b900ecc09bc03b301e100ecc118c03b3021900ecc089403b3023300ecc01bc03b3006d00ecc1b6c03b3005300ecc00f4108501d381f78074e0bba01d382ef8074e042e01d381158031a039f03db00e7c218402ed000783a88001e0612000781f18001e0d22000783a78001e000e06dc8025c08dc009701030025c0fbc009701ad0025c08bc009701b30025c1b3c009702170025c0324009700c70025c0fac009703c30025c0b34009702c90025c187c009703b70025c143c009700ef00354001e0762000781ef8001e0302000782758001e12da000781298001e054a000782318001e04b20007814b8001e0536000783498001e0752000781de8001e07860007826b8001e0192000782cf8001e01aa00928000c002c0003074b0000c1a44000300690000c11f4000305ab0000c12e40003043b0000c12ec000305390000c0014000302370000c0f8c000303ef0000c18b4000303ed0000c1acc0003074f0000c06640003015d0000c040c0003002b0000c0fd4000303f30000c02940003004b0000c103c000301ef0000c19fc0003019d0000c067c000304eb0000c0f6c000305d70000c0f7c000301790000c03f4000304d70000c0594000300010003c001c039f010d00e7c24e4039f003100e7c014c039f007300e7c0884039f086b00e7c01b4039f05c5010b400060bae000180bc8000602ca0001842a800060b560001836c800060afe000180a880006039e00018018800060066000180008074e002a093080e7c0194039f007300e7c033c039f06a100e7c01b4039f00c700e7c15ac10d100fd81e0803f6054200fd8349803f60c3200fd816d803f6114e00fd8140803f6048a02748034c001400d302370034c0f8c00d3000b0034c0fbc00d3062d0034c0fb400d306b30034c1b8400d3074b0034c1d3c00d301990034c057400d301030034c00ac00d303f30034c0fd400d302dd0034c0b7c00d306910034c1ab400d307510034c041400d301070034c042400d3013d0034c1c3c00d300fd0034c01a4039f012100e7c19fc039f019d00e7c067c039f017300e7c058c039f012500e7c0f7c039f017900e7c073c03a7086f02544073e061201cf81d88073e0e1e01cf80818073e10fa01cf80ad8073e04a601cf83498073e12da01cf81528073e04b201cf814d8073e050a01cf82138073e094a01cf826d8073e049a01cf81e18073e00f201cf81d38073e121a01cf8027821a202b704a700adc10a402b704ef00adc1dbc02b7075300adc1c4c02b7074100adc1e9c02b707c500adc1c8c02b7072b00adc1cc402b7073500adc1ddc02b7055900adc1e5402b7077d00adc1e1402b7064703b4404860e96012181f98048607ea0121808380486020a0121811b804860206012181f780486035a012181178048603660121836780486042e0121836580486019201218063804860be2012181f58048603c6012180f0804860bc2012181e1804860592012181db8048600d6012182ba804860b8a086a807ec08dc01fb03e3007ec11b401fb041f007ec120401fb046f007ec1dbc01fb0753007ec1e2c01fb0741007ec1ea401fb071b007ec1c8c01fb072b007ec1cc401fb0735007ec1ddc01fb0559007ec1e5401fb077d007ec025c01fb019d007ec067c01fb0163007ec05e401fb0785007ec191c0ed1009783be8025e0e820097811b8025e07de009781178025e0366009783678025e042e009780638025e03c2009782f08025e0ed20097832381e1200d3000b0034c1d2c00d3074f0034c04f400d303f30034c0fd400d301070034c001400d302370034c0f8c00d303ef0034c18b400d303ed0034c1acc00d301990034c057400d301030034c00ac00d3004b0034c19fc00d3019d0034c067c00d303db0034c058c00d301250034c0f7c00d301790034c05cc00d300fd0034c07dc00d300970034c01a4024306130090c1854024302a1014e403f604fa00fd8252803f609b600fd8201803f610a600fd8018803f600e600fd8067803f600de00fd8064803f6009e00fd81e1802ba012f000b004bc18b4012f06e1004bc1d2c012f074f004bc0014012f0199004bc0574012f0103004bc00ac012f06ad004bc0f04012f01f7004bc01a4012f02a1004bc1864012f0693004bc2344012f0287004bc09ec114d00698202801a6094e00698277801a6006200698429801a600e600698067801a600de00698064801a6009e006981e1802ba009702370025c040c009703ef0025c06b40097022f0025c06cc009706cf0025c085c009700c90025c031c009703eb0025c0f0c009702cd0025c0b240097061f0025c0edc0097006f0025c01ac0097007b0025c03bc0811) (ReplayFast.packedGroup 3 0x7000fc074c003f06e1000fc14e4003f0753000fc11f4003f06ad000fc0fa4003f0177000fc135c003f001f005fc0f74017f01e1005fc192c017f0219005fc08ac017f00c7005fc0efc017f007d005fc143c017f061f005fc0d540579001f80058007e0e96001f83488007e09ae001f83a78007e0056001f80028007e0206001f80ae8007e0332001f811b8007e03a6001f81f98007e0bae001f825d8007e0ea2001f81fa8007e05be001f843e8007e0612001f81d88007e08fa001f82d58007e0972001f821d8007e0a72001f816e8007e0d5a001f81e78007e10aa001f800f802fe09d600bf84b6802fe04a600bf8152802fe08c600bf812c802fe00f200bf82bd802fe075200bf8126802fe074e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1831680006000a000181f78000607c60001811b800060002000780038007e074a02688003c002c000f074b0003c1d3c000f002b0003c0014000f01030003c0574000f01990003c08dc000f062d0003c01a4000f00010003c0fbc000f03ed0003c1acc000f06910003c12ec000f07510003c0fcc000f03f50003c0b7c000f087d0003c012c000f) (ReplayFast.packedGroup 0 0x607da))))
def a7 : List (Nat × Nat) := [(0,0x7003341820be05d82e015c09e04e01f40e206002000c005e01f), (37,0xb883801900be05e02ec15c09e03f81f40e206e030017809003a01800bc03e00e), (49,0xeac70307201a80cc064), (75,0x1d58e0617107202b80fe07d03881b80c805e01f00c005e00e), (126,0x1d80e807003341820be05e02e015a0a905102781380920480100058020), (144,0x17105f02f01760ae04f01fc0fa071037017809203a01800bc03e00e), (173,0xaa60f207203801a80ac05102480d406603201800a802c), (231,0x7803901a80d20660320120050022), (233,0x2b810007f03701a40ce05e01f00c005e00e), (236,0xae04f027010007d03901b80d806a03301900bc04c024011407c030017808804001f00e804801c004)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47300c1c0a9c0307033b01064053e07da014f83168053e0b56014f80ff8053e029e018380c1809ee0772027b803d809ee11da027b816d809ee054e041080c1c1d2c030703f500c1c0fcc0307010900c1c04140307006f00c1c01b4030703b700c1c15dc0307005d00c1c15ac030702cf00c1c234c0307084b00c1c187c0307004502044023e0016008f83a58023e07e6008f81fa8023e05ba008f80828023e0d5a008f80838023e0c5a008f83708023e0e9e008f80028023e017e008f83a98023e0e82008f83bf8023e0f2e008f83bc8023e0e6e008f83998023e0e5a008f83928023e0e3a008f80848023e07de008f81f68023e02ee008f80008023e0d66008f80cc8023e02ba008f80818023e0056008f816f8023e011e018381ec8060e0b9e018383d58060e04ee018380c1809ee08fe027b83c6809ee04f6027d81dc809f605b6027d815a80b5a04f703fb013dc107c04f7093b013dc01a404f70471013dc09cc08e5018380008060e0c5a018380c1809ee0772027b803d809ee05b6027b816b809ee056a041080c1c002c0307074b00c1c1d3c0307002b00c1c00140307010300c1c05740307019900c1c02fc0307008f00c1c09dc0307062d00c1c1b84030703ef00c1c0fb40307017700c1c1ab4030703d900c1c192c030701d300c1c044c030703f500c1c0fcc0307010900c1c041c0307010500c1c00040307075100c1c060c04f70215013dc24ec04f708d3013dc136404f703ad013dc007404f70335013dc133404f702a7013dc0a2c0535021582e78085607b2021581fb8085608060215804080856018e021580698085601aa0215840d8085600de0215803680856112e021582e28085600a602158027808560ace084a80c1c16ac030703d900c1c192c030702e900c1c173c030703ed00c1c18b40307002b00c1c0f3c0307027300c1c04d40307013f00c1c00c4030708d300c1c000c0307012300c1c0eb40307001500c1c0074030704ed00c1c10a40307030700c1c224c0307033500c1c0ab40307083100c1c224403070183010ac0bd4042b04f1010ac0f54042b05f3010ac06dc042b01fd010ac08540185027781f7809de044202778067809de042e027782f08031a026b03f7009a409ce0c5a0273830c809ce054208d08100c2274040300cf007d404d607b201358325804d60226013582e7804d60332013580ae804d60206013581f7804d6005601358208804d6060e01358449804d6066a01358156804d611220135816d804d6082a0135813a804d60be6013580db804d6076a0135810b804d6117a01358112804d604620135840a804d6009e01358036804d611b601358061804d6011a01358412804d60766013580a38011a017f03ed005fc0664017f015d005fc040c017f03ef005fc00ac017f05ed005fc17bc017f05f1005fc104c017f0481005fc085c017f007b005fc16ac017f0221005fc08cc017f08bd005fc234c017f005d01004023e0016008f83a58023e07e6008f81fa8023e05be008f80848023e0e1e008f80838023e020a008f80028023e07de008f83168023e0dc2008f81f68023e02ee008f80008023e0d66008f83a78023e0332008f80818023e0056008f816e8023e0d5a008f83a88023e0ea6008f80318023e0f2a008f82ac8023e0eee008f839a8023e0e62008f83958023e0e46008f838d8023e03ee008f82d58023e017e008f8047804d607fe01358252804d60d960135803d804d6019e093a8047c1d2c011f03f30047c0fd4011f02dd0047c0414011f06ad0047c041c011f07530047c018c011f07950047c1564011f07770047c1cd4011f07310047c1cac011f07230047c1c6c011f02df0047c0424011f070f0047c0fbc011f062d0047c05dc011f06b30047c0664011f015d0047c040c011f002b0047c0f3c011f08570047c1ea4011f00070047c1c54011f03070047c224c011f02290047c01ec011f013f0047c023c026b0125009ac046c026b0031009ac01cc026b01350139c01bc04e701330139c014c04e7004f0139c0f340b5d022981fb81dca011f074b0047c0fcc011f03f50047c0b74011f01050047c1ab4011f01070047c1d4c011f00630047c1e54011f05590047c1ddc011f07350047c1cc4011f072b0047c1c8c011f071b0047c0fbc011f062d0047c05dc011f07a90047c1c54011f06b30047c0b7c011f01090047c1c3c011f00070047c040c011f06910047c023c0453015b0114c0a9c0453033b0114c2244045303490114c0cb4045306470114c0834045303c30114c0a240453090d0114c1974045305770114c013c045303a7043440836053a020d831180836059a020d81678083607d6020d832280dea011f08510047c0574011f01030047c00ac011f008f0106c0834045305750114c0fdc0453006d0114c01cc1275020d82c380836078a020d8387808360056020d83b98083600d2020d800e80836001e020d8039808360136020d846e8083600da020d844b808360142020d82b5821a203ef046d00fbc107c03ef07a900fbc1e2c0edd0177830a805de0c2e01778324805de059a01778167805de07d60177832280dea017f062d005fc0664017f0103005fc00ac017f00bf00bbc0ffc02ef04bd00bbc1b2c02ef007b00bbc04fc02ef01bd00bbc033c02ef003300bbc0074094d00bf83a9802fe00c600bf83ca802fe0ab200bf83bb802fe0e6a00bf8398802fe0e5600bf8391802fe0e3600bf81e0802fe0e1e00bf8316802fe10a200bf83d4802fe0e2a00bf8003802fe055a00bf80de802fe05b600bf80ad802fe0772008f80cc8023e02ba008f80158023e003e008f80348023e07ee008f800e8234a00d3070f0034c1dc400d307730034c04fc1139001f80818007e07de001f80398007e0442001f80678007e00da001f810b8007e018e001f82b58007e01de001f81df8023a000f043f0003c1dac000f076f0003c156c000f07130003c1e9c000f07190003c1c84000f07290003c1cbc000f05550003c1dd4000f073b0003c1e6c000f07670003c191c0f01) (ReplayFast.packedGroup 3 0x713005fc1e24017f07a7005fc1c64017f0721005fc1ca4017f072f005fc1554017f0775005fc1cec017f079b005fc02fc029f00d300a7c08ac029f006d00a7c085c029f06bd00a7c00ec029f003d00a7c0f9c039100bf8081802fe07de00bf8064802fe018e00bf807d802fe014200bf83ab802fe10d200bf83ac802fe0ad600bf835e802fe044a006c8047c0004011f03ed0047c002c011f062d0047c1b84011f074b0047c1d3c011f00050047c0664011f015d0047c040c011f03ef0047c00ac011f00bf0047c023c029f05d300a7c0f74029f01e100a7c0864029f022500a7c0884029f022b00a7c08cc029f00c900a7c031c029f03c300a7c028c029f00ab00a7c1794029f014f00c1c11fc0307))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x14f83878053e0206014f81e08053e037a014f80ad8053e017e014f82ba8053e0ac2014f82218053e0836014f80368053e0b46014f803a8241a017f0753005fc018c017f0795005fc1564017f0777005fc1cd4017f0731005fc1cac017f0723005fc1c6c017f07a9005fc1c54017f0865005fc1c3c017f0103005fc0fbc017f076f005fc1dc4017f) (ReplayFast.packedGroup 0 0x53e109a))))
def a8 : List (Nat × Nat) := [(3,0x1d58aa60f007203801a80a204901c00d406603201800a8022), (15,0x93044415c09e04001fc0dc06602f00c005e028011008003e00e), (52,0x57e0880248120084027812406002d010004801c004), (71,0x1c00cd06082f81760b8057027813809004001f40c004902000c005e01f), (95,0x3e01e40e4070035015c0a204f026012408404001fc0fa07203701a80cc06403001780a803001780b404402000f804801c004), (154,0x1e40e4070033c19a0c105f02f01700a9051027813809004001fc0fa070034019c0c004f024810005e02000f8074020004), (167,0xf807903c41c80e006a033c19a0bc05d82b81520a204f026012408404001fc0fa07203701a80cc06403001780a8030017808804001f00e804001c004), (187,0x7f03f01e40be05e02ec14603a), (251,0x2e8154c1c00a204e02480c001c), (256,0x74038b955015c09004201b80a004901f00c005e02d010004401c004), (262,0xfe07e03c81d80ea05f02f01760b005682a807402c), (266,0x1c00ae054027812007203701a00ce06002f015008c03e01800bc04001f00e804001c004), (276,0x15f8aa60e004902400c0010), (313,0xf2073039019a0c105d82b41520a2), (315,0x44415c08003f81b80ce05e01f00c005e00e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27b8051809ee059e027b8275809ee0c46027b8153809ee0676029c8105c06640417015d0105c040c041703ef0105c00ac0417027d0105c0edc0417020b013dc08ac04f70219013dc085c04f703eb013dc070c04f702cb013dc187c0a1d020b80648082e018e020b81e18082e0116020b81678082e0c3e050e802ec103c00bb05ab002ec12e400bb043b002ec14e400bb03ed002ec040c00bb03ef002ec1d2c00bb03f5002ec0fcc00bb05f9002ec043c00bb05d9002ec042c00bb0209002ec034c00bb022b002ec033c00bb0211002ec01bc00bb006d002ec085c00bb01fd002ec014c00bb004f002ec0174041705c50105c00dc041705670425408260e96020981f9808260bb2020982fc808260b56020981f6808260c5a020980818082607de0209806480826018e020981e180826077e020980ec808260416020981128082604060209810b8082607d602098166808260c460209830f808260a1e020980dd8082600fa0209829d8082609ae0209819380826055a028680ecc1d2c03b303f300ecc0fd403b3010b00ecc043c03b304b900ecc10ec03b3053900ecc01bc03b3006d00ecc0edc03b3005300ecc013c03b3056b00ecc0b3c03b3084b00ecc187c03b300450287402fe020600bf81f7802fe0e9600bf81fa802fe07e600bf8428802fe10ca00bf805f80766003601d982b280766021a01d9801b8076600e601d9811080766019e01d9800f8076600da01d9810b807660d7a01d980638076600fa01d981f3807660b8a01c8805fc218c017f0855005fc16ac017f03ed005fc1d2c017f03f3005fc16b4017f01d9005fc15fc017f0151005fc24bc017f001d005fc0184017f0077005fc0344017f0209005fc01bc017f00c9005fc1b6c017f03b7005fc0f0c017f03eb01644023e0016008f80028023e07de008f83168023e0dc2008f81f68023e02ee008f80008023e0d66008f83a58023e0e9e008f80cc8023e02ba008f80818023e0056008f81f98023e07ea008f816f8023e0ea2008f8047802fe061200bf843e802fe030600bf805f809ee03c2027b810c809ee0446027b8113809ee0456027b8119809ee0192027b81e1809ee0146027b82f2809ee04f60295823f80a560da20472813dc09a404f703b1013dc0fb404f705ab013dc080c04f70591013dc165c04f70595013dc17cc04f70943013dc25b404f70253013dc0a9404f7095d013dc07c404f70685013dc096404f704d9013dc01e404f703a9013dc1a5c0125018381348060e07de018382f68060e0bde018382a08060e042e018381588060e0742018381188060e05b6018382a48060e10f2018381378060e0b460466805fc18b4017f008f005fc09a4017f000b005fc1d2c017f03f3005fc0fd4017f02df005fc0424017f070f005fc041c017f0105005fc0014017f03ef005fc1b84017f03ed005fc05dc017f0001005fc1acc017f074f005fc0664017f015d005fc040c017f002b005fc0b74017f06ad005fc1d4c017f00bf00c1c11fc030701f700c1c0ac4030703a100c1c1c6c030702db00c1c120c0307072300c1c09bc030705f300c1c1cac0307044f00c1c1cc4030705a300c1c052c0307073500c1c1ddc0307055900c1c1e540307006300c1c074c030701b700c1c073403070231010b402fe0ea600bf83a5802fe07e600bf81fa802fe05be00bf8084802fe0e1e00bf8083802fe020a00bf81f7802fe0c5a00bf81f6802fe02ee00bf8359802fe0e9e00bf80cc802fe02ba00bf8081802fe005600bf816e802fe0d5a00bf805f8060e07720183802d8060e122a0183816d8060e05620183825e8060e000e0183826c8060e07b2018380898060e03a6018380408060e018e0183840d8060e01a6018381f38060e0386018380358060e0a22018381d98060e0c3e02ba805fc18b4017f0269005fc1d2c017f03f5005fc0fcc017f0109005fc041c017f0105005fc0fbc017f03ed005fc05dc017f06b3005fc1d3c017f0199005fc0574017f0103005fc00ac017f02dd005fc0b7c017f0691005fc1ab4017f0751005fc053c017f00bf00c1c0f640307011300c1c074c0307064b00c1c060c04f703a1013dc09f404f70577013d409f60332027d80ae809f60206027d81f7809f60056027d845e809f600de027d82f0809f601a600c6813dc040c04f703ef013dc0edc04f70053013dc013c04f701ff013dc08ac04f70219013dc085c04f703eb013dc06dc04f701c3013dc0b2c04f7061f0289407fe0e9601ff81fa807fe07e601ff8084807fe020a01ff8064807fe018e01ff81e1807fe011a01ff8164807fe109601ff81bc807fe07a2064080c1c0f640307075300c1c1c3c0307010300c1c10fc0307076b00c1c1dbc030706c100c1c1c4c0307079500c1c1e9c0307055900c1c1c640307077700c1c1c840307073500c1c1ca40307073100c1c1cbc0307072b00c1c15540307072300c1c1dd40307071b00c1c1cec030707a900c1c1e6c0307071500c1c1dc40307018300ffc136403ff008100ffc031c03ff081b00ffc034c03ff03e700ffc070c03ff006d00ffc144403ff03b300ffc187c0575018383a98060e0ed60183821f8060e122a018381398060e04de018382768060e08ca0183807d8060e01a6018380378060e00da018380298060e009e0183801c8060e007a084a80a7c18b4029f019900a7c0574029f010300a7c0fbc029f002b00a7c160c029f04bd00a7c1b2c029f090d00a7c0e84029f022b00a7c0edc029f04c100a7c0864029f021700a7c06ec029f03eb00a7c12bc029f061f0165402fe0b5600bf83a9802fe10fa00bf8316802fe04d200bf8184802fe076200bf8387802fe033200bf80ae802fe020600bf8015802fe000e00bf8158802fe074200bf816d802fe04de00bf80a7802fe017e018380ad8060e110e018384ae8060e0752018381268060e0786018381d38060e121a018382bb8060e009e0868805fc040c017f00bf00c1c15d40307057300c1c15e40307042700c1c110c0307006d00c1c161c030705f300c1c16841015) (ReplayFast.packedGroup 4 0xbb000b002ec001400bb03ef002ec18b400bb06e1002ec0fb400bb0177002ec000400bb06b3002ec1d2c00bb074f002ec066400bb015d002ec040c00bb002b002ec0fcc00bb03f5002ec0b7400bb02df002ec1a4400bb06ad002ec1d4400bb03cf002ec023c00bb047d002ec14e400bb0537002ec12e400bb05ab002ec0c1c00bb0893002ec0174028b03b100a2c09a4028b087d00a2c0ac4028b03a100a2c1e1c028b02db00a2c14ec028b03b900a2c09bc028b05f300a2c082c028b046300a2c0d34028b057b00a2c168c028b079d00a2c097c028b07bb00a2c1e84028b06f300a2c1bd4028b07e100a2c1f94028b07ef00a2c02fc028b01450104c082404f70859013dc078404f70219013dc08ac04f70233013dc032404f705e50101408260be6020982d58082609720209821d808260a72020980818082607de020983a58082607e6020982ed808260412027b8407809ee0456027b81e4809ee1072027b80dd8085a017f06ff005fc1c2c017f0709005fc1ff4017f07fb005fc1c1c017f07d1005fc0bf4017f02f9005fc1fcc017f01310401401760e96005d8348801760972005d821d801760a6e005d829c8017608fa005d8316801760332005d80ae801760206005d81f7801760056005d81e780176081e005d80f78017600ba00bf8105802fe017e027b80f0809ee0432027b8112809ee0456027b8037809ee0192027b81db809ee0786))
def a9 : List (Nat × Nat) := [(46,0x7003341820be05d82e015c09e04e02000fa06002000c005e01f), (95,0x126079a0d006781780a004f), (167,0x2020e006082f81760ae04f02000fe070030013c074030017808c04001f), (193,0x70030417c0bc05c024410007f03981c00dc06002f012408003e), (236,0x4781c00c805f02f01760aa04f01940c005e02400f8074027010007c03a00e), (255,0x4b81e40eb06a02f81780bb0570268124072037019c0b404901f00e806002f011004801c00a), (261,0x1c00c805f02f01760ae04f02000fe067030013c09003a01800bc04001f), (318,0x2b813c08003f819c09e030017808003e01a)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f0068c108401a3046f0068c07dc01a3071b0068c1c8c01a3072b0068c1cc401a307350068c1ddc01a305590068c1e5401a300630068c058c01a3068d0068c08bc01a301b30068c085c01a305e100634007e0c5a001f83708007e0ea6001f83a58007e07e6001f81fa8007e020e001f83a78007e0332001f80ae8007e0206001f81f78007e0056001f800f80346077200d1802d8034600f600d1803c8034605ae00d181ff8034607ee00d1820b80346073a00d180428034602de00d1834680346035a00d1811780346036600d1803580346042e00d1806380346076600d182e280346036e00d180dd803460ad600d184278011a003f013d000fc0664003f0103000fc00ac003f074b000fc0fcc003f001f0068c0ffc01a306cb0068c033c01a301b30068c00c401a3012503464007e027a001f83a58007e07e6001f81fa8007e020e001f80828007e0332001f80ae8007e0206001f81f78007e0056001f800f8034600ba00d1806480346121a00d1806980346045600d180d9803460aee00d180298034600da00d1810b803460d1a00d182e28034602c6086a802ec1d2c00bb03f5002ec0fcc00bb0109002ec041c00bb0105002ec00ac00bb03c3002ec00dc00bb0033002ec00c400bb0015002ec007400bb0003002ec02bc00bb0829002ec214c00bb0577013e4007e0332001f80ae8007e0206001f80158007e034e001f813b8007e0d1a001f84288007e02e6001e801bc1004006f03f9001bc105c006f0229001bc1c54006f07a9001bc1c6c006f0723001bc1cac006f0731001bc1cd4006f0777001bc1564006f0795001bc1df4006f0063001bc1da4006f027d001bc0dbc006f03b7016440006001600018316800060dc2000183a5800060e9e00018002800060332000180ae800060206000181f780006005600018348800060d5a000183a88000607ea000181f98000607da00018359800060002003780bb800de00ba003781f8800de046a003780fa800de05b20037816b800de04d2003781dc800de02d20037823e800de0a720037829b800de08760037825c800de081e003782d5800de055a00378153800de09ae00378275800de0b0e0037800e800de006e00d1806480346018e00d181e180346018200d1805180822018304eb0060c1d2c018303f30060c1764018301d90060c030401650037800e800de0b56003780fa800de01a200378069800de045600378067800de01ae00378037800de00da00378332800de006e01fb8059807ee00a601fb8027807ee0b8a01fb82b3807ee03f6027b836a801820413040f0104c0074041304b90104c10ec041305390104c1d2c041303f30104c0324041300c70104c0f0c041300a10104c02040413007f0104c01f4041308690104c143c041305650104c187c041300370104c0b3c041300650104c0edc0da5016980cc805a602ba01698081805a600560169816e805a605be01698082805a6020e01698084805a60e1e01698104805a60ea6016980b4809ee0e82027b82e9809ee07ba027b83bf809ee0c96027b83cb809ee0ef2027b839b809ee0e66027b8396809ee0e4a027b838e809ee0f56027b813d80a1e083e0287823f80a1e03ee028783c680a1e054e0287814380a560f8e02958067801a204f705d3013dc066404f70103013dc00ac04f705ab013dc080404f702ad013dc0a9c04f7027b014ac04fc052b0287014ac033c052b093b014ac00cc052b001d026640a1e054e0287815680a1e01920287806380a1e0146028781df80a1e099a0287849680a1e00fa0287827280a1e0c3e028781aa80af204f70403013dc101404f70587013dc028c04f7017d013dc032404f700d7005b408060e1e020180cc8080602ba020180818080600560201821f808060822020183b5808060ede0201809f808060ab602018389808060efa020183d3808060f2a0201838c808060ab202018390808060eee02018394808060e6a02018397808060e62020182aa808060e56020183ba808060e460201839d808060e36020183cd808060f520201838a808060ee202018100809ee0f8a027b8150809ee09b2027b849d809ee00e6027b8110809ee019e027b8037809ee00da027b8332809ee018e027b8029809ee009e027b82e2809ee0ad6084a8104c17bc041304130104c1204041309330104c19940413001d0104c088411a501698387805a60332016980ae805a6020601698015805a60ea6016983a0805a60efe016983cb805a60ef20169839b805a60e6601698396805a60e4a016980b48082608da0209820f8082607f60209823f8082603ee02098156808260f860209849d8082600e6020980678082600de0209803680826019202098063808260ae202098040808260ad6086880b4c1d4c02d3070f00b4c066402d3015d00b4c040c02d3002b00b4c16ac02d3014500b4c023c02d303d900b4c044c02d3064b00b4c05a4041303070104c224c041302ad0104c0a9c041303350104c0d2c041303db0104c08540413013f0104c082404f700c7013dc033c04f7093b013dc00cc04f7001d0266408260102020982f080826099a0209833280826003a020981108234a02d303d900b4c1c3c02d3043f00b4c104402d3076b00b4c1dbc02d3013f00b4c1b0402d3071300b4c1e5402d307a700b4c156402d3071900b4c1ddc02d3072100b4c1cd402d3072900b4c1cc402d3072f00b4c1cac02d3055500b4c1c8c02d3077500b4c1c6c02d3073b00b4c1ea402d3079b00b4c1c5402d3077100b4c080402d307c500b4c09cc02d304d900b4c05a40413000f0104c24ec041300810104c026c112d014582c0805160b06014581ff80516097a0145836580516126a014581538051601ae0145800e802e2011f07530047c018c011f07950047c1564011f07770047c1cd4011f07310047c1cac011f07230047c1c6c011f00070047c1ea4011f02a70047c1c54011f015b0047c08a4011f001d0047c234c011f00730047c0884011f006f0047c01b4011f06650047c15dc011f00530047c171410d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7b002ec0b6c00bb02d7002ec0ad40821003783a5800de07e6003781fa800de020a003780cc800de02ba00378081800de07de00378015800de006e005d806480176121a005d8069801760456005d82bb8017600a6005d8036801760432005d810b801760b8a005d81f580176108e01f2801bc00ac006f015d001bc0664006f074b001bc0fcc006f03f5001bc041c006f00d1001bc0414006f03c3001bc0174006f013f001b40346020600d181f78034600e600d181108034604ee00d1803780346043200d184338034600a600d181f5807ca003f062d000fc1b84003f0753000fc1d2c003f03f3000fc0fd4003f0107000fc0414003f074f000fc0664003f015d000fc040c003f03ef000fc00ac003f) (ReplayFast.packedGroup 2 0x3783a9800de0e96003781f9800de07ea0037816f800de021200378387800de0c5a003783a7800de033200378081800de00560037816e800de0d5a003783a8800de00ba0037801b804960776012581ff80496097a0125836580496098a012580a78049611260125832f80496055a0125806780496127604a4802ec0ee400bb))))
def a10 : List (Nat × Nat) := [(0,0x38019a0c105f02ec1700ae04f02700fa06002000c005e01f), (15,0x55307203801a80c105f02ec1700ae04f027012008003f81f00e4071035018009204001d00c005e01f), (27,0x79038019a0c105f02ec1700ae04f024010007f03e01c80e006a030012408003a01800bc03e01d), (46,0x70030417c0bc05c02400e0060020008403e01d), (71,0xaa60f207203801a80c1058828813c09204801fc0f407203801b80d406603201800bc05402480f8060022010007c03a00e), (96,0x3801900be05e02ec1580aa04f01940c005e02400f807803a018009c04802000f807401c00c), (104,0x44415c09e04001fc0f807203701a80c805e01d00c005e022010007c03a00e), (162,0x1c00c105882400e006e03000f8078030017808c03a00e), (256,0x75607803901c00d406082c415c0a204f024812008403f81e80e407003201800a804f02480c005e022010007c03a004), (260,0x4b81c00c805f02f01760ae04801b80d4064030012007c03c01d00c005e02d014808003a00e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x287816480a1e05960287830a80a1e0c3e0287814380a4603760291802080a4600760291834280a461096029184b680a46075602908143c1444050f039f028a409ee0786027b8051809ee129e027b84a0809ee12ba0544813bc09a404ef0199013bc0fbc04ef05ef013bc152c04ef0183013bc085c04ef039d013bc08bc04ef0549013bc05bc0d19005d83a5801760e9e005d8015801760206005d80cc801760c5a005d81348017603f6005d81f98017607ea005d808380176020a005d83708017602ba005d81f7801760ea6005d802e809de084202778237809de090a027780fb809de073e027781ce809de0e360277823f809de090602778391809de02de02778395809de0d1a02778398809de045e0277839a809de042e027783bb809de036e027782ac809de00c6079480fdc1b2c03f704c500fdc06cc03f7039f00fdc0e7403f704bd00fdc130403f7016f0346401760ea6005d83168017604d2005d83a58017607ea005d81f9801760212005d808380176020a005d83a7801760332005d80ae801760206005d80158017600ba01fb81dc807ee122a01fb816d807ee056201fb8152807ee024a01fb80b4807ee09b201fb80ac807ee0a8a01fb825f807ee073a01fb8003807ee0a8601fb81ec807ee022601fb80e9807ee010201fb80db807ee103600c680b4c053c0d19012581178049603660125806480496024a00c680a7c05cc029f016f033b404960786012583168049607de0125810c80496042e012581f5804960bc20125835b80496059a01258433804960c2e0125830f8049603e6012580ad804960b72012580508049610d20125803f80496011204d0802ec1d2c00bb03f3002ec0fd400bb0105002ec18b400bb0199002ec057400bb0103002ec0fbc00bb002b002ec0174024b09050092c0494029f00d300a7c08ac029f006f00a7c01b4029f021900a7c085c029f005300a7c0fac029f05c500a7c211c03e501258482804960ea6012583a58049607ea012581f98049602120125808380496020a012583168049602060125806480496018e012581e180496024a014f81128053e00de014f80368053e076e014f80298053e009e014f82b58053e059e014f84348053e0c2e014f83088053e07b2014f80ff8192a024b062d0092c0fbc024b02190092c085c024b03eb0092c1784024b06b70092c0b34024b06170092c187c024b00070092c0e7c024b03a10092c1454024b01bb02a7401760e96005d81f98017607ea005d808380176020a005d80cc8017602ba005d80818017607de005d80158017600ba01258069804960456012580d98049600de0125803680496042e01258346804960aee01258029804960b8a012580b1821aa00bb074b002ec0fd400bb03f3002ec042400bb0107002ec066400bb015d002ec040c00bb002b002ec032400bb00c7002ec0f0c00bb005d0092c0894024b022f0092c01bc024b006d0092c1a34024b004f0092c15ac024b01630092c15dc10d1005d809e801760e96005d81f98017607ea005d8083801760332005d80ae801760206005d81f7801760056005d810c80176042e005d81f5801760bc2005d81648017610ce005d81db8017603e6005d8037801760b92005d809c80176035a005d8099801760236068c800fc002c003f074b000fc0fd4003f03f3000fc0424003f0107000fc0414003f0001000fc18b4003f06e1000fc1d3c003f0005000fc0664003f015d000fc040c003f002b000fc0b74003f02df000fc1ab4003f0751000fc007c00bb05d3002ec174400bb0753002ec1d0400bb077f002ec1e5c00bb0779002ec1cdc00bb0733002ec1cb400bb0725002ec1c7400bb0047002ec0174024b041f0092c1084024b046f0092c0fec024b047f0092c1214024b07ab0092c04fc024b039f0092c224c024b065f0092c0a9c024b078d0092c0b5c024b04730092c1dc4024b03b90092c028c024b089d0092c033c0191005d83a5801760e9e005d8015801760206005d80ae80176008e005d82e8801760ba6005d81fa8017607e6005d808480176020a005d8316801760332005d81f78017600ba012580928053e01a6014f81158053e0276014f80378053e00da014f810c8053e042e014f81db8053e0aee014f80298053e009e014f81f58053e0bce014f82e28053e0596014f84258053e0c3e014f808a8053e0082014f80998053e027e04088092c1744024b05d30092c1d2c024b03f50092c0fcc024b01090092c0414024b01030092c0fbc024b00c90092c031c024b03c30092c17a4024b00ab0092c0864024b02250092c01bc024b006d0092c0edc024b05770092c014c024b056b0092c0b24024b02cf0092c212c024b06110092c187c024b03d10092c0114024b06410092c0dc40a29004780cc8011e07de004781f18011e027a0047801b8011e0192004781158011e03660047810c8011e0bc6019e801bc0f8c006f03ef001bc17a4006f05e5001bc0864006f022f00cf4007e0016001f83a58007e07ea001f81f98007e0212001f83a78007e000a001f80cc8007e02ba001f80818007e07de001f80158007e003e003782dd800de0baa003782f7800de082600378240800de042e0037803d800de027e00378110800de04560037845e800de11a600378018800de019200378027800de003a00378001800de078600378414802ba003f000b000fc1d2c003f03f3000fc0fd4003f02df000fc0424003f070f000fc041c003f0001000fc18b4003f06e1000fc1d3c003f0005000fc0664003f015d000fc040c003f03ef000fc00ac003f02dd000fc1ab4003f0751000fc007c006f00370023c11b4008f041f0023c11bc008f03fb0023c11fc008f04850023c0e7c008f08930023c197c008f02ad0023c0a9c008f02d70023c1a64008f04710023c11cc008f03b90023c09d4008f03db0023c003c008f093b0023c161c008f03b50023c01cc008f02210023c026c008f02770023c01b4008f02170023c024c008f08970023c213c008f03b30023c1714008f05990023c15ac008d) (ReplayFast.packedGroup 3 0xb000fc1d2c003f03f3000fc0fd4003f02df000fc0424003f070f000fc0004003f062d000fc1d3c003f0005000fc0664003f015d000fc040c003f03ef000fc00ac003f02dd000fc1ab4003f001f002ec09a400bb01fb002ec09dc00bb005d013dc0f7404f70047013dc09ec050f00c90143c08ac050f00d70143c0864050f02170143c0fac050f05e30143c07ac050f02870148c0ee4052309150148c0b6c052302b10148c0a940523047f0148c13640523094f0148c161c052305a7005b40a1e0e96028783a780a1e03320287808180a1e00560287806480a1e01a60287831680a1e04d20287848280a1e07ea028781f980a1e02120287808280a1e02ba0287848680a1e00da028781db80a1e0b8a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2778394809de0e5e027782aa809de0eea0277839d809de0f36027783c0809de0c8e0766802ec1d2c00bb03f5002ec0fcc00bb0109002ec041c00bb02c9002ec0b3400bb03b7002ec189400bb061f002ec01bc00bb0073002ec017404ef0385013bc0bdc0705005d822380176082e005d828a8017611a6005d8045801760112005d800a821a2003f) (ReplayFast.packedGroup 1 0x9de0e8602778223809de089202778263809de0eae027783b7809de0ab602778389809de0f4e0277838c809de0e42))))
def a11 : List (Nat × Nat) := [(15,0x7003341820be05d82e015c09e04e02000c004902000c005e01f), (27,0x10007f03881b80d605e02800f806002b), (35,0x5702000fe071035817809e04901f00c005e00e), (46,0x2000fa070033417c0bc05d82a813c09003e01c80d406002f012407c03a01800bc04e022010007c03a00e), (146,0x5530b883c81c80e006a030417c0bb05702b015008003f81f00e406e03501900c005e02a00f8074030017808801c004), (167,0x80830415007c03881a40c0049), (180,0xb804041820a804001f00e2060027812406002f), (253,0x2020e006082000f806e030013c09203e01800bc04600e), (315,0xaa60fc07903901c00d403e01c80d406603201800a8022)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc700d0c0f0c034300a300d0c17a4034300ab00d0c17ac034301c900d0c07fc0343013900d0c08940343066500d0c072c0343023d00d0c24b40343023f00d0c0684106901ff80e4807fe02b201ff83a5807fe07ea01ff81f9807fe021201ff8083807fe020a01ff8316807fe02ba01ff8081807fe005601ff8037807fe00da01ff81db807fe00a601ff82b5807fe059e01ff8425807fe0c2e01ff830f807fe008a01ff8100807fe054e04e480e4c10fc039302a702144068607ce01a1808a80686011201a1809980686039201a1809f8068607a201a1820b806860c8201a181b882422022f05cd008bc174c022f074b008bc0fd4022f03f3008bc0424022f0105008bc0664022f015d008bc040c022f002b008bc08e4022f011700d0c034c0343022b00d0c06cc0343013b00d0c01bc0343006d00d0c15dc0343004f00d0c014c0343014500d0c1994034303e700d0c17140343084500d0c212c0343004100e440516027a014581f1805160bc6014582f38051603420145808d804ca022f05d3008bc1d2c022f03f5008bc0fcc022f0109008bc0414022f002b008bc0324022f00c7008bc0f0c022f00ab008bc17ac022f05e5008bc02bc022f006f008bc01b4022f03b7008bc15dc022f0053008bc15ac022f02c9008bc0b3c022f084b008bc1844022f061f008bc0f44022f0045008bc1904022f0371028a402be027a00af81f1802be027200af80d6802be026600af808d80682011f05ef0047c17c4011f04130047c1204011f06650047c0884011f093b0047c234c011f04db0047c0074011f02a10277401760c5a005d800f8017607e2005d816b801760772005d81348017604ea005d816c801760002005d8005801760e96005d83a780176000a005d80cc801760206005d8015801760ea2005d81368017600ba008f82368023e126a008f82d38051200bb000b002ec1d2c00bb074f002ec1d4400bb0005002ec000400bb001f002ec18b400bb03f1002ec0b6400bb0269002ec0b5c00bb03b9002ec09d400bb026d002ec1b8400bb0199002ec057400bb002b002ec0174011f00d30047c08ac011f00cf0047c04ec011f008f0057c0fec015f047f0057c24ec015f02ad02384023e0206008f83a58023e0e9e008f80158023e02ba008f80378023e0aee008f80368023e07e2008f81f98023e07ea008f80828023e0332008f83a88023e00a6008f8047802be07d600af8332802be039600af82e2802be1092023c8047c1d2c011f03f30047c0fd4011f01050047c0424011f01030047c0574011f002b0047c01b4011f006f0047c15dc011f004f0047c014c011f02910047c0edc011f01590047c1d4c011f02df0047c1c3c011f01070047c18b4011f01990047c0b74011f06ad0047c0b24011f01f30047c0a54011f06150047c04fc011f01170047c047c011f02010047c023c015f02ad010a4017602b2005d83a58017607e6005d81fa8017605ba005d8082801760d5a005d8083801760c5a005d8370801760ea6005d83a0801760efe005d83cb801760ef2005d839b801760e66005d8396801760e4a005d816f801760212005d8387801760206005d806480176018e005d802e802be083e00af8237802be03ee00af823f802be055a00af8153802be0f8600af8239802be010200af803f802be01420868802ec040c00bb00c9002ec0f0c00bb00c7002ec0fc400bb074b002ec0fcc00bb03f5002ec0b7c00bb0109002ec1c3c00bb0107002ec1b8400bb02dd002ec1ab400bb005d0057c0fac015f00af00ffc199403ff022500ffc01bc03ff006d00ffc0edc03ff057700ffc014c03ff004f00ffc15ac03ff02cf00ffc21a403ff061700ffc0f6403ff01ff0325402be039600ae8136c0fc404db062d0136c1b8404db01990136c040c04db002b0136c1d2c04db02390136c0a1c04db026d014cc0ffc053306cb014cc033c0533093b014cc234c053304a5014cc0074053302a10253409b6027a026d83a5809b607e6026d81fa809b6020e026d8082809b60dc2026d80cc809b602ba026d8081809b60056026d81e7809b604da0299806980a6604560299809d80a6600de0299803680a660aee0299802980a66009e0299814a80a6607d60299833280a6604f6029982e280a6602260299841f80a660266029981e6816ba052b074b014ac0fcc052b03f5014ac0414052b0109014ac0574052b006d014ac01bc052b0577014ac014c052b004f014ac0a44052b03b7014ac041c052b06ad014ac0f3c052b02c9014ac07cc052b0615014ac1994052b027b014ac1714052b03d9014ac044c052b083f014ac192c052b0133014ac0ba40b5d0291842380a46008608328143c0fcc050f03f50143c0b74050f06ad0143c1084050f046f0143c1214050f04830143c2424050f06550143c0dbc050f03710143c192c050f06410143c0d4c050f030d01b2409b60206026d8064809b60786026d8063809b60e96026d81f9809b607ea026d816f809b60212026d8387809b6020e026d8370809b605ba026d8356809b600ba026d81f5809b6015e026d8332809b611e6026d8112809b6076e026d82bb809b600a6026d82b8809b600da026d8167809b60ad6026d830b809b60c22026d8434809b607b2026d80ff8192a015f03c30057c1b84015f07530057c1d2c015f03f50057c0fcc015f01090057c041c015f01050057c040c015f03e70057c1784015f08530057c2194015f00630057c1e54015f05590057c1ddc015f07350057c1cc4015f072b0057c1c8c015f071b0057c09dc015f036f0057c0dc4015f026d0057c192c015f02870057c0724015f00ef0057c01b4015f00730057c0a44015f05630057c0fdc015f00af014ac007411a5026d82ff809b60c02026d830b809b6059e026d81db809b2052305e10148c2194052303e70148c1ea40523064b0148c1c54052302870148c0724052300890148c21a40523056f0148c234c052303f9011440a1e07a2028780e280a1e0c820287835c810c204f7006f013dc01b404f70053013dc171410d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x74b000fc1d3c003f0005000fc0664003f015d000fc040c003f002b000fc0fcc003f03f5000fc0b74003f02df000fc1ab4003f0751000fc0414003f0107000fc0424003f070f000fc007c008303f10020c0b64008302d70020c09a4008303b90020c09d40083008f0020c1d4c0083005d0020c1d040083077f0020c1e5c008307790020c1cdc008307330020c1cb4008307250020c0104008b04210022c11bc008b03fb0022c1214008b01f70022c0a1c008b02390022c11fc008b03390022c0c1c008b08930022c0ab4008b02a70022c0d2c008b07c30022c11cc008b03db0022c003c008b093b0022c161c008b05a10022c026c0125004181f8801060e96004181f98010607ea00418082801060c5a004183a7801060332004180ae801060206004180158010605ba0041808b8010602b2004180698010604560041809d8010600de0041803680106076e004182bb80106009e0041802980106008200458332801160396004582e2801161092023c8020c174c0083074b0020c0fd4008303f30020c0424008301050020c0fac008305e70020c0b2c0083061f0020c01140083084b0020c0454008300410088c04cc0223013f02044011602220045802280686026601a1809f8102202b3074b00acc1d3c02b303f300acc0fd402b302dd00acc18b402b3011700acc0564034305cd00d0c174c0343075300d0c0fc40343010900d0c06640343015d00d0c040c0343002b00d0c0b7c034306ad00d0c03240343) (ReplayFast.packedGroup 0 0x3f0001000fc002c003f062d000fc1b84003f))))
def a12 : List (Nat × Nat) := [(15,0x38019a0c105f02ec1700ae04f02700c004902000c005e01f), (87,0x47c0e206e036017809e04a024811406000e), (162,0xb805380f607103701ac0bc04f024811406000e), (317,0x8f02780ee07203501980c805e02a00f804402000f807402400e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4582ac801160f2a004583be801160a420045828f801160ea6004583a0801160efe004583cb801160ef20045839b801160e66004583d9801160e460045838d801160f520045838a801160ee2004583a7801160332004580ae80116020600458015801160ea2004581e78011600c6004583b48011602260045817480116003e004581f88011605b2004581348011608160045809f801160066004580678011602760045844a8011600620045809980116009e0045802980116000600458415816ba006700c90019c031c006700810019c0234006704d30019c1bb4006702a10019c17f4006704e70019c02840ec9001f81ec8007e0eee001f83cb8007e0332001f80ae8007e0206001f80158007e04fa001f80e98007e009e001f80298007e0eca001f83cc8007e0bfa001f831d8007e0dda001f83c98007e011a001f80e08007e103600c68000c002c0003074b0000c1d3c000300050000c0664000301030000c00ac000303f30000c0fd4000302dd0000c1a440003062d0000c1b8400030001000fc007c0067047d0019c14f40067005d0019c00cc008b008f0022c0b64008b02690022c1a8c008b040f0022c011401330099005cc08e401730537005cc0ab4017302a7005cc135c017304eb005cc169c017300a3005cc007401730587005cc0324017300d7005c402660c5a009980cc8026602ba009980818026607de0099801580266013200c1806480306121a00c1811580306076e00c1810c80306042e00c181f580306037600c18165803060c3e050e804cc0664013303ef004cc028c013305e9004cc1794013304eb004cc0864013302a7004cc08bc01330537004cc0294033d008f83168023e0332008f80ae8023e0206008f81f78023e0056008f83a58023e0d22008f81f88023e073a008f829d8023e011e0099806480266121a0099811580266076e0099810c80266042e009981f580266037600998165802660c3e050e8047c0e7c011f05370047c0fc4011f01990047c0f0c011f00a30047c00dc011f04eb0047c25040149005d821e8017608fa005d8316801760dc2005d83a5801760e9e005d80cc8017602ba005d80818017607de005d8015801760772005d80f78017600b6005d803c80176122a005d816d8017605ae005d82318017609ae005d815880176054a005d81f880176073a005d829b8017609d6005d829d8017612b2005d82c38017602e2005d82d0801760a1e005d830f801760082005d8069801760456005d806a8017600d6005d810b801760132005d81d98017607ce005d81df80ae20083061f0020c0324008300c70020c0f0c008303bf0020c0b3c008302cd0020c0afc008306450020c098c0c8100338005800ce0c5a00338370800ce0e9600338348800ce003e0033829c800ce0ea600338000800ce0a7a0033823e800ce0e9e00338002800ce0332003380ae800ce0206003381f7800ce0056003381f9800ce07ea0033816e800ce0d5a003380198010604d2004181f880106073a00418105801060a76004180208017601a6005d81158017600de005d810c80176042e005d81db8017607d6005d80dd801760596005d830f8143a008301030020c0fbc008300c90020c031c008303c30020c010400bb0225002ec086400bb0217002ec0fac00bb01bb002ec0b3400bb061f02874010609760041825c80106087a0041821d801060eda00418388801060f4a0041838b801060e3e00418393801060eba004182aa801060e96004181fa8010607e600418037801060082005d80ec80176076e005d802980176021a005d8031801760592005d83ba801760f2a005d81b881dea0067000b0019c1d2c006706910019c007c0067047d0019c00040067062d0019c1b840067074f0019c0014006701990019c0574006701030019c00ac0067040f0019c0174006702d90019c1a8c006700330047c0114011f02390047c072c011f05370047c0ab4011f02a70047c135c011f04eb0047c161c011f05a70047c0074011f008f0060c034c0183022b0060c035c0183006f0060c1994018300b90060c0edc018303eb0060c0f0c0591008f82078023e09d6008f800e8023e0b4e008f82c38023e0192008f80638023e0786008f806080822008b06910022c14f4008b04bb0022c10f4008b03f30022c0fd4008b02dd0022c1ab4008b053b0022c2424008b06550022c0dbc008b03710022c192c008b06410022c0d4c008b030d01b2400ce0e9600338348800ce09720033821d800ce0a7200338316800ce0332003380ae800ce0206003381f7800ce0056003381fa800ce07e600338105800ce006600458069801160456004580378011600da0045810c80116042e004580298011607d6004582e28011603e60045843380116021608468019c1d2c006706910019c01740067040f0019c18b4006701990019c0574006701030019c00ac006700c90019c031c006703c30019c00cc008b05370022c0ab4008b02a70022c135c008b04eb0022c161c008b05a70022c0824008b001d0060400ce033200338081800ce005600338064800ce078600338063800ce0e9600338348800ce041600338207800ce0a7a0033825c800ce0a72003380ae800ce07de00338052800ce0066004580228023e0082008f829d8023e044a008f84848023e07d60218802ec103c00bb053d002ec12e400bb043b002ec14e400bb062d002ec066400bb015d002ec040c00bb002b002ec0fc400bb039f002ec0e7400bb020b002ec14dc00bb053b002ec029400bb0033002ec011400bb00d3002ec033c00bb01b3002ec01bc00bb006d002ec00c400bb0675002ec013c00bb0567002ec05ac10d10045806480116018e004581e1801120067074b0019c0fd4006703f30019c006c0067010f0019c03440065004582078011609720045821d801160a72004580208011600e6004580d680116006600458018801160cea0045800a801160ad2004580b5821a2008304b90020c10ec008305390020c07640083006f0020c01b40083004f0020c15ac10d1) (ReplayFast.packedGroup 3 0xaf004cc17f40133006d004cc15ac0dd9008f82058023e055a008f81538023e09a6008f82738023e1276008f80518023e019e00c8802ec173400bb074b002ec0fcc00bb03f5002ec041c00bb0105002ec147c00bb0433002ec12c400bb0199002ec0fbc00bb03f1002ec011c00bb051d002ec0e7c00bb03a1002ec149400bb0523002ec16ac00bb01e1002ec17cc00bb06bd002ec08ac00bb0233002ec032400bb05e50101401160e96004583568011607e6004581fa801160d220045828d80116020e0045816e80116020a004582588011609660045821980116086a0045816f80116021200458387801160ede00458389801160f4e0045838c801160e42004583d8801160e620045839a801160eee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x45838d801160f520045838a801160ee200458084801160e9e004580cc8011602ba004580818011600560045816f80116008a005d802e8023e05b2008f81348023e0816008f8047802660a3a0099804c80286019e00a1803480286127600a1827380286054204d2804cc00ac013300c9004cc031c013300ab004cc17ac013305e5004cc1d940133) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x458348801160a3600458082801160d5a00458290801160a3e004583a9801160e8200458083801160efe004583cb801160ef20045839b801160e66004583d9801160e46) (ReplayFast.packedGroup 0 0x45821980116086a00458258801160966004583a58011607e6004581fa8011605ba))))))
def a13 : List (Nat × Nat) := [(0,0x1c00cd06082f81760b8057027813806002000c005e01f), (15,0x70435795501c00d4057027810808003f819c0c0054027811806002f010007c03a004), (25,0x55409703801820ba05882b810806e033818007c03a01800bc01c004), (32,0x25c0f206a02f81780bb05c02dc15c09904901b807c03a01b00c005e00e), (34,0x1c00cd06082f81780ba05c02b813c07f0300100074030017808003e01d)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb0000c1d2c0003074f0000c00ac000303f30000c0fd4000302dd0000c0b7c000306910000c1ab4000307510000c0014000301030000c0574000301990000c0004003f04b7000fc14bc003f0439000fc14b4003f04b5000fc1464003f0437000fc11ec003f0529000fc1d4c003f0105000fc041c003f0109000fc1d04003f077f000fc1c3c003f0797000fc1dbc003f0779000fc1c4c003f0737000fc1e9c003f0733000fc1c64003f07b7000fc1c84003f0723000fc1ed4003f071b000fc1cc4003f07a9000fc1cd4003f0715000fc1ddc003f0771000fc1564003f0795000fc1df4003f055b000fc1d5c003f001f002dc018c00b70785002dc00cc00b700d3002dc08ac00b701b3002dc035400b700d7002dc04ec00b70043002dc0ee400b7007b002dc016c00bb0079002ec103400bb006b002ec118400bb0309002ec21f400bb095b002ec011400bb03f1002ec017400df07430037c01bc00ff052b003fc224c00ff02af003fc258400ff02a9003fc1a6400ff04d5003fc169c00ff00a3003fc0f6c00ff031f003fc220c00ff05a10298401be07e2006f811c801be028a006f8298801be0cca006f832a801be07ce006f82e2801be06ca006f818681e4a00bb040d002ec16ac00bb0237002ec14ac00bb02af002ec258400bb02a9002ec135400bb0587002ec028c00bb017d005b401160eee004583cb8011607de0045810c80116042e004580f5801160b8a004583cc801160c7607928021c1ddc008707970021c01b40087006f0021c013c008700530021c1d94008707990021c17f40087063b0021c1bb40087004303c9400ce0a320033821c800ce0a5e00338064800ce018e00338051800ce0156003381df800ce09d2003383b2800ce0c5e003382fe800ce0dda003382b5800ce00fe00338044800ce09aa00338286800ce0c3e00338489800ce00820033815f800ce06b60266800fc10dc003f0439000fc12d4003f04b7000fc1e5c003f0779000fc1cdc003f0733000fc1edc003f0723000fc1c6c003f07a9000fc1c54003f0771000fc0664003f015d000fc040c003f03ef000fc00ac003f03d9000fc044c003f001f0019c016c006700790019c1184006700330022c031c008b00d30022c08ac008b006b0022c0ecc008b0045002ec206c00bb0217002ec199400bb0167002ec0fc400bb03eb002ec07d400bb0531002ec24240e85004581f380116038600458286801160c3e02ba8019c0efc0067008d0019c022c006706ed0019c1434006702610019c187c057d001f821b8007e0872001f825a8007e096e001f83cb8007e0ef2001f839b8007e0e66001f83db8007e0e46001f838d8007e0f52001f838a8007e0ee2001f83878007e0ede001f83898007e0f4e001f838c8007e0e42001f83da8007e0e62001f839a8007e0eee001f800f800ce018e00338069800ce00de00338036800ce009e00338029800ce0eca003383cc800ce0bfa0033831d800ce0dda0033802181e4a003f0437000fc10e4003f04b5000fc12dc003f0779000fc1cdc003f0733000fc1edc003f0723000fc1c6c003f07a9000fc1c54003f0771000fc1c3c003f076f000fc1c4c003f07a7000fc1c64003f0721000fc1ed4003f0731000fc1cd4003f03bf000fc1784003f008d000fc022c003f06ed000fc1434003f05fd000fc187c003f0765000fc0afc003f004f000fc0ecc003f0261000fc0994003f006f000fc1184003f0793000fc0524102100018005800060e96000183a780006000a000180cc800060206000180158000607e6000181fa8000605ba0001816f800060d2200018356800060ea2000180008007e0a42001f821a8007e0966001f82588007e0866001f828f8007e08f2001f828d8007e0ea6001f80828007e020e001f80848007e0e82001f83bf8007e0e1e001f83cb8007e0ede001f83bc8007e0e26001f839b8007e0f4e001f83998007e0e32001f83d98007e0e42001f83918007e0f62001f838d8007e0e62001f83d48007e0e6a001f838a8007e0eee001f83b88007e0ab2001f83ca8007e003e003381dc800ce00f60033803c800ce08160033822f800ce06120033843e800ce122e003384ad800ce09a600338158800ce054a0033828e800ce09ce003382d3800ce0b0e003380198011600c6004580518011602f6004580648011601ae00b68019c134c0067051b0019c1474006701730019c1d2c006703f50019c0fcc006701090019c0664006703d90019c044c006700330022c0204008b032f0022c06cc008b081b0022c1a34008b03e70022c072c008b03f10022c08dc008b05230022c1494008b065501b34007e0866001f821a8007e0962001f82598007e0e96001f81f98007e07ea001f816e8007e0d22001f828d8007e020a001f83568007e0a42001f828f8007e0ea6001f83a08007e020e001f83bf8007e0f2e001f83bc8007e0e6e001f83998007e0f66001f83918007e0e36001f83d48007e0e2a001f83b88007e0212001f83a78007e0332001f80818007e0056001f816f8007e0ea2001f80228007e0c6a001f83198007e0a4a001f82738007e003e005d81ee8017603c2005d80be801760146005d8064801760526005d848680176019e005d841180176076e005d80278017600d2005d81e6801760eca005d843e8017604a2024e800fc1d2c003f06ad000fc0fcc003f03f5000fc1a44003f051b000fc041c003f02dd000fc0414003f04b1000fc12cc003f0433000fc10d4003f02df000fc0424003f070f000fc1dbc003f0713000fc1e9c003f0719000fc1c84003f07b1000fc1cc4003f0735000fc1ddc003f0559000fc1e54003f077d000fc1484003f051f000fc1d4c003f0741000fc1dfc003f0797000fc1de4003f0737000fc1ccc003f07b3000fc1c8c003f071b000fc1ea4003f0715000fc1dc4003f0199000fc040c003f002b000fc018c003f0769000fc044c003f001f002ec08dc00bb0235002ec147400bb0523002ec0c1c00bb0893002ec0cd400bb0891002ec0ac400bb0033002ec033c00d1) (ReplayFast.packedGroup 3 0x5d81f98017607ea005d816f801760212005d838780176020e005d80828017605ba005d8356801760ea2005d802e801ae0a42006b821a801ae0966006b8293801ae0a3a006b8362801ae0736006b8183801ae071e006b81a3801ae068a006b819a801ae0c9a064a802ec1d2c00bb074f002ec065c00bb0193002ec18b400bb06e1002ec0b6400bb0929002ec23fc00bb08fd002ec0fb400bb001f002ec1dbc00bb0005002ec1c4c00bb07a7002ec1c6400bb0721002ec1ca400bb072f002ec155400bb0775002ec1cec00bb079b002ec002400b7005b002ec153400bb039b02a04016e11fe005b83a98016e0eae005b80038016e07360744800fc18b4003f06b3000fc0e6c0881000580658132a0003))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f5002ec0b7c00bb0109002ec1c3c00bb0107002ec041400bb03c7002ec0b7400bb06ad002ec1d3c00bb00cd002ec017400d704b70035c14bc00d704390035c14b400d704b50035c10dc00d7076f0035c1d4c00d707130035c227c00d707a70035c1e5400d707190035c156400d707210035c1ddc00d707b50035c1cd40e61005d81f0801760e96) (ReplayFast.packedGroup 0 0xbb074b002ec0fcc00bb))))
def a14 : List (Nat × Nat) := [(0,0x70033417c0b8057027813806002000c005e01f), (2,0x38017c0bc05d828c13c09c04901f80c003a), (15,0x2020fc070030417c0bb04981c00c003a), (25,0x554097039c1c00d406002f81700ae04f02100dc06b030010007c03a01800bc01c004), (33,0x704357955023c0e006a027810806002f015007c02000f807401c004), (34,0xe086af0bf03801a808003f81b80d606002f015007c017), (45,0x7412a984041e40e407003501820a204901f80e006a03301900c0054), (46,0x1c00cd05f02e013c09c03f01bc0c004902000e806202f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b843e8016e0d12005b81298016e077208988002c1d2c000b03f30002c0fd4000b02df0002c0424000b070f0002c041c000b01050002c0f1c000b02dd0002c1ab4000b07510002c001400b70521002dc10d400b704b3002dc12c400b70433002dc147c00b70527002dc1dbc00b706c5002dc1b1c00b70713002dc1e9c00b70719002dc1c8400b707b1002dc1cc400b70735002dc1ddc00b70559002dc1e5400b7077d002dc156c00b7005b002ec023c00bb051d002ec0e3c00bb0307002ec0d1c00bb0345002ec0cd400bb064d03254016e0966005b821a8016e0a42005b81e38016e0e96005b81f98016e07ea005b816f8016e0d5a005b80708016e01c6005b806e8016e09a6005b82058016e09ce005b843e82312000b005d0002c1d2c000b03f30002c0fd4000b02df0002c0424000b070f0002c041c000b01050002c0f1c000b02dd0002c1a44000b06ad0002c1d44000b074f0002c18b4000b06e10002c0b6c000b06b50002c0b64000b03b90002c016c000b05d30002c1744000b03dd0002c01bc000b09290002c23f4000b03ed0002c007c000b0005003fc1dbc00ff064b003fc1c4c00ff07a7003fc1c6400ff0721003fc1ca400ff072f003fc155400ff0775003fc023c00ff055b003fc1df400ff0795003fc156400ff0155003fc1ddc00ff0735003fc1cc400ff072b003fc1c8c00ff071b003fc07dc00ff0081003fc1f1400ff007f0050c0ec4014300df0050c09d4014309490050c1864014300990050c09140143065d0050c229c01430289014f402660d920099832880a0200ff0929003fc061400ff05f3003fc0fa400ff03b9003fc01fc0133026f004cc01ac013308fb004cc05d4013305a1004cc00440133014b004cc15ec013301cd004cc075c0091008181e3802060c5a0081816c802061252008180c2802060be6008181f68020605b6008181dc802060d6a008180158020601b6008180be802060b520081803f8020604de0081847d802060b4600818040802660af60099808d80266023e0099834b80266026e00998103802660266009982f38080a011f07530047c1d5c011f076b0047c0e6c0e89006f8316801be0d6a006f81e3801be0e96006f8356801be01c2006f8071801be01ba006f809e801be00de008f83068023e0c22008f82268023e0d52008f82158023e072a008f81cc8023e0c32008f8358818aa00df062d0037c1b8400df074b0037c0fcc00df03f50037c0b7400df02df0037c1ab400df00050037c01bc011f04870047c0fec011f04710047c11cc011f026b0047c1b14011f087d0462401be0c5a006f8002801be07c6006f83a5801be07e6006f81fa801be05be006f8348801be00de008f81378023e00d6008f827a8023e08b2008f81ca8023e0732008f82798023e09e2008f80bc8023e0436008f80b78023e03be01a48037c0f8c00df03b90037c18b400df06e10037c1d2c00df03f30037c0fd400df02dd0037c1ab400df02750037c100c00df04190037c101400df01570037c09ac00df06c50037c0e5400df03990037c105c00df04150037c05e400df05ab0037c17cc00df016f0037c167400df01a50037c1b7c00df01df0037c0fac00df08790037c0f9c0719005b81e38016e0c5a005b816c8016e05b6005b83708016e0e96005b81f98016e07ea005b816f8016e0212005b83878016e020e005b80828016e05ba005b83568016e0ea2005b83a78016e00de005b84948016e030a005b81f68016e003e005b80028016e00b6008f81ec8023e02ce008f804780266010200998243802660736047e8047c192c011f02e90047c18b4011f03c70047c243c011f02730047c233c011f028b0047c2524011f06950047c0a6c011f00df0047c094c0831008181e3802060c5a0081816c802061252008180c2802060be6008181f48020605b6008181dc802060d6a0081806d80206129a0081803f8020606120081843e8020604de0081847d802060af6008182d1802060296008180e68020603ae00818372802060092008181d9802061202008181d48020612160081812c802060c3e0081815f8020604a20081813c8197200ff0419003fc0e6c0821005b847f8016e11fa005b83b78016e0e26005b83d38016e0e32005b83908016e0e52005b83978016e0aaa005b83ba8016e0e76005b83cd8016e00b6007f82ad801fe0ece007f832381e0200df062d0037c1d2c00df06ad0037c038400df00dd0037c01bc00ff060d003fc184400ff044d003fc1aa400ff042b003fc0e5400ff0399003fc186400ff06b10315401be01ba006f8071801be01c2006f8316801be0dc2006f81e3801be0e96006f81f9801be07ea006f816f801be0d22006f8002801be00de007f83a9801fe0902007f8209801fe00d604ee8037c037400df00e30037c038400df074b0037c0fcc00df03f50037c0b7c00df01090037c1c3c00df01070037c041400df03c70037c0b7400df06910037c1ab400df07410037c1dfc00df07970037c1de400df07370037c1ccc00df072d0037c1c9400df006f003fc0f6400ff05cf003fc01fc010304710040c09cc08e5007f83a5801fe0d5a007f8070801fe01c6007f806e801fe00f2007f8137801fe07e6007f81fa801fe05be007f843e801fe0612007f8325801fe05d2007f81dc801fe0c5a007f8084801fe078e007f816e801fe0d22007f8035801fe12a2007f827a801fe0852007f83e3801fe08b2007f8135801fe0d8a007f81ca801fe0732007f81ba801fe0f52007f82bd801fe0606007f8279801fe09e2007f81c6801fe0e2a007f8321801fe0436007f82d1801fe07ce007f83b8801fe06ba007f80eb801fe0dca007f830f801fe0d9a08c0803cc100c00f302730202401be02b6006f8031801be0f2a006f82ac801be0eee006f839a801be0e62006f8395801be0e46006f838d801be03ee006f8035801be07fe006f8114801be0f5207148035c0ee400d7062d0035c0c2400d7087d0035c09bc00d702530035c096400d709530035c090400d701f10035c0a240cb9) (ReplayFast.packedGroup 4 0x5b002ec1dac00bb0307002ec017400ff05cd003fc1e1400ff006f003fc13a400ff062f003fc06f400ff033b003fc135400ff00df003fc103400ff0885003fc0ee400ff0891003fc10e400ff04b7003fc1d4400ff03f3003fc0fd400ff02df003fc21f400ff04d5003fc14bc00ff052d003fc1d4c00ff06ad003fc041c00ff02dd003fc041400ff04b5003fc042400ff070f003fc10dc00ff076f003fc1c4c00ff07a7003fc1c6400ff0721003fc1ed400ff0731003fc1cd400ff0777003fc156400ff0795003fc1df400ff055b003fc1dac00ff0691003fc14c400ff01750161401be0872006f8297801be096e006f81f9801be07ea006f816f801be0d5a006f83a8801be078a006f806c801be1172006f826a801be0642088e802ec1d4400bb052f002ec14b400bb0753002ec1ab400bb077d002ec156c00bb076b002ec0c1c00bb04b7002ec14d400bb06c7002ec0fcc00bb03f5002ec0b7400bb0439002ec1b1400bb03c7002ec0b7c00bb0691002ec1d3c00bb0063002ec1da400bb03d9002ec0ba400bb0375002ec0cd400bb038d002ec224400bb0695002ec0d2400bb03e7002ec0a2c00bb028d002ec0f6c00bb032d002ec22e400bb065d002ec091c00bb087d002ec188c00bb027f002ec0c0c00bb0643002ec182400bb035d002ec1b34057d005b821c8016e096e005b81e38016e07e6005b81fa8016e05be005b83a88016e01c2005b80718016e01ba005b826a8016e081a005b82748016e0612))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1050002c0004000b03c70002c0b74000b06ad0002c1d44000b0005002ec12dc00bb052f002ec10e400bb052d002ec12d400bb0519002ec10dc00bb0535002ec1dbc00bb0753002ec1b1400bb06c7002ec1c4c00bb0741002ec1e9c00bb0719002ec1c8400bb07b5002ec1cc400bb0735002ec1ddc00bb0559002ec1e5400bb077d002ec156c00bb) (ReplayFast.packedGroup 1 0xb000b0002c1d2c000b03f30002c0fd4000b02df0002c0424000b070f0002c041c000b))))
def a15 : List (Nat × Nat) := [(2,0xe006682f81700ae04f02700fc060024810005e01f), (45,0x7141c00cd0600278138071030010006202f), (53,0x80838019e0cd06403041760b0056828814209204882100fc06001600a003a010), (55,0x38a0f1073838019a0c0057027813806002000c405e02d), (60,0xf207303901c00cd06082ec14409003000b0050010), (71,0x1d042020f206081f80e4070), (76,0x39c1700b00548290110028)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf780fb803de08fe00f78227803de0e3600f781d0803de0e4600f78241803de0e5600f780a5803de0e6200f7839a803de0eee00f782ac803de0f2a00f78031803de036e00f780b3803de042e00f781188030a019b05750066c15cc019b043f0066c106c019b006d0066c0e84019b00750066c110c019b05a303724032e0b4e00cb83a98032e10fa00cb81848032e033200cb80ae8032e020600cb81f78032e0e1e00cb80158032e0ede00cb80468032e0f2a00cb82ac8032e0eee00cb839a8032e0e6200cb83958032e0e4600cb838d8032e0f5200cb838a8032e0f1200cb83b88032e0af600cb803b8032e04b200cb81d48032e048200cb80688032e019a00cb83768032e029600cb808c8032e029200cb81cf8032e074200cb801c8032e0a9e00cb8065803de10d600f78036803de03c600f781128086200ef0103003bc0eb400ef0251003bc1d9400ef004f003bc22fc00ef00770335403360e1e00cd800380336022600cd82ac803360eee00cd839a803360e6200cd8395803360e4600cd838d803360f5200cd838a803360ee200cd83b7803360f1200cd8389803360f4e00cd838c803360e4200cd8394803360e5e00cd82aa803360eea00cd80cc8033602ba00cd808180336005600cd806880336019600cd8066803de029200f782fe803de0f1e00f783b2803de0c7600f7809481dea011b07530046c0664011b015d0046c040c011b03ef0046c1df4011b00630046c1b04011b07690046c0f64011b01130046c1d5c011b076b0046c0cd4011b08930046c0e84011b03490046c1d64011b03db0046c06dc011b08bd0046c085c011b004f0046c014c011b02310046c2054011b00c30046c023401ef01470425403460e4600d1838d803460f5200d1838a803460e1e00d183b7803460ee200d18389803460f1200d183d3803460e3200d1806780346007600d183e6803460c3e08c08067c01b4019f0075034e40336033200cd8081803360e1e00cd8015803360ed600cd821f8033608ca00cd8003803360d8200cd83ca803360ab200cd83bb803360e6a00cd8398803360e5600cd8391803360e3600cd83d4803360e2a00cd83b880336019600cd82fe803360eca00cd802780336003200cd8403822fa019706ed0065c0234019700390065c2014018900c1820980306080600c181fd8030607fe00c1811480306082200c183a9803060e2a00c181cf80306074200c183d480306082e00c1820a803060e3600c18391803060e5600c18398803060e6a00c183bb803060ab200c183ca8030600c600c180b3804d20173000b005cc1d2c0173074f005cc001401730199005cc057401730103005cc0fd4017303f3005cc042401730105005cc0004017303c7005cc00ac017302df005cc1d44017303e3005cc0384017300e3005cc03740173013d005cc028c017300b90060c10d4018304b10060c10cc0183051f0060c11e4018304d30060c102c018304e70060c1864018303090060c21f4018306890060c09bc018306330060c094c018302970060c0a7c018303b90060c117c018306b50060c0f7c018303370060c0f0c0183028f0060c22bc018303ab0060c22fc0183006d0060c014c018300390060c00f4109500b98071802e601ba00b98051802e60e9600b983a7802e6027a00b98070802e602ba00b981f7802e6078e00b98356802e60ea200b981fa802e60c5a00b98370802e60d6a00b9816c802e6014200b98307802e60c2200b9831e802e60c7e00b98354802e6085600b98359802e6059e00b98165802e6063600b9830c802e604e600b9819e802e6116a00b981be803da0143062d0050c0b6c014303b90050c0b64014300a30050c1d3c014301990050c0574014301030050c0fcc014303f50050c0b7c014301090050c1c3c014301070050c04140143002b0050c0b74014306910050c1ab4014307510050c0174014300a1005cc0c240173087d005cc09bc017305d3005cc174401730753005cc1d040173077f005cc1e5c01730779005cc1cdc01730733005cc1cb401730725005cc02bc01730253005cc0964017303a9005cc020401730285005cc109c01730471005cc0934017307c3005cc1dbc017305fd005cc1ea401730713005cc1c54017307a7005cc1dc4017307c1005cc1d9401730723005cc013c0173012b005cc1cac017308bf005cc1cc401730075005cc04e401730225005cc1cd401730133005cc011401730119034e402be0f2e00af83bc802be0e6e00af8399802be0e5a00af8392802be0ba600af81f7802be0e1e00af8214802be08e600af822c802be0f8e00af83b7802be0af600af83d4802be0e2600af838a802be0f4e00af83b8802be0f8a00af8391802be0e5600af8398802be0e6a00af8021802be00ea00af8112802be008a00af810c802be0dca00af80f0802be0b4609548051c10040147086f025440286077200a183168028607e600a181fa8028605be00a18084802860e1e00a1808380286020a00a1816e802860d5a00a1802e80286061200a1843e8028600fe00a181298028604b200a180408028609b600a1825280286084e00a183a9802860ede00a18389802860f4e00a183e0802860e4600a18395802860e6200a1839a802860eee00a182ac802860f2a00a183be802860ed200a1819b802860516029a8040c07c4010302410040c0a240cb9007f80ae801fe07de007f8387801fe094e007f8277801fe0852007f8239801fe02b6007f83a9801fe0ede007f8089801fe0e82007f8389801fe0efe007f83d3801fe0f2e007f83e2801fe0ef2007f8391801fe0e6e007f8395801fe0e66007f8398801fe0e5a007f839a801fe0e4a007f83bb801fe0f8e007f83d4801fe0e2a007f83b8801fe0086007f809c801fe044a007f8099801fe042e007f810c801fe0b92007f80e0801fe0f32007f831d81e4a00bb03b9002ec18b400bb03f3002ec0fd400bb02df002ec1ab400bb0275002ec100c00bb0405002ec01e400bb0619002ec026400bb0245002ec197400bb08a7002ec0a24053d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc1806c8030601b600c1805880306078e00c183168030605b600c181dc8030605b200c1835a80306001600c1837080306017200c183a5803060e9e00c1800280306033200c180ae80306020600c181f98030607ea00c1816f80306021200c1838780306020e00c1808280306005600c1816e803060d5a00c183a880306018200cb81848032e030600cb81378032e0ea600cb80668032e0ede00cb83898032e01ee00cb82d38032e022200cb80658045e011a011783d38045e0f2a011783e08045e0ab2011783918045e0eee011783958045e0e6a07308088c1604022305850088c1b2c022304bd0088c114c0223039f0088c0e840223057b0088c1314022304c10088c17cc022305a30407403de07de) (ReplayFast.packedGroup 2 0x65c0f740197064b0065c1744019705cd0065c174c019703ef0065c100c019703fb0065c0fdc019704110065c0c84019705a70065c0c1c019708930065c0e7c019703a10065c0d24019704170065c1054019703df0065c17cc019701e10065c1af4019702330101403060002))))
def a16 : List (Nat × Nat) := [(46,0x38a0f207003341820bb05c02c01440a104f027012409003000b0050010), (59,0x155019a09e048823410807f02780f005e02000f8074028004), (63,0x1e40e407003501580a204f027012408404001fc0dc06a03201800a8050027812407c02c010007c01c004), (64,0x6682f01760b005682a4144092048822410802c), (70,0x1c0c2020f2072034019e0cd06082c014409e04001fc0e407003501900a804f02480bc04402000f8074024004), (80,0x7141e40e0066830417c0bb05c02c013c09c04902000fe060028012408002f01600a003e010), (81,0x38019a0c10518180058010), (87,0xe0810107003501820ac0510278138098049021010007f03701ac0c005e02a012407c02c010007c01c004), (92,0x1c00cd06082f81700ae04f02700e2060024810005e01f), (96,0x1c00cd06082f81760b8057028813c09c04901a80c004902000bc05a01f), (101,0x8083c81c80e006783341820b0051027012008003f81c00dc06b03201800bc05401f00b4050010), (102,0x2020e00608278130070030017809203e010007c02600e), (103,0x27813005e02c00f804001f00c805801c008), (104,0x31a02f81760b8054828813c09804902100bc05801f008804001f0090038010004), (123,0x1d58aa610107203801a80c1051027013009204001fc0e006e03501900c005e02a012407c01c), (136,0x1010700304130070037018007c03c017808c03a00e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x781f98001e0212000780838001e020a0007816e8001e05be000783488001e0d5a000783a88001e007a00078003800ee0ba6003b82e6800ee0ba2003b81ee800ee0ea6003b8325800ee0e82003b83bf800ee0f2e003b83bc800ee0e6e003b8399800ee0e5a003b8392800ee0076007f81d8801fe01be007f813a801fe00fe00a1821380286099a00a183e18028609b200a183398028608e200a183d480286073e00a1819d802860e2a00a1826f80286041a00a183b8802860d7a00a18144802860eca00a1811280286009e08be803fc174400ff05cd003fc174c00ff062d003fc0fbc00ff0045003fc253c00ff04ed003fc250c00ff0429003fc0fb400ff05f3003fc078400ff06bd003fc0c1c00ff088b003fc08cc00ff03df003fc080c00ff05ab0239401160c320045804c80116048a0045832e80116114e0045814480a7a0077000b001dc1d2c007706ad001dc0fcc007703f5001dc041c0077062d001dc1b840077074f001dc1d4400770691001dc0b7c007702dd001dc000400770105001dc042400770005001dc02e40077003d001dc001c007705d1001dc1d4c00770741001dc1dfc007703dd001dc1734007705d3001dc0f1c007702db001dc0ee4007702d9001dc1ad400770199001dc057400770103001dc1c3c0077002b001dc00ec008b03090022c21f4008b026f0022c0334008b00af0022c094c008b02590022c0ea4008b00810022c0934008b05fd0022c011400ff0091003fc028400ff055b003fc1df400ff0795003fc156400ff0777003fc1cd400ff0731003fc1cac00ff0723003fc1c6c00ff01f7003fc1ea400ff007f0055c1c540157077103b2402860ea600a181f7802860eae00a183b580286073e00a181d0802860da200a183a1802860eb200a181e1802860d7a00a181158031200ff0199003fc040c00ff002b003fc013c00ff00ab003fc22fc00ff00d30062401160c5a0045816d8011604de004581dc8011605b2004581f980116050a004580508011609b2004583398011608e2004582bd80116073e004580e3801160be604de801dc18b4007706b5001dc1b84007703ef001dc0f1c0077074b001dc0174007703f7001dc101400770411001dc02440077039f001dc0e840077033b001dc105c00770415001dc0834007706bd001dc0f0c0077022b00624001e078e000783168001e05b6000781dc8001e05b20007835a8001e0332000780ae8001e0206000783878001e00560007803f8001e008a000780c18001e04de000783a98001e01ee00078003800ee097a003b8088800ee073e003b82d581312000f070f0003c00ac000f01030003c0574000f00cd0003c1dbc000f07130003c0664000f07530003c03dc000f00450003c21f4000f03090003c0fbc000f008d0003c1e9c000f07950003c1c64000f05590003c1ddc000f07350003c1cc4000f072b0003c1c8c000f071b0003c1f14000f07a90003c094c000f00c10003c001c00770715001dc1e2400770259001dc1dc40077059f001dc00440077057b001dc0934007705fd001dc180c00770605001dc1d940077004f001dc22fc007708bd001dc01d4007703e7001dc1b940077003b0065c0adc0f99007f8316801fe0332007f8081801fe0e1e007f81e3801fe0056007f806f801fe027e007f803f8032e018200cb825e8032e037a04a48060c001c018304710060c109c018304d90060c0c1c018304db0060c1dbc018307130060c1e9c018307c10060c1c8c0183072b0060c1cc4018307350060c1ddc0183008d0060c1e540ab1000783168001e037a000781398001e0a82000781ec8001e0ea600068022c104c008b03fb0022c0ffc008b03f70022c08a4008b04110022c1c54008b03070022c1ea4008b008d0022c1c6c008b07950022c1c8c008b05590022c1cac008b07770022c1cd40e61003d8000800f6078e003d8316800f605b6003d81dc800f605b2003d835a800f60016003d8370800f60172003d83a5800f60e9e003d8002800f60332003d80ae800f60206003d81f7800f607e6003d81fa800f605be003d8084800f60e1e003d8083800f6020a003d8015800f605ba003d8356800f60ea2003d8058800f601b6003d806c800f60182003d82e9800f60b9a003d82e8800f607ba003d83a9800f60c96003d8065800f604de003d8066800f60ede003d8389800f60f4e003d838c800f60e42003d8394800f60e5e003d82aa800f60eea003d839d800f60f36003d839f800f60eaa003d801e8011609b2004583398011608e2004581cf801160b4e0045826f801160be6004580f08011602fa0045835e8011604660202801ec00ac007b0103001ec0574007b00cd001ec0c24007b05d1001ec1734007b05d3001ec0664007b03ef001ec00f4008b047f0022c0e7c008b03a10022c222c008b04850022c120c008b03df0022c16a4008b05f30022c0784008b06bd0022c08cc0405003d8015800f60206003d80ae800f6019a003d843e800f60612003d83a0800f60efe003d81ee800f60ba2003d82e9800f60332003d81f7800f60b4e003d808b800f6073e003d81d0800f61116003d81ef800f605e6003d812c800f60752003d8120800f60cba003d81d5800f60232003d82bd800f6008a003d83ad800f603c2003d810c800f6044a003d840f800f600da003d8093800f60072003d801e8212a008b05d30022c168c008b014b0022c0344008b00cf0022c0124008b072b0022c088c008b07310022c01140e69011982e8804660b9a011982e98046607de01198481804660d0a011982f98046603c20119835e8046604660202808bc00ac022f0103008bc0574022f00cd008bc174c022f0199008bc0fbc022f076b008bc1194022f055b008bc15ec022f077d008bc1e54022f0559008bc1ddc022f0735008bc1cc4022f072b008bc1c8c022f071b008bc1ea4022f0715008bc1dc4022f0077008bc0964022f03a9008bc0904022f00d1008bc1bb4022f014b008bc00e4022f0543008bc01b4022f039d008bc0894022f0545008bc07840431) (ReplayFast.packedGroup 3 0x721000fc1ec4003f0731000fc1cd4003f0777000fc1564003f0795000fc1d44003f051d000fc0c1c003f074f000fc0664003f015d000fc040c003f03ef000fc0f1c003f002b000fc0b6c003f06b5000fc0b64003f03b9000fc0e7c003f03a1000fc0234003f0043000fc1494003f0523000fc1734003f0225035e4001e0172000780028001e07de000780008001e078e000780058001e0c5a000783708001e05b20007801d8001e000e001f82208007e073e001e801dc18b4007704bf001dc0e7c02ed000780008001e078e000783168001e05b6000781dc8001e05b20007835a8001e0016000783708001e0172000783a58001e0e9e000780028001e0332000780ae8001e0206000781f78001e07ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x435000fc12c4003f04b3000fc1d2c003f03f3000fc0fd4003f02dd000fc0414003f06ad000fc041c003f0521000fc147c003f0753000fc1d04003f077f000fc1e5c003f0779000fc1cdc003f0733000fc1ecc003f0723000fc1c6c003f07a9000fc1c54003f0771000fc0b7c003f0109000fc1c3c003f076f000fc1c4c003f07a7000fc1c64003f) (ReplayFast.packedGroup 0 0xfc10cc003f))))
def a17 : List (Nat × Nat) := [(3,0x1c00cd06082f81760b80570278138060024810005e01f), (15,0x1c00cd06082f81780ba05c02780fe070030012408003a01880bc03e01d), (34,0x1ce0cd05e02ec1700b005682a41440990490210058028)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f83bc8007e0e6e001f83998007e0e5a001f83e58007e0e36001f83d48007e0e2a001f83b88007e1136001f84508007e09f2001f83168007e08ea001f800f800ae04de002b822d800ae0056003b82e6800ee0f0a003b801c800ee033a003b80cf800ee02de003b80bc819ba0073045b001cc15ec0073042d001cc10bc007304ab001cc12b400730797001cc1de400730737001cc1ccc0073072d001cc1f2c0073071b001cc1ea400730715001cc1dc40073070f001cc1dbc00730713001cc1e9c00730719001cc1f240073072b001cc1cc400730735001cc06a4007301ad001cc010c00730101001cc13dc0073061f001cc230400730913001cc1b9400730355001cc168c0a09002b83a5800ae07e6002b81fa800ae020e002b8082800ae0956002b8256800ae085a002b8217800ae0212002b8387800ae0ede002b8389800ae0f4e002b838c800ae0f92002b8395800ae0e62002b839a800ae0eee002b82ac800ae0f2a002b83be800ae0a06002b8280800ae0ea6002b83a0800ae0efe002b83cb800ae0ef2002b839b800ae0e66002b8396800ae0f96002b838d800ae0f52002b838a800ae0ee2002b827c800ae00c6002b83b4800ae02c6002b833a800ae035a002b8021800ae0202002b827b800ae0c3e002b8460800ae00e2002b81db800ae00a6002b8165800ae06f20798800fc0f04003f03b9000fc140c003f0501000fc1d4c003f062d000fc10bc003f0475000fc12b4003f042d000fc101c003f0275000fc001c003f04e3000fc011404e5000781f88001e11020007809e8001e07c6000780348001e00a2000780d38001e0302000780bd8001e033a000783378001e02ce00628002c140c000b05010002c1d4c000b042f0002c12b4000b05090002c19b4000b06c50002c1b1c000b03990002c16ac000b05050002c019c000b03df0002c0604000b01790002c138c000b07690002c0ba4000b028b034a400060016000183a58000607e6000181fa8000605be00018348800060d5a000183a8800060e9e00018015800060002000581e380016000a0007828d8001e0a520007823e8001e0dc60007821e8001e0976000783168001e05b60007835a8001e05b2000781dc8001e000e001f829b8007e0736001f81838007e1126001f81cf8007e0742001f829f8007e0a76001f80818007e0332001f800f800e610fa00398137800e608c6003982d1800e60072003b826b800ee01b2003b8048800ee09d6003b8129800ee0676003b8368800ee110e003b814b800ee0692003b81e1800ee0752003b81de800ee07b6003b8062800ee01aa0094801cc1b8c007304bb001cc14dc00730307001cc224c0073053f001cc14ec00730103001cc057400730199001cc14f4007305f3001cc118c007305a3001cc00f40073043d001cc0b7c0073087d001cc16ac00730539001cc1d4c00730741001cc12e40073043b001cc0b74007301bd001cc13ac0073003b001cc172c0073010f001cc042c00730039002dc1dc400b70715002dc1ea400b7071b002dc1c8c00b7072b002dc1d8400b70737002dc1de400b70797002dc1cf400b70783002dc191c0ed1003b81e0800ee0a76003b8231800ee0b46003b829e800ee0b56003b829f800ee0332003b80ae800ee0206003b8371800ee0a72003b83a9800ee0e82003b825c800ee0876003b825d800ee087a003b8015800ee05be003b83bf800ee0f2e003b801d8016e0b66005b82da8016e021a005b801c8016e0ee2005b838a8016e0f52005b838d8016e0e46005b83958016e0ec2005b839b8016e0e72005b83c88016e0c760798801dc17cc007705ab001dc00ec00b706bd002dc078400b7017d002dc08cc0405003d81ec800f6036e003d8325800f6042e003d819a800f60462003d81a4800f607b601d0801dc17cc00770861001dc1af400770661001dc089400770231001dc09ec03a1003982bd800e60762003980ae800e6020600398015800e600ee0039812c800e6075200398120800e60dda0039801c800ee00da003b803a80132003f04bb000fc1b8c003f040f000fc22ec003f00df000fc06f409ad000783168001e0d220007825d8001e087a000783718001e078e000781f98001e07ea0007816f8001e0d5a000780708001e01c60007806e8001e09ae0007802e8001e09d6000781398001e0c320007804080262000b00010002c002c000b074b0002c0fd4000b03f30002c0414000b01070002c0424000b00050003c001c003f0519000fc016c003f052b000fc007c0077003d001dc22e40077062f001d400f60ea2003d8183800f60872003d8297800f6096e003d81e3800f607e6003d81fa800f605be003d8356800f60762003d8442800f610fa003d8344813520077052f001dc12dc007706ad001dc1d440077040d001dc22e4007700df001dc06f409a9001f821b8007e0872001f825a8007e096e001f81f98007e07ea001f816e8007e0d5a001f82978007e0a5a001f83a98007e0e82001f83bf8007e0f2e001f83bc8007e0e6e001f83998007e0f6e001f83918007e0e36001f83d48007e0e2a001f83b88007e05be001f83878007e0ede001f83898007e0f4e001f838c8007e0e42001f83da8007e0e62001f839a8007e0eee001f82ac8007e0f2a001f83a88007e00b6001f82958007e1126001f81838007e08f6001f83a78007e0332001f80ae8007e0206001f81f78007e078e001f80158007e0772001f81388007e0086001f843e8007e1132001f80698007e04a6001f81288007e05e6001f82748007e0eca001f81a38007e0162001f80378007e009e001f81f88007e018a001f83c28007e0bc208bc8003c0014000f00010003c0f1c000f000b0003c1d2c000f03f30003c0fd4000f02df0003c1ab4000f07510003c02e4000f0007000fc1484003f0435000fc12cc003f0479000fc1474003f0307000fc224c003f001f001dc18cc007704e7001dc036c007700d9001dc102c007704d3001dc21f400770689001dc0b4c00770347001dc0d1400770335001dc0c840c95) (ReplayFast.packedGroup 4 0x7e0772001f80058007e0e96001f81f98007e07ea001f816e8007e0d22001f80008007e09fa001f80828007e0956001f82568007e085a001f82178007e05be001f80848007e0e1e001f83b78007e0e26001f83d38007e0e32001f83e48007e0e56001f83988007e0e6a001f83bb8007e0ab2001f83ca8007e0a06001f82808007e0ea6001f80838007e0e9e001f83568007e1102001f809e8007e0efa001f83a08007e0efe001f83cb8007e0ef2001f839b8007e0e66001f83968007e0f96001f838d8007e0f52001f838a8007e0ee2001f844d8007e1142001f827d8007e09f2001f83168007e08ea001f83a88007e05b2001f81f88007e000a001f800f800ee0f82003b80b9800ee0cea003b80d4800ee035a003b80d3800ee035e003b8021800ee0202003b827b800ee0c3e003b8015800ee04de003b822d800ee0af6003b8008800ee0b3e003b844b800ee0dca003b81df800ee076602be8015c24ec080d001f81f88007e0772001f83a58007e07e6001f81fa8007e05ba001f83488007e09fa001f80828007e0956001f82568007e085a001f82178007e05be001f80848007e0e1e001f83b78007e0e26001f83d38007e0e32001f83e48007e0e56001f83988007e0e6a001f83bb8007e0ab2001f83ca8007e0a06001f82808007e0ea6001f80838007e0d5a001f84408007e027a001f81f18007e0e82001f83bf8007e0f2e))
def a18 : List (Nat × Nat) := [(0,0x38019a0be05c02b813c09c030010005e01f), (2,0x1cb4e086af08083901c00d406783341820be05d82b80fc07103701800a805002480c005c01d), (3,0x3ab1c0cafc101072030415c09204802100e2064030013c09203001700b404001d009004401c004), (15,0x1c00cd05f02e01600ae0508278138071030010006001f), (21,0x88038015c090030013c09203001700a404000e), (28,0x38205c41ce0e006a02f81760b805702a413c09804201fc0c005e02a012405c02000f807401c004), (30,0x7f03e01e40f107703901a00cd058028810007f03c81d00e006e033817807c038)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f81dc8007e05b2001f835a8007e05ba001f83488007e09fa001f80828007e0956001f82568007e085a001f82178007e0212001f83878007e0ede001f83898007e0f4e001f838c8007e0f92001f83958007e0e62001f839a8007e0eee001f82ac8007e0f2a001f82818007e0a02001f83a98007e020e001f83a78007e1102001f809e8007e0e82001f83bf8007e0f2e001f83bc8007e0e6e001f83998007e0e5a001f83e58007e0e36001f83d48007e0e2a001f83b88007e1136001f84508007e08ea001f81e08007e003e0039801c8014e07be0053805d8014e09c60053812981a4a0073045b001cc0f8c0073074b001cc0fcc007303f5001cc0414007304ab001cc12b40073042d001cc10bc00730109001cc1c3c0073076f001cc1c4c007307a7001cc1c64007307c9001cc1cac00730731001cc1cd400730777001cc156400730795001cc140c00730501001cc1d4c00730741001cc041c0073077f001cc1e5c00730779001cc1cdc00730733001cc1cb4007307cb001cc1c6c007307a9001cc1c5400730771001cc13e40073062d001cc014c007305cd001cc1e14007300390035c069400d7016f0035c141400d7066f0035c078400d7005d0035c040400d704f70035c187c00d7035504894017607de005d802180176044a02188029c0f8c00a7074b0029c0fcc00a703f50029c041c00a701050029c12ac00a704ad0029c10b400a7042f0029c042400a7070f0029c1dbc00a707130029c1e9c00a707190029c1f2400a7072b0029c1cc400a707350029c1ddc00a705590029c1e5400a7077d0029c140c00a705010029c1d4c00a707410029c1dfc00a707970029c1de400a707370029c1ccc00a7072d0029c1f2c00a7071b0029c1ea400a707150029c1dc400a704f90029c018c00a707690029c058c00a701a50029c06b400a700430029c040400a704f70029c187c00a708c10029c01c400a703b70029c014c00bb02cb002ec0de40f31001f80008007e09f6001f80058007e09f2001f83168007e000a001f81e38007e05b6001f83a58007e0d5a001f81f98007e07ea001f816f8007e000e001f81378007e0762001f81dc8007e05b2001f816e8007e0d22001f827e8007e020a001f82558007e095a001f82168007e085e001f80848007e0e1e001f83b78007e0e26001f83d38007e0e32001f83e48007e0e56001f83988007e0e6a001f83bb8007e0ab2001f83ca8007e020e001f823a8007e0ea2001f83a78007e118e001f80358138a000f03b90003c0f1c000f062d0003c10bc000f05030003c12b4000f04070003c09d4000f00e90003c03ac000f04e30003c133c000f00450139400160016000583a58001607e6000581fa8001605ba000583488001600020005827e80016020a0005825580016095a0005821680016085e0005816f80016021200058387800160ede00058389800160f4e0005838c800160f9200058395800160e620005839a800160eee000582ac800160f2a00058281800160a02000583a980016020e000583a7800160d5a0005844080016027a000581f1800160efa000583a0800160efe000583cb800160ef20005839b800160e6600058396800160f960005838d800160f520005838a800160ee20005844d8001611420005827d8001609f2000583168001608ea000583a880016003e0005816d8001605ae000581f880016000a00078003801760612005d843e80176122a005d8152801760f82005d82718017602e6005d82c3801760b4e005d80ce80176035e005d80d880176036a005d80ef8017600ba006d80bd801b60166006d805b801b60032006d82f5801b60eca006d8099801b60bfa006d808a81bb200bb05a7002ec161c00bb0173002ec0ec400bb03f1002ec1d2c00bb03f5002ec0fcc00bb0109002ec041c00bb0063002ec016c00bb066f002ec060400bb00b3002ec02dc00bb03ad002ec006400bb03c3002ec02b400bb025b002ec20a400bb03a9002ec021c112d005b81f48016e036e005b82d08016e0186005b80918024a000f03f10003c140c000f05010003c1d4c000f08810003c04f4000f03e30003c10b4000f042f0003c12ac000f04ad0003c1c6c000f07a90003c1c54000f07710003c226c000f070f0003c1dbc000f07130003c1e9c000f04070003c01ec000f0007002dc138c00b702a1002dc1f0400b70173002dc24ec00b701a700ce4007e0016001f83a58007e07e6001f81fa8007e05ba001f83488007e0002001f827e8007e020a001f82558007e095a001f82168007e085e001f816f8007e0212001f83878007e0ede001f83898007e0f4e001f838c8007e0f92001f83958007e0e62001f839a8007e0eee001f82ac8007e0f2a001f82818007e0a02001f83a98007e020e001f83a78007e0d5a001f84408007e027a001f81f18007e0e82001f83bf8007e0f2e001f83bc8007e0e6e001f83998007e0e5a001f83e58007e0e36001f83d48007e0e2a001f83b88007e1136001f84508007e09f6001f827c8007e0c5a001f823a8007e0ea2001f81dc8007e003e005b812e8016e05aa005b82038016e04ea005b801d8016e00b6005d83e0801760566005d80b9801761276005d803980176034e005d8021801760cea005d8080801760472005d811b8017612ee04f6802dc101c00b704ab002dc12b400b7042d002dc10bc00b7070f002dc1dbc00b70713002dc1e9c00b70719002dc1f2400b7072b002dc1cc400b70735002dc1ddc00b70559002dc1e5400b70503002dc140400b70753002dc1d0400b7077f002dc1e5c00b70779002dc1cdc00b70733002dc1cb400b707cb002dc1c6c00b707a9002dc1c5400b70771002dc226c00b708a1002dc0a8400b704e3002dc01a400b70073002dc069c00b70043002dc040400b704f7002dc187c00b70051002dc08e400b70237002dc141400b70507002dc242400b7036f002dc192c00b7035504894014611020051809e8014607c6005180288016e033a005b80bd8016e02c60062801dc10bc007704f9001dc00340a11) (ReplayFast.packedGroup 4 0x583a0800160efe000583cb800160ef20005839b800160e6600058396800160f960005838d800160f520005838a800160ee20005844d8001611420005827d8001609f2000583168001608ea000583a88001607c60005809e800161102000580028001e078e0007835a8001e05b60007816c8001e0772000780038007e0762001f81848007e10fa001f81378007e08b6001f82bd8007e003e003983e0800e602e600398073800e60022003982cf800e609c600398129800e604b200398126800e60bfa00398301800e60c0a003983b2800e6009e0039801c801ae00a6006b83b4801ae0256006b8035801b60cde006d82d5801b602f2006d80f0801b6034a006d8410801b60356006d82b7819aa00d703ef0035c138c00d7045b0035c15ec00d7042d0035c10bc00d704ab0035c12b400d707970035c1de400d707370035c1ccc00d7072d0035c1f2c00d7071b0035c1ea400d707150035c1dc400d7070f0035c1dbc00d707130035c1e9c00d707190035c1f2400d7072b0035c1cc400d707350035c0fa400d7014b0035c0e9400d700490035c0cf400d700750035c0a5c00d700430035c188c00d701010035c0afc09ed0053819b8014e0516029a801cc116c00730509001cc19b400730399001cc14140073014b001cc086c007301d700244007e0002001f827d8007e0016001f827c8007e0c5a001f80028007e078e001f816d8007e0e96001f83568007e07e6001f81fa8007e05be001f80038007e04de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x583568001607e6000581fa800160d22000580008001609fa000580838001605ba000580828001609560005825680016085a000582178001605be00058084800160e1e000583b7800160e26000583d3800160e32000583e4800160e5600058398800160e6a000583bb800160ab2000583ca800160efa000583a7800160a0600058280800160ea6) (ReplayFast.packedGroup 0 0x58005800160e96))))
def a19 : List (Nat × Nat) := [(2,0x38019a0be05c02b813c09c038818008001f), (29,0x2000e4070035019e0be05e02b813c09c03f018007402e), (40,0x3ab1c0c2e00e404802000e2064027812406002d010007402200e), (41,0x7583341780bb05802b411802c), (45,0x17809402a010007f03c81a00ce04902280c0052024), (46,0x3821abcaa80e006a027810808003f81e80dc06002f015007c02000f807401c004)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x382558000e095a000382168000e085e0003816f8000e0212000383878000e0ede000383898000e0f4e0003838c8000e0f92000383958000e0e620003839a8000e0eee000382ac8000e0f2a000383be8000e0ab6000380478000e003e000381cd8000e0d6a000381dc8000e0ea2000384498000e060e000383a08000e0efe000383cb8000e0ef20003839b8000e0e66000383968000e0f960003838d8000e0f520003838a8000e0ee20003844d8000e1142000381e08000e037a000382718000e006a000380b38000e036e0003801d8000e02020003827b8000e0c3e00038001800e6076200398137800e601da0039822d800e61076003982bd800e60b46003984bc800e604be003981de81a3a000703b90001c11d4000704070001c09d40007001d0001400d60a0e003582d5800d6095600358256800d6085a00358217800d60e1e003583b7800d60e26003583d3800d60e32003583e4800d60e5600358398800d60e6a003583bb800d60ab2003583ca800d60a0600358280800d60ea6003583a0800d60efe003583cb800d60ef20035839b800d60e6600358396800d60f960035838d800d60f520035838a800d60ee200358031800d60f0a003580be800d603c20035802e800d6040600358080800d604660035827b800d6043e0035830f800d607ce09128001c1d2c000706910001c13f4000704070001c04fc000706ad0001c140c000705010001c1d4c000703f30001c0fd4000701070001c0b74000701050001c12ac000704ad0001c10b40007042f0001c0b7c000701090001c1c3c0007076f0001c1c4c000707a70001c1c64000707c90001c1cac000707310001c1cd4000707770001c1564000707950001c007c000707410001c1dfc000707970001c1de4000707370001c1ccc0007072d0001c1f2c0007071b0001c1ea4000707150001c1dc40007089b0001c2284000704f90001c044c000701b70001c00e40007058f0001c1674000704f70001c187c000700430001c00d4000700030030c1bb400c302790030c0984057d004380328010e0442004383358010e043e004381db8010e07d602ca801dc010c00770225010b400e6036e003980b3800e607b200398203800e609fe00398281800e6095a00398478800e6007a003980ea800e6103a00398080800e6006a003981df800e609ee00398001800e60c3e00398376800e604c202be8015c0b6c005702b5016b4001e0002000782568001e0a06000780058001e0e96000783a88001e0d5a000780028001e09fe000784498001e060e000781f98001e07ea000783488001e09fa000780838001e05ba000780828001e0956000782168001e085e0007816f8001e0212000783878001e0ede000783898001e0f4e0007838c8001e0f92000783958001e0e620007839a8001e0eee000782ac8001e0f2a000783be8001e0ab6000783a78001e0a02000783a98001e0e82000783bf8001e0f2e000783bc8001e0e6e000783998001e0e5a000783e58001e0e36000783d48001e0e2a000783b88001e1136000784508001e09f60007827c8001e0c5a0007823a8001e077200078003800ae0f82002b801c800ae05b2002b8134800ae0076002b8153800ae080e002b80158018609c60061809f80186003a006180078018600e60061804d80186017a006182c3801860b4e0061802180186016600618334801860202006181ef8018607860061827b8018606960061830f8018607b600618167801860126006181db801860b1e08cc801cc0ee4007304ff001cc140400730503001cc0fc400730679001cc023c0073039f001cc0e84007305a1001cc05d400730507001cc17cc007300390030c09bc00c3045b0030c15ec00c3014b0030c004400c301cd0030c075c0091003982f9800e602ea003982d0800e6080e00398015800e6001e0039804d800e603aa0039844b800e610f600398478800e6077e0039827b800e607ce0039830f80af2000f03b90003c0004000f04ad0003c140c000f000b0003c1d2c000f07510003c1ab4000f00050003c13fc000f08930003c0c1c000f03f30003c0fd4000f06910003c13f4000f01070003c0b74000f01050003c12ac000f042d0003c10bc000f02df0003c0424000f070f0003c1dbc000f07130003c1e9c000f07190003c1f24000f072b0003c1cc4000f07350003c1ddc000f05590003c1e54000f077d0003c156c000f074f0003c1404000f07530003c1d04000f077f0003c1e5c000f07790003c1cdc000f07330003c1cb4000f07cb0003c1c6c000f07a90003c1c54000f07710003c226c000f08a10003c13ec000f04f90003c18b4000f04750003c0ab4000f01bd0003c0b64000f04e30003c0fc4000f06790003c023c000f039b0003c0e7c000f03a10003c169c000f05070003c17cc000f034d0003c1e74000f0007001cc21f40073026f001cc1e1c0073045b001cc15ec007305a3001cc052c0073025f001cc071c00730311001cc1e84007306f3001cc1bd4007307e1001cc1f94007307eb001cc1bf4007307f9001cc1f740073001f001cc1eec0073070b001cc1f44007307df001cc0bf4007302f9001cc1fec00730801001cc04c40fe1001f80c88007e032a00628003c17cc000f04750003c169c000f04ff0003c1d2c000f03f30003c0fd4000f01050003c12ac000f04ad0003c10b4000f042f0003c0424000f070f0003c1dbc000f07130003c1e9c000f07190003c1f24000f072b0003c1cc4000f07350003c1ddc000f05590003c1e54000f05030003c1404000f07530003c1d04000f01070003c1dfc000f07970003c1de4000f07370003c1ccc000f072d0003c1f2c000f071b0003c1ea4000f07150003c1dc4000f089b0003c2284000f04f90003c101c000f00690003c0074000f00650003c01cc000f02210003c02f4000f01d50003c0814000f00430003c0404000f04f70003c187c000f00170003c0f7c000f017d0003c0d24000f00630003c0f6c000f01950003c06dc000f08f10003c087c000f058f0003c07e400c1) (ReplayFast.packedGroup 3 0x7c90009c1cac002707310009c1cd4002707770009c1564002707950009c1df40027071b0009c1ea4002707150009c1dc40027089b0009c13e4002704070009c04fc00270013000ac0394002b04e3000ac0cec002b0349000ac0cb4002b0647000ac1da4002b020d000ac0f0c002b0289000ac1d94002b004f000ac0054006b06bf001ac04ac1011000380058000e0e96000381f98000e07ea0003816e8000e0d5a000380008000e09f6000380028000e09fe0003827c8000e0c5a000380158000e000e000381e38000e05b2000381d08000e0a06000381cf8000e0cf2000382838000e0be6000381a68000e08ea000382d58000e0e9e000382808000e0ea6000383488000e09fa000380838000e020a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f50009c0b74002706910009c13f4002701050009c1ab4002705030009c1404002707530009c1d04002701070009c1dfc002707970009c1de4002707370009c1ccc0027072d0009c1f2c002704ab0009c12b40027042d0009c10bc002702df0009c04240027070f0009c1dbc002707130009c1e9c002707c10009c0f1c002704ff0009c1c640027) (ReplayFast.packedGroup 0 0x27074b0009c0fcc0027))))
def a20 : List (Nat × Nat) := [(1,0x38019a0be05c02b815209e04e018008001f), (3,0x70033417c0b8057028413c09c030010006001f), (9,0x1fc0fc07c03b81c00d006682f81780ae05402400e0068030013c074031017008003e01d), (15,0x1d58e060e403f81bc0c804f), (21,0x3c41820be05e02e0140040)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ed000dc16940037049d000dc126c00370753000dc109400370489000dc122c00370423000dc0f140037009f000dc007400370181000dc02d4003701db000dc083c003706a5000dc259c003701fd000dc080c00370151000dc03d40037093d000dc1c3c0037076f000dc1c4c003707ad000dc1c6c00370723000dc1cac00370731000dc1cd400370557000dc00440037016b000dc058400370063000dc1e5400370559000dc1dec0037063903bb4004607d2001180e68004603a2001181e9800460b820011842080532001f00030007c1254001f062d0007c0b64001f03f10007c0ee4001f04910007c11ac001f000f0008c006c0023026f0008c11440023057b0008c00bc0023048d0008c05cc00230011001ac167c006b068d001ac06a4006b01af001ac0134006b0897001ac0ecc006b03bf001ac01f4006b0493001ac187c057d002f824a800be0c5a002f816c800be0922002f81f8800be08a2002f82bd800be0062002f801a800be093e002f81ce800be0942002f82d5800be0762002f8212800be0912002f8245800be0846002f8017800e607e6003981fa800e60ea200398455800e6020a0039816e800e6020e00398084800e606120039843e800e60e1e003983b7800e60e26003983d6800e60e3600398391800e60e5600398398800e60e6a003983bb800e60ab2003983ca800e60072003b8247800ee0102003b81298096200730491001cc00d40073049f001cc11440073013d001cc063c0073049d001cc126c00730753001cc1d0400730489001cc108c0073067f001cc06a40073022f001cc06cc00730039001dc124c0077061f001dc00ec007f0163001fc1e14007f03550489400ee0c3e003b80d8800ee0352003b80c0800ee078a003b8014800ee0766003b8372800ee0b1a003b82c8800ee016e003b84b2800ee0786003b81f580b32005302bb0014c0afc005303e70014c0d54005303bf0014c1e1400530113040c4009e005200278013800ee0dda003b82fe81d92007303ef001cc166c007300ff001cc21d4007306e5001cc022c007300ef001cc018c007301e10373400d608a2003581f4800d602de003582d1800d6029600358346800d60352003580ef800d60dca00358009800d60186003581d9800d60926003581f3800d60c3e02ba8018c0fc40063067d0018c19ec0063016f0018c086c006301df0346400be092a002f8316800be05b2002f824e800be0e8e002f83a4800be0e96002f845b8002a003703f1000dc0ee40037049d000dc126c00370753000dc1d040037046b000dc109400370489000dc122c00370423000dc09d4003703fd000dc001c00370025000dc0fcc003703f5000dc0414003702dd000dc041c00370109000dc1dfc0037070f000dc1e5c0037076f000dc1de400370713000dc1cdc003707ad000dc1ccc0037071b000dc1cb400370723000dc1c940037072b000dc1c7400370731000dc1ebc00370735000dc1c5400370777000dc1dc400370559000dc1e5400370019000dc00540037048d000dc05cc0037093b000dc069c0d190019809e80066113a001980d380142002b03c1000ac18b4002b049d000ac1094002b048b000ac123c002b004501394003e0796000f824a8003e0c5a000f816c8003e0772000f82358003e093a000f82128003e0916000f83a78003e0932000f83a38003e0e92000f83a58003e0c3e000f80038003e0762000f81848003e10fa000f81378003e08a2000f82bd8003e0b36000f80058003e078a000f845b8003e04a6000f82468003e00a6000f812c8003e02e6000f803e8003e0022000f83258003e049a000f83018003e112e000f83028003e0582000f804e8003e06aa000f80248003e0296049e8005c11440017059b0005c15ec001700f90005c1694001703f10005c126c001704890005c108c0017048f0005c027c0017000b0007c0fbc001f018d0007c003c002b0013000ac127c002b039d000ac1284002b01e5000ac0604002b0659000ac199c002b00f1000ac03cc002b06e5000ac088c0439001381f48004e02de001380dd8004e029600c28007c166c001f01d70007c0774001f06e50007c03c40ccd000b82cd8002e07e2000b81f18002e0cfa000b833d8002e07d2000b80b78002e1236000b80c08002e03be000b80ed8002e123a000b80d18002e016a000b84758002e007e000b800c8239a000f07490003c1d1c000f03f10003c0ee4000f03e30003c11ac000f049b0003c1274000f04250003c1224000f048b0003c108c000f02750003c0ff4000f01430003c0014000f08a90003c1234000f01730003c01f4000f000f0003c225c000f009b0003c06bc000f00310003c00bc000f019b0003c0674000f00210003c008c000f001b0003c0634000f01870003c0624000f08690003c05fc0cf5000580a1800160e8e000583a58001601f2000582d28001607e20005824780016013e0005800e80016000a000780c68001e000e000b824f8002e073a000b82508002e0cfe000b80c08002e036200b48003c0fbc000f05a50003c05bc000f01bb0003c19d4000f01ab0003c08bc000f01b10003c0874000f00f5046a4001607e2000581f1800160cfa0005833d8001602de000580c0800160336000580d8802d20007000b0001c1d2c000703f30001c0fd40007074f0001c1d44000706ad0001c1a44000702df0001c0b74000700010001c10b4000704ab0001c12b4000704fb0001c140c000704750001c13e40007042f0001c1404000704fd0001c18b4000707530001c0414000701070001c0424000707410001c1dfc0007070f0001c1e5c0007076f0001c1de4000707130001c1cdc000707a70001c1ccc0007072d0001c1f2c000700050001c13fc000703070001c224c0007002b0001c0ee4000700070001c0f1c000706b50001c0b64000706790001c0e6c0007039f0001c0e84000705070001c17cc000700030009c1f04002705a10009c05d400270013000ac09bc002b045b000ac15ec002b014b000ac0044002b01cd000ac075c0091) (ReplayFast.packedGroup 3 0x4a30021c1674008705f30021c1b1c0087001b0021c123c008700150021c1234008701710021c01f40087002f0021c00d40087064b0021c1da4008703590021c0b84008700390021c00fc008707350021c1cc40087072b0021c1c8c0087071b0021c1eb4008707130021c1dbc0087070f0021c15f400870589049b400fe0e7a003f82ce800fe07d2003f82ab800fe0076003f83ca800fe0efa003f8493800fe1256003f81f5800fe03d2003f80df800fe071a003f83cc800fe0632078e801dc155c00770559001dc1dec007705b5001dc16dc00770777001dc18dc0f1d00398173800e6062e0300801ac0ba4006b0375001ac0cdc006b028b0199400be030e002f80f3800be02f20964800dc17cc0037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x45807c8011607e2004581f18011607da004580f2801160302004581d2801160cb20045846f801160cce0045803e81232008704970021c1264008703050021c0ed4008706910021c1d2c008705a50021c1d1c0087058b0021c1d24008703f10021c12740087049b0021c1d4c008704250021c12240087048b0021c108c0087067d0021c19ec0087) (ReplayFast.packedGroup 0 0x4583a580116013e004581e280116031a004581f7801160e8e))))
def a21 : List (Nat × Nat) := [(1,0x1c00cd05f02e015c09e04e018008001f), (2,0xe204041c00c105d82b013c071030012406002f010007803a011), (3,0x38810107003341820bb05c02c014209e04e02400e206002480c005e01e), (5,0x101070030416e0ac04f02600e206002480ec06e030017808003c01d), (7,0xe4070033417c0bb05c02c015c0a104f02701080710300124080030), (8,0x17804001e40e807203401800b405402400e0030012), (9,0xbc02000fe079038812406e019), (10,0x1c80e006683041760b805802a413c099042018005801e), (12,0xeac7032aa039012008404001c40c804f02480c005a02000e804401c004), (13,0xe407002ec13c08404001f40f2071030012007603801800bc05a02000f0074030011), (19,0xaa808402780bc01e004), (20,0x3971c0c2e20f907202f81700b705902580dc068032013c092036), (23,0x10007d03a01c40d606801e00ec06002f), (24,0x80830413c07e038818009e04901800bc03c019), (26,0x7f83b81d60cf06682ec15a06a), (28,0x7f83b81b60d0067833418c04e), (29,0x1bb0d5e0da), (31,0x1cb0d5e0ff07b03b81c80e006d033c17c0a804001f80fa079038818007803b01b80c0052026), (33,0x4041c80e0066830417c0bb05c02c013c09904201f80e2060027012006002f010007803a011), (34,0x1c408083801920b8058027813207f03e81c40c003c01800bc05a01e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x2110032c015c00cb06e90032c087400cb03d70032c0f9c00cb01c50032c0d8c00cb015f0032c0f9400cb0967042f4013e00fa004f82cc8013e03ca004f84938013e031a004f81f78013e01f2004f80168013e043a004f81f38013e038a004f80e18013e00a2004f802781e52008700030021c12440087000f0021c125c008706910021c1d1c0087074b0021c03e40087046b0021c16940087058b0021c12540087062d0021c0b64008703f10021c0ee4008703e30021c12740087067d0021c19ec008704a30021c1674008705f30021c010c00cb026f0032c114400cb057b0032c019400db018f0036c01ac00db048f0036c22dc00db02530036c123400db007d0036c05c400db09370036c0ef400db02970036c0a7c00db03df0036c0f0c00db01a30036c06cc0ccd006b8248801ae031e006b82f9801ae0d22006b83a3801ae0b3a006b83a5801ae01f2006b82d2801ae0b16006b81dc801ae07c6006b804f801ae0302006b8030801ae075e006b812b801ae0192006b80d9801ae01ae006b8407801ae0dba006b84a2801ae077a006b81ed801ae0502048c8032c0c2c00cb03b10032c127400cb04250032c122c00cb04990032c21f400cb06c70032c018400cb048f0032c094c00cb00530032c096400cb064b0032c090c00cb02e10032c197400cb02eb017f401860be600618348801860e8e006182ce801860e96006182128018609160061804f8018603020061803080196091a0065803e8019602e209568030c0f1400c3030b0030c0ec400c303ed0030c1a4400c3074b0030c169400c307470030c162c00c307490030c092400c302590030c0eb400c308c30030c02d400c300f50030c083c04050043824b8010e0d22004383a38010e0cfa004382ce8010e0cf6004382488010e0e960043807c8010e07e2004381dc8010e07c6004382358010e04ea004381fe8010e076a00438021801860036006180c78018602820061801280186002a006182468018600fa006180b880186018e006180d98067200bb070f002ec157400bb055f002ec1c3400bb05fd03b1401460ab2005182ab8014600760051831d81e3a009f03e90027c1d04009f00630027c1e14009f002f0027c0c8c009f03e501b1400b6044e002d8115800b6045e002d844b800b6018e002d8016819d2009b04910026c0634009b07470026c1d2c009b00f90026c1694009b07490026c0fc4009b062d0026c126c009b049d0026c1094009b04890026c122c009b04230026c027c009b001d0026c0114009b04a10026c0e74009b049f0026c1674009b01bb0026c0124009b06670026c0324009b03bf0026c022c009b00890026c0ebc009b00210026c0134009f007d024640136078a004d830f801360782004d8125801360506004d8364801360d0e004d819280136077a004d832e801360c96004d847080136051a004d81ee8013606de004d81688013610d2004d81db82392009303c50024c0fbc009305a50024c08ac009308d70024c03d40439) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x25841f816c2004703ed0011c0f140047009f0011c060400470659033340076077e001d803e80076091a001d81248007606520282800ac1244002b018d000ac1a44002b0747000ac1d2c002b00f9000ac0fc4002b03b9000ac11ac002b0275000ac0ff4002b03b5000ac0144002b04a1000ac0e74002b049f000ac06ec002b0021000ac0054003b009f000ec00740047004d0011c0124004704990011c009401910021824f800860376002182ce800860922002180c68008607de0021807c8008608d6002182d2800860b160021824d8008609120021821180086091a0021803e8008612b2002184b98008612e2002180108008e00460065810e80196042e0065807a8019603da006584748019612ea00658412801960b86068a8028c124400a3018d0028c0fbc00a306910028c1d1c00a3074b0028c03e400a305a50028c0fc400a304890028c122c00a304230028c109400a3005d0028c1dbc00a307130028c1eb400a3071b0028c1c8c00a3072b0028c1cc400a307350028c00ec00a307950028c0f8c00a3049d0028c126c00a307530028c0fb400a300450028c0e9400a300150028c0c3c00a3048d0028c013c00a3007d0028c0f6c00a301650028c05b400a300630028c02a400a301790028c199c00a300650028c06cc00a3014100cf400ee0ab2003b8028800ee0076006d82d9801b60c7207768032c0fa400cb01e50032c063400cb03ef0032c03e400cb05a50032c199c00cb09250032c08ac00cb) (ReplayFast.packedGroup 1 0x25833380096124a00258115800960366002581088009610460025802b8009600aa0025837480096043a002580cf8009612ce002581e680096038a00258096800960bf6))))
def a22 : List (Nat × Nat) := [(10,0x101072038019a0c906082f81760b805802b814209e04e024010807f038818006001e), (14,0x7c83801920b8058027812206001b80bc04e01e), (16,0x1f00e005d82b815009e04e02000fe07103000ec06e0300100078030011), (17,0x4001f40f407103700f807803b01800bc05a026), (18,0x3f81e00ea04001fc0fa07a03901c40dc06c035813007c03c01d80dc06002f015009803a012), (22,0x17f05702a010007103701a007c03001780a404c011), (29,0xdd86af), (33,0xe4070033417c0bb05c02c015c0a104f027010807e0388180080030), (36,0x25e0bb04001fc0ec06e01f00ec06002d015008003a00c), (39,0x1d58d5e0f907203801b00c905c02b815008003f81f40e206803000f007603701800bc052011), (46,0xaa4084), (48,0xe006683241760b8058027812208e04001f40f207103000c005e02d010007803a014), (53,0xe006683241760b805802b814209e04882000fa079038818009e030016807803a014)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1218 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 31, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1218 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<95) : outRef i%2≠0 → outRef i/2<1218 ∧ newAt (outRef i/2)=i := by
  by_cases he0_1 : i<64
  · have h := routePg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := routePg1 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<95 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<95 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<95 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<95 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<95 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<95 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<95 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<95 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<95 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<95 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<95 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<95 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<95 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<95 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<95 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<95 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<95 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<95 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<95 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 2, newAt (1216+i.val)<95 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1218) : newAt i<95 → wantedMask (newAt i)=get4 s23 i := by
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
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<6247 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 31, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<6247 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<95) : outRef i%2=0 → outRef i/2<6247 ∧ wantedMask i=rootMask (outRef i/2) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H2_R2_H2_R2_H2_R2.H1 := by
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
