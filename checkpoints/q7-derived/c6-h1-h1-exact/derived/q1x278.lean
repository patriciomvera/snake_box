import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x1af86bd0f8481720583eb1add8386085804241c24a095825009301dd14281f7077853e1c941bb06e87211c7c71e048c4fe04a458f03f0582102c3f704581d3047c29a0a600f403c81b00a2428503b01ab08c8229022c21d086421806981a40014169057815a056407e01f40e5038c0e2 else 0x165059834944090ffcb420ff840230f8b3c0ff0b3b1014cd51010b3e0ff4b3d30dc40030d8b3861f18656125824601ccd729a426509b0269099984860e8c3f28d81fd07f81c52e0c1c42df8b7a611cb4304e0a2e04e813b041ca950414a8e2a2c3f91b283e420843ee1ae89080fd43f3) else (if page < 3 then 0x83020b08d4239072c1c8408101f62a588b61a4f70051c14605e4178042cfac3eac0ac3e40f8e02a4f873e14f810298f803dfd897622987f61a184c60f9827602893c24f4cf8251c97f246090d370c913243c917336491b370988961f86fb1c1072f2e2872a612855c29b0560166ca9b else (if page < 4 then 0x24c092742f50b924b90bb20bc83141c883420b9075445107120cc82d41d0832453907319406d91b846d8402c6dd40206dc44446df40286de44950091059005104c41241bc41510510b51039001104506c41acffc62ad8a1626588d613d841603427b09e82aa0ab82b162a907641b4f72 else 0x621584437d8df337b8df037bcdd5375cdd43758dd863d18d862b588461b1851603d0e03434d06342cd09341cce733910c633950c833990c93131078312cc5241ed1cf41e92042d30b51404cb4e4040b4d4730b502d3d1df635d8ac620d850437c965258c961257c92824b492524bc926))) else (if page < 8 then (if page < 6 then 0x4c653184d4134d4d2d34a4d24f493d28f4d3d2cf4e3d4d2533d30f4f46dcf544950f5546e92554a6d907641990363dd8b06249887615184660b8ec33af8ebc3aed90564098f663558c762bd88661b9853611582d3a88e9f3a78e9b3a712a439f8e8239f4e813a0d20964058f563198ae else (if page < 7 then 0x575ca4725a096c546946f5555474545151351a55561ff4801200140e5035411537d40c54d940f53793da1a606a91a686a11a7057a15f536214c83cd0f383cf0f4c3d10f4138a515027f4d71439508140208414144c9940950154034c8d3cd4f1d3b04e5d392052d3a44e613944e4d31c else 0x59b563e590d66e5a3d64159b1531397ce5b3a18e8b5500e8a53b0db236b0dda3770dde52115fc522162957d948b52055f8521962657d0cc53330cca331d44c51415e051495e25850c1a30b0c1f307541a50754182dbd3e54f8d60d2ca0b312cb8b2d4ea15dd4e9ca7f2a053704db936d)) else (if page < 9 then 0x581560458291ab46c11ae46b51ac569159d568176b5d155a15d195a35d2176a5e1577e4561565557972c5db552b54c152a5c1974b438949b5251700525d726526549352590cd436d0da43750dc419d0663fdcff03fd4ff35b4d3743e6cf9a5638f353d04f3b3cd8f653da4f6b3db5642 else (if page < 10 then 0x314cb8f2d48aa0297898f20d47341b8c5a115204180ad823d073817e04452f74bd92f44bcd2f200056c15e356bf5b0978e5b117905b016c35e3d6c55e456c65e497ca4b9d2e45aa92cd4a5d2964a4d24b49292495d31660597165e5d3d7a55ee16485939211483d63258c563747b11eb else 0x1d1c6901a3068119e466c198c64a187c61017fc5e9175c5bf13cc4ee13a44e0132448e11f846e11743c80f143c10ed43ac0e843980df83640d543450ccc31f0c342fa0b902cb37116c83de92fc4bc52d34a7126b496d22a48711fa46ed17f45a914543e907c4054fbf3b74e0834d4cf5)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x3becef2364cd623310cc132c8caa327cc9331f8c623048c0f3028bff2fd4bea2f84bc72eb8b9e2c98b242c84b192c48b072bfcae82b0cab128a0a252880a1628409f927609bc23b88e9237c8d823288bf22a489c223c87f21b885d21247f31fb87e41f747d21f247b21e287791d9c757 else 0x47391ca453d02c1514f9344400cc20acc463ab8e7220a4c4139c0dff36fc6d02d10dbd151ca5d350ca562948a5014fc09614e809514e045e112c44a06a81a102141b403e0094658995b6531284490523d48e519c465918b427d09b4245088417905a414104840ecf273c90f1f3c48f09) else (if page < 14 then 0x5d6d3133de4f765a7555a58b568e556562b5a35600548168257fd66b54915fe59a94e257415cf5a013374cd95c74cb94db4f553d24f313c94f153734da13664d7535b4d5d3514d3d34c4d213384cbd32a4ca13254c7d31d4c693164d4d3204c5511944611d249ccb8e40bd2053ef11cb else (if page < 15 then 0x1bbc3e737846e5373c55630796fb4c1d37d04d54d4070130a39cc3d617b52923410c431550d0a25900d03cf8f311a6cf3d2cbc6a03cc0cc807712c44b0869d37c92ba3ae896237c4ff433f820139e8b404bf8f40483494a3add3463ffd6665f057c05efd5c15ec57a35e694d05ded767 else 0x3fe012c0fa53bb0fb4e603cd0e9a57c96182010d023a656f759d16731aa169837d137f33e89502544e754b8c91a02e4254434c3f65af0ea04b7c81f5488e5e4b0542d5a9c12d04ac13f4e1971f5a5142f09555211c0454b252d42e3ce4d344de97345b1c1d604649410fc895c1544828))) else (if page < 19 then (if page < 17 then 0x33349713d0883826a89a949c51b443ed12342bc6ab46f91dd453114b442106811211fb480803f02f929a3d156b43bf10a95a28e6959a0db84b4994e653594a65219476515944650d941650193f64f593c64ed93664d593464c991264380330970403371ceb814313001acc4fc4da4600 else (if page < 18 then 0x259813e59413084e207fb4aec6ec4ee95691ac14da4d1c3d95a992b224cd2b14cc494f1ad133451c1311220d50f559862036ed511559cdeb37a8a2c1bb556a2514904364967e2538e9055b13c410bc017005443f10f00182db071415c4524149452006700db43a4f773a4cd3644e11ef else 0x352844933d8cf72cdc58d2990c1739b4c23460175239a824710205093a752bf1ad40b84fc937e4fccc1820906e60fb0c260ae091f0f7ce64097d38909041d4153424f0910f3a04801390474e6e00401ff098cc281bf8a66091400f095c0a05a2c0122d4d51f024d4d5141c6ea39e5306)) else (if page < 20 then 0x45a09724fed54f552881207e124257cd5275a9025931c8ce05ad88ab09a963858e464c3804cd604b813142e132b593d44d4c2d2c623f48aa4ba96254ef92b5247842d3958e573a4554d4a3080e5f106bc205162229a0b4157c10d24a0d7c24c40c4700f82585a6830f37956a932f0dce else (if page < 21 then 0x245855715303ae240877a2450915240c6eb4af519110b03f154491850980948241480b0fd03a233f131455b8e652fe8cfd3d211c2469883609f004544383ea0dc86ae4310bad4938c2d2cc92dc552c80751797c301042535af49120a6d491096d6bb470c98348616b554301e9582d56d else 0x19632404efd20646b637143b033fd7213cc8f1c310146d53585d81b0c12255ac54a286c0ba)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0x25a02240098113005e015c01c805b0062023c0058033007e0164206818d007605a401a8025012a061c01b80190022041c0148047001a00240008015013205b401680230fa6014415e80a70282060c001809f010205bc05780e9021200f400b80a300da010c0158027003e006c05880c1015a001c0458041 else 0x1dc035800f01360b5c01082ad00a602cc002801d02e202740ec8161)
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x13c04f013c04f013804f013c04f013c00b013404f013c04f013c04f013c04f00e003200e804f011c01a013c04f013c04f009004f002800000cc00e00bc03900a402d00d003700ec01d0024025002002c0070049001c0440018028003402000f4027013002300d402200080450054021 else 0x13c04f013c04f013c04f013c04f013c04f013c010013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c004013c04f013c04f013c04f01180050044003013c04f006004f003004f0050042012c01f013c02b013c04f00d804f000403e013c04f013c013) else (if page < 3 then 0x13c04f013c04f013c04f013c043004801e013c02e013c04f013c040013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c017013c04f013c04f013c04f013c04f013c03f013c04f013c04f013c04f013c04f013c04f013c04f00f004f013c04f013c00f009804f013c04f else (if page < 4 then 0x13c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c041013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c030013c04f00a804f005804f else 0x13c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f))) else (if page < 8 then (if page < 6 then 0x13c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f012804f013c04f013c04f013c04f013c04f013c04f013c019013c04f013c04f013c04f013c048013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f else (if page < 7 then 0x13c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f else 0x13c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f)) else (if page < 9 then 0x13c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c031013c04f013c04f013c04f else (if page < 10 then 0x13c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f else 0x13c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x13c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f else 0x13c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f) else (if page < 14 then 0x13c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f else (if page < 15 then 0x13c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f else 0x13c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f006c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f))) else (if page < 19 then (if page < 17 then 0x13c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f else (if page < 18 then 0x13c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f else 0x13c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f)) else (if page < 20 then 0x13c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f else (if page < 21 then 0x13c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f else 0x4f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f013c04f)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x30808403e0198202100f8066100f80640238404201f00ec1010807c03b0807c03a0118403e01d00cc7c23b1f08cc7c2230407e02100fc7813c03e010007c03401600747813c05e01f008003e01a00747813c05e01f008003e01600747813c05e01f007c03401600747013805c010007403401400647013805c01e008003a01a00a47013805c01e008003a01a00647013805c01e00740340140065d010807402b6c07601f00ddb00f806c017d807c03600bb603b00e806ed807c03a01bec03e01d00dc60130038010006402c01400446013005801c008003201600a46013005801c00800320160045701b807c02fb807c02e007dc03e01900bf102880c402304062021008c40120050010004401c00c004440120050018008002200e006440120050018008002200e0045f027807c01f3c05e01f007cf017803c00f3c03e00f003cf00f803c0173c05e011007cf00f804401ff008803c00ff008803c017b409a02d006cd016807401b6807401a0059a02d00880366807402200db403a011006da01d006802e6804401a00b840220090028008002400c0049202900c8026480a4022009920190088026900c804401348044012005c8044012005a4032009003c9008802400f48044012007,0xe4e0e200df20dc50d970d690d3c0d0f0cf90ce30ccd0c9f0c3b0bd70b730b0f0aab0a4709e3097f0951092308f508c8089a086c083f07db0777071306e506b8068b065d062f05cb0567050304d504a70479044b041d03ef03c103950369033b030d02e002b202840257022a01fc0198016a013c010e00e100b40088005b002d0000) else (0x5b80dc04e017b701c80dc02f0207102080c788104062011e2031014804788104062029820310148047880c405a011e204101880b7880c405a029c405a029008c101880b4053c406202f008f102080c405f0406202f008f101880bc053880bc0520118203101780a7880c405e02dc405e02d008c101880bc05b880bc05a0299784b65e12997847e5e119978447881bc06202f9702b80dc03e01800bc0540269702b80dc03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00e9702b80dc03e01780a804c00e96847e5a11de206d01880b6580ac03600f006002d0150092580ac03600f005a02a0120032580ac03600f006002d0120033580bc05600bd603b01780afb01780ac017ac07602d015f602f01680ae5211fe206901880a6500a801c00c00520260120022500a803400e00600290130092500a803400e00520260120022500a803400e00600290120023380dc04e007ce037017809f7017809c00f9c06e029013ee02f014809f08104042011c2041010806608084032011c204101080760808403a0118202100e80670810404201fc202100f80460808403e011,0xd430d140ce50cb60c880c5a0c2c0bfe0bd00ba20b740b470b190aeb0abd0a8f0a610a340a0609d809ab097d0950093a0924090e08f808e208b4085007ec0788072406c006aa069406660602059e053a050c04de04b1048304560440041203ae034a02e602820254022601f901cb019e01700142011400e600b8008a005c002e0000)) else (if page < 3 then (0x53019806c02e014009a04a00653019806c02e014009a0440065d026811401bb409a04b006db027812c0173c09a04b005eb02781340976c09e04d025d2428349097d242534806401a00b005002481180894806401a00b005002481180114806401a00b0050024811001164092047004d1024811c0133c092047003e7027812408f5c09e049023e2813408a005c5032813408b8a055026811714092045002e28194092045c502a812408b8a04d02481166812408a005ca04d0248116a8134092045a084de8212fa084b682129a0847e8211da0846682111a0020008203e01e00e0060020a0030008203e01e00e0060020a0030010004101f00f0070030a0030010004101f00f0070020c102080fc043fc07e03700ffe037017807ff80fc076037fc07603700fc101f80bc03f0407e03700fc101f80dc05f0407e03b00fc101f80ec06f3b097cec25b3a05d00f807803b01900a80353a05d01e807c03c01d80c80357607b01d806eec0f603b015dd80ec05601b9b847e6c07601f00e006e032013005a6c0b603b00f8070037019009a6c0b603b00f8070037013005adc0ee03700bdb81dc06e027,0xd2f0ccb0c670c390c0b0bdd0baf0b810b530b3d0b270b110aad0a4909e509b70989095b092d08ff08d008a108720843081407e507b60788075a072c0716070006ea06d406be06a80692067c061805b4055004ec04bd048f04620434040703d903ab037d034f0321030b02f50291022d01fe01cf01a0018a012600c2005e002f0000) else (if page < 4 then (0xfe06102f807f0817c09e01ffe06102f813f0817c0ae04fc205f02d807f0817c0b604ffa05d0268077e81740aa01dfa05d02a8137e81840ba01dc205d0268077e81840ba04dfa06102e8157081740aa04dfa05d02d8076e816c09a01dfa05d02d8137081740b601dfa06102e816f081740b604dac03600f005902b0150090018f20590248067c81840b2019c20590248067c81840b2049f205902a8067c81640aa049c205902a8067c81840b2055f205902b8067c81640ae049c205902b8067c81840b2057c205902b8127881840a2011e206102881278814409a011c20510268047881840a204de205102780470814409e011e2061028813e8813c092011e205102781268813c09a011e205102781370814409e04da204f02681269e141a784ee9e137a784be9e11fa784769e111a703380dc05e028013c09400ea703380dc05e028013c08c00ede04f023803f7813c09600fde051027803e9a141fa06d02e8137081740a204da603300d805c0280134094044,0xb980b6a0b3c0b0e0ae00ab20a840a560a2809fa09cc099e09700942091408e608b8088a085c082e0800079c076e0740071206e406b60688065a062c05fe05d005a205740546051804ea04bc048e04600432040403d603a8037a034c031e02f002c202ac02960280026a0254023e022801c401600132010400d600c0009200640000) else (0xbc84b6f211dbc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e00f207603a01a00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038fe07702b80dff81dc0ce037f207702b80dfc81dc0ce037fe07903b80dee2161b8853ee2141b884b6e2129b8847ee2111b803c010007103701b00d0050b803c010007103701b00d0030b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030fe06f02780bf7819c09e02ffe06f033813f781ac09e02ffe06f035813f881bc09e02ffe071037813fe81b409a02dfa06d0328137881b409a02dfa07103680b7e81c40da04dfa0710368197e81b40d604dfa07103681afc81a4092029f207103480a7c81c40d2049f206903280a7c81a40ca049e206903280a7c81c40d2065f206903380a7881a40ce029f2071034819ec214fb08506c212db0847ec00e004001840bc05c02c0142c00e004001840bc05c02c0082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b80580280083f817c09e01ffe05f02b807ef815c09e01ffe05f02d807ef816c09e01f,0xda80d920d7c0d180cb40c500bec0b880b5a0b2c0afe0ad00aa20a8c0a760a600a4a0a340a1e0a0809a4094008dc0878081407b007820754072606f806ca069c066e0640061205e405b60588055a052c04fe04d004a204740446041803ea03bc038e03600332031c030602f002da0276021201ae014a00e600b8008a005c002e0000)))) else (if page < 8 then (if page < 6 then (0x324122089042d48244112085c9054822410f52099044821f24122089043d4824411208799048822410f020710308106040f2061020c081e40e20418103e81840830207d0388106040fa079020c081f40f20718103f81840830207f0388106040fe071030c081fc0f20418103f81e40e30207f03e8106040fe07d030c081fc0fa0718103f81f40f37f0bedfc2f37f0b8dfc2c37f0a0dfc25f7f096dfc23f7f08edfc2337e07f02000fe07a03b01b807d7e07f02000fe07a03b017807d7e07f02000fe07a037017807d7e07f02000fe076037017807d7d0bcdf42e37d0b0df429b7d0a4df42837d096df42537d08fdf423b7d08cdf01f808003e81e80e806c01e5f01f808003e81e80e805c01e5f01f808003e81e80d805c01e5f01f807d03d01d00d805c01e5f01f808003e81d00d805c01e4081fc0fa07bfe07b02d80eff81ec0d603bfa07b02d80efe81ec0d603bfe07d03d80eff81f40f606bbc85c6f2161bc8526f2141,0xb260af70ac80a990a6a0a3b0a0c09dd09ae097f0950092108f208c3089408650836080707d807a9077a074b071c06ed06d706c106ab0695067f06690653063d0627061105ad054904e50481046b0455043f0429041303fd03e703d103bb03a5038f032b02c7026301ff019b016c013e011000e200b4008600580042002c00160000) else (if page < 7 then (0x16e0af054829f901580a80528288108024e005082781380980480083801800a104f0270130020e10608284133c20a104c8247841820a104ef0828413a091e10508274133820a104e82668413a099048f0837414209dbc05002741340940460073701780a004e826811801cdc05e028013a09404600737413a095046d0827412a08ddd04e826c11bba09d04d825674136095046ee828413a09ba104e826c11b4209d04d8256ec13a09b045dc028013209604a0220031b00b8050026412c09400c6c02e013209604a0220031b00b8050026412c08800c6c02e014009904a0220031ac09e04c025c12408600b6b02d813c09804b824802d6e09904b821f5013809804a8248108014b0050024411c08c0440043401400910470230110010d0058024411c08c0440043401600a00488238118010d0058028012208e0440043401600a00488230110010910478234113de0cf057823f3815c09e047822810c00ecf057823c10f9e0af048823fb419a0ad046d0827412208dcc056027011a08a04200333415a09d046d6827411a085cd056824411b9a09d0488236b413a091046d6824411a085cd05682341175a091046822fa41920a9044d882a4122089a104c8244113900a804c022410c0840046482a4132089c90548244113920990488226a4132091044e48264112085,0xf410f120ebc0e660e100de10db20d830d540d250cf60cc70c980c420bec0b960b670b380b090ada0aab0a7c0a4d0a1e09ef0999094308ed0897084107eb07950766071006ba0664060e05b80562050c04dd04ae0458042903fa03cb039c0346031702e802b9028a025b022c01fd01ce019f0170014100eb00bc008d005e002f0000) else (0x7f82fc1760b7bf05d82dc15ffe0c105f82bffc1820bf05bff830417e0bbc105f82ec15f820bf05d82dfe817c0bc05d82c815409afa05f02f01760b204d00ebe81780bb05902a813403abb055826c0777e0bb05580eefc1760ab04dde82ec15603bf605f02e016e0b2053025bd817c0b805b82c814c036f605f02e016e0b204b00dadc14e09701bdf82dc12e037b905b829c06fe20b10548247c41820b1054f882c415a091f106082c415be20b105682a7c41620af048d882bc152091c105882bc153620af0568247041620af056d882bc15a0a9be05802bc1540a604700bbb817c0b005782a814c02eee05f02c015e0aa04700bbb817c0af055029811c02eef057829c11fde0af055823fbc15e0ab053f782c415e08fef05882bc14fde0b105782aef01600ad055029011802cec05e02c015a0aa05200b3b01780b005682a811802cec05e02c015a0a404600b3b415a0a5046f682b415608dad055829411bd40ae05602ac14408a0155d82bc15608bbb05682ac117760af05682aee01600a90530290110028e805c02c01520a605200a3a01700b00548298110028e805c02c01520a404400a2c41520a5044f482e41520a7a90538294113cc0ae054029c1440860137302d815c0a7051021804d6e0af053821edc1520a7043d782a414e087,0xef30ec40e950e660e370e080dd90daa0d540cfe0ca80c790c4a0c1b0bec0b960b400aea0abb0a8c0a5d0a2e09ff09d009a109720943091408e508b608870858080207ac0756070006d106a206730644061505e60590053a04e4048e045f0430040103ab037c034d031e02c80272021c01c601970168013900e3008d005e002f0000))) else (if page < 9 then (0xf90748324153e20e906482a7e41e20e9054f083781b80d806802800c10007083781b80d80500182000e106f03701a00a00304001c20de06c03401400608003841b80d806802800c1010708374143c20dd0688287841ba0d9050c041c20dd06cf083741b20d1e106f8364143c20df06c8347841be0dd050f0837c1ba0d1e106f83741b30107f83841bf0107e83841bbc00dd06d035019809c02e7e83841ba09de106e833413bfa0e106e8336020f90708367e41b20c904cfc83841b2099e106c8324133f20e106c8326020f10708347c01a20ce0660320120050f10708344123c20d10648247c41c20d1064f0834419a091f1070834419bc20d106782474419e0c9048e8833c19a091df067823c09fde0cf065813f7c19e0cb027f7834419e04fdf068833c09fd80dc06803341940c40267603701a00cd0650230099d00d8068032418c0c40246c03401920c60620220091d00d8068032418c0880247403601a00c90620220091d20d906483173c1920c7043e6831410a045c9062821408b0006082f81780b805802830417c0bc05c02c014004080030417c0bc05c02c00810006082f81780b80500102000c105e02e01600a00206082fc142041c105f82c4083820bf05c81070417e0bd020ff82fc1760af,0xe8c0e5d0e2e0dff0da90d520cfb0ca40c4d0c1d0bee0bbf0b8f0b600b310b020ad30aa40a750a450a1509bf099009610932090208d308a408750846081607c0079107620733070406d506a606770648061905ea05bb058c055d050704b1045b040503af0359032a02fb02cc029d024601f00199014200eb00bc008d005e002f0000) else (if page < 10 then (0x2b405b5602ba9014d3809e9404b420219d00ecd806e640332e0179500ac880463c01f1a00d8b005c480261c00f0107f03f01f00f00700202020fe07e03e01e00c00404041fc0fc07803801800808083f81f00f007003001010107e03e01e00e00600202020f90708306020f90788306020f90788386020fd0708306020fd0788306020fd0788386020fd07c8306020fd07c8386020ff0708306020ff0788306020ff0788386020ff07c8306020ff07c8386020ff07e8306020ff07e8386020ff07e83e6000ff07d03d81bc0be03f7f83e81ec0ee06f02f80fdfe0ef06f82fe000fd07d03d01b80bc03e4001f20f607a03a01700788003e41ec0f406c02e00f1f20f607a03a01b00b803c4001e20ee07603401600708003c41dc0e806802c00e10007883b01d00d005801c3c41da0e9068c041e20ef058f883bc1d20b1f107783b4163e20ef0768347c41de0ed074c041fe0f1077ff83bc19e0afff07883bc15ff80f007683a81c80ac0367e03b41d40e406602b00d9fa0ed06682b7c41da0cd056fe83c41da0adf807803a41cc0e406401a3e01e00e90730390150068,0xce20ccd0cb80ca30c8e0c790c640c4f0c3a0c250c100bfb0be60bd10bbc0ba70b920b7d0b260acf0a780a2109ca099a096a093a090a08da08aa087a084a081a07ea07ba078a075a072a06fa06ca0673061d05ee0597054004e90493043c03e5038e035f032f030002d102a202730243021401e5018f0139010a00db00ac00560000) else (0x79827813801e00e7e03cc13007c00c7c03cc13007800c7983c013007000c79838013006000c79833813004e00c79833013004c00c79830013004000c7982b813002e00c7982b013002c00c7982a013002800c798260046018f304f026003c018f304e0260038018f807981e0027e60f0038004fcc1c0060009f9833809c013f30600100027e60a8014004fcc13c01e009f98270038013f304c0060027fc0f304801f8021f80f304801f0021f00f304801e0021e60f004801c0021e60e00480180021e60ce0480138021e60cc0480130021e60c00480100021e60b604800d8021e60ae04800b8021e60ac04800b0021e60a804800a0021e60900118043cc13c09000f0043cc13809000e0043cc13009000c0043cc1200130086282ec16e04501d80df8a0c4e2811202081ff03ffe81f7e40f3e6073f1038f781bfb40dbd2069e1030ef817f740bbb2059d1028e68137240938e047bf01fdc80e6c40635e02f,0xaf30ab70a7b0a3f0a0309c7098b094f091308d7089b085f083007f407b80789075a072b06fc06cd069e066f0640061105d50599055d052104e504a9046d043103f503b9037d0341031202d6029a025e022f01e601d001ba01a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000))))) else (if page < 16 then (if page < 13 then (if page < 12 then (0x3cc19c0c00270103cc1980c00260103cc1e00b603800dbcc1800b602000dbf81e60ae03f00bbf01e60ae03e00bbcc1e00ae03800bbcc1c00ae03000bbcc19c0ae02700bbcc1980ae02600bbcc1800ae02000bbcc16c0ae01b00bbf81e60ac03f00b3f01e60ac03e00b3e01e60ac03c00b3cc1e00ac03800b3cc1c00ac03000b3cc19c0ac02700b3cc1980ac02600b3cc1800ac02000b3cc16c0ac01b00b3cc15c0ac01700b3f81e60a803f00a3f01e60a803e00a3e01e60a803c00a3cc1e00a803800a3cc1c00a803000a3cc19c0a802700a3cc1980a802600a3cc1800a802000a3cc15c0a801700a3cc1580a801600a3f01e607c011fc03cc0f0023f307801c0047e60e0030008fcc19c04e011f98300080023f305700b8047e60a8014008ff01e609e03e007be01e609e03c007bcc1e009e038007bcc1c009e030007bcc19c09e027007bcc19809e026007bcc18009e020007bcc17409e01d007bcc16c09e01b007bcc15c09e017007bcc15809e016007bcc15009e014007bcc13c02300f7e03cc13807c00e7c03cc13807800e7983c013807000e79838013806000e79833813804e00e79833013804c00e79830013804000e7982b813802e00e7982b013802c00e7982a013802800e79827004601c,0xe7e0e420e060dca0d8e0d520d160cda0c9e0c620c260bea0bae0b720b360afa0abe0a820a460a0a09ce09920956091a08de08a20866082a07ee07b20776073a06fe06cf06a006710642061305e405b50586054a050e04d20496045a041e03e203a6036a032e02f202b60287024b020f01d30197015b011f00e300a7006b002f0000) else (0x1ac0cb9c0cbec0ba05bba05b025d902a8056c815408b740b2055a303180cc056024011c00df407a01dfa03d016fd02080f7e80f4077e80ec03be80ec05b0407a03bf204101cf901c80df901b8067901b80a6080e406fd402bd404bd80dc0679405a025ca029012da029012d500e8057a015002d500c80572015002f4032015d804ee013a804e58034017e00d005c50048016600b9801e6005ed4757e2c703d30685fc07c03cc0f8078fe07983c00fc070fc07983c00f8070f807983c00f0070fc07983800f8060f807983800f0060f307803800e0060fc07983380f804ef807983380f004ef307803380e004ef307003380c004efc07983300f804cf807983300f004cf307803300e004cf307003300c004cf3067033009c04cfe07983000fc040fc07983000f8040f807983000f0040f307803000e0040f307003000c0040,0x9f509e109cd09ac098b096a0949092808d108b0088f086e084d082d080d07ec07cb07aa078a076a074907350721070106e006bf069f067e065f063e061f060005ee05dc05ca05a9058b056a055805460534051c050404ec04b00474043803fc03c003840348030c02d002940258021c01e001a40168012c00f000b40078003c0000)) else (if page < 14 then (0xf306af203501980c80628213901a80cc0640314089c80d40660314108044fd06082f70417a09dc105e82b7f417a0bbbd05d8276f41760adc105e82efe41720a9b90548267e41820b9c105c82a7e41720b7b905b8266e416e0a9c105c82de9412b7a0a5b9052de82e6b414a085a90528216b41520a59d04a821674132095ab047822e6c11e08bab046822e6c11a08b8f046822f1c14e087c704b821e9c12e087c7047821e9c11e08797047821f1c112087a7044821e5c1120878f044821f1414a085c504a82171411a085a504682165411a085c5044821694112085950448216341120858b043c582161c10bf40ea055f207502af903a8197e81e40ebec0d602bda06b025fb03681af4819c08fb40d2065,0x884086f082607dd079407720750072e070c06ea06c806a6068406620640061e05fc05da05b805960581056c05570542052004fe04dc04ba0498047604540432041003ee03cc03aa0388036603440322030002de02bc029a027802560234021201f001ce01ac018a01680153013e0129010800e700c600a500840063004200210000) else (if page < 15 then (0x11e02c815c07c02000f806bf010007d03a01b00b804101b80c005e019008f0830417c0b705800dec20fc04e02000fa07a02e00f004001d00d6082dc0820378f01780b603e01d808003e016ec06082b415208c01671419a0c9af051024812208f04270833416009d0488223e018009804001e40d005802080f80780380100064011e80c105d82dc1480949702b80dc03e01800bc04c00bcf057828812408f0425f81fc07f03e81d80bc04101f00ef4019a0b005482881400920488238021d00d805c02dc1520a004c822006e02800c4001f20f607a0324170078b801e40e206e03401840a0030be01f40f4074038818407802d8f017807c02000f806802d7004001c40dc06802800c2c008003081780b805001067832414c096047022010e00680030417c0bb05c02bc1520408003841820be05d82e013a040e105c026412c0940440063841820be05d82e015e0a90207883241700ad0548220051c20b804e826412c08800c4001c20c105f02ec1700990206082f816e0af05502a411c02e8e00f004001d00d00500190007e83e81e80ec05d81f2000fd07d03d01b80bb03e5b828013a09904b02200317803c81d80e807102c00e2000ff07e83d01b80bc05d81f2fc07f03d01d80dc05e01f58010006102f01600a0020bc02000f20760340160071d00d8066832418c0880245c010007103701b009e04d0184b007803b01800bc05a0290066082ec08203bf006002000e206e028012408203e01e00c0053440920450218109c20c105f02f01700b00207e03c01d40e405e02c015a0aa05201b3e01c008003c81d00d006102f01600a00380105f81fc08003f81d80e206102780fb981ac0ce063821b8a04d024f982cfec1e7ee0f3f5079f9828fcc1d7e60e7f3072f9824fcc1b7e60d7,0x144913f2135b13121287125811f411ab1188113f10f610450ffc0f980f4f0ede0e610dd70d800d1c0cb80c610c0a0bb30b500aec0a880a3209cf0979092308bf085c080507ae0757070106aa064605ef0598054104eb0487042303f4035d032102cb024e01b70146010a00e700d200bd00a80093007e00690054003f002a00150000) else (0x1e60c80245b02a013007902780f807003701800a404001f00d00640111e04f01fc09e03e010007c034011f304f027013608ab002000fe07d030813c04001d008f982f81780bb04f02700750006082b41520a00207e03c010007d03d01d00e206e03601a00a003cf307803a41900a8f307803bc19c0b1055f083341780a004e826812201cb803c010007103601a009e030be03f010007d03d015408a03cf807983c01d20c88083e41e60f106c02dfe41e60e806c02dfe41e60e106402801320940488063f41e60ec06e02f2f00f804001e40ec07103280e2e016e0af0548290122088fc07802000fa07403881b80c204d01e00c3f010007d03a01c40c205e02680f00410007d03d01c40c205e02680f00417e04001fc0fa06e02f00f80770007f83cc19e0be03f5f810007f03e81c409e03e01d807f901680ac02200e805402400a0034b823c0b705701b807c03701800bc04001f00d003bcc1de0e1068833415c04fa002000e204101f00f0070020008c001f20f306c0306f807f03e81e80f205c01e4001fe0f3078830415e07eb00380100071030817809a02000ec001c20c105f02f0160099f305e02ec15e09a01d7e83cc1e20dc05d81f3b81760b0057829811d0007f83cc1dc0be8c02600b004101c00740320088c015409203800c80580112803281240700290130022e01600a905302901110007e03841bc0da06c03501a00cc8003f41f40f906e02efb81820bb05782b415408e8003081780b005001f008003e01a0077883841820be05e02c01333a03d00f807803b015006b0010007903b016008203e01e00e004001900b7c02000f207603a01840bc05802800e0041dc0be05802bc14c08e80030417c0bc05b8280081820be05e02e0102031d0058028012208c0447f03c01de0ea073033ba01c20df06e832418c0c4a804801c409a04901c00c0052024010004401980090028010407c03c01c00c004001100600238018008003081780b805002080f8060020c005b82b813c05e02080f807803701780a804001f008d801c008003081700ae05001047809e03e010007c034016be02000fa07402d80f007601d,0x185918371779170816cc165b160515bb152414e8149f143c13d81374133812ee12b21242120611a2114c10c210450fd50f710f270eb60e470da20d4c0cdb0c9e0c470bf00b7f0b280adf0a960a4d0a1009ac095508fe08b5084407fa07a4072706d1067a05e30559051004b90470042703de038802f1025a01d0011f00bb00640000)))) else (if page < 19 then (if page < 17 then (0xc685f705700bb2205000832e18cc180040ba45a7051027804401eba05a7051008ae716941440229860f403a70237683800c1b68d5e0d606a01580a9b60d860d602b6ae34c833809d698afa09800c72e38183981c806603272c38b83980cdc10db60da02d70236c83680b5b08d320d402a6ae34283300995f8aaa09200972d07803a80e006ae5e0ea0355540450210014004aa808a043002800ddac1f0078e28338081c506703038a04e02071418004ee202eb8803ae202db88036ed60fc03e6b0344eae343e8832fe8632ee8432de5e31be5c31ae5a319e362fde342fce322fbdfa2e9df82e8df62e7da62bfda42bed7c2aacc224dee434bd2864755010c0840030012dc15c09e02f010406e030017808003e00efc04001f40f407403881b80a003c0168046fc08003f81f40dc05e01d80defc08003f81e80ec04f01f47013805c01e00ec04001f00e8053cc17c0bb05802bc14c09104582123c09e02f00f806e02000f80680331804c012407002000c8058029e60be05c02dc14009d04c821fcc1760ab04c00b8058018,0xc540c220bfe0bcc0b800b4e0b1c0af70ac50a790a470a1509e3099709650933090108cf089d086b082c080707c8078907640741071e06fb06d806c206ac06960680065b0643062b061305fb05e305cb05b3059b0583056b0553053b0523050b04f304db04c304ab0494047d043e03b4032a02c6026f01fe018e011d00b900560000) else (if page < 18 then (0x7003401800b004f027012208e0460082500a803400c00520260047c83c41dc0ec06802c33c144092048823c109e60a504c8244114089bb05002741280910458073f41f20f307003341820bb03e5f823c0fe05b82000fe07102780f806e02000f806bcc17c0bc05c02dc1520990457f83f41f20f307002f813d1c04e017008202000e8068033e60c504e026012be60e805c02c01560a9045022010fe60f106803341520a00488238021fe0f3078837817d0007e83cc1c00bb04e01f30015806c02080ec07002f0168090041fa0f907983c41c00bb04e01f3cc1780b8054826410b4006002ec10004101d80823c04f02080dc04001f00d0067cc1780b8054827410be60dc05e02e016e0ab054828013a09a048f9827013009504279831417c0b804f022809804501b007bcc1b00c105c02d813c09d04cff83cc1e20e006082f813de60f005d82ac1300410188062f00f804001fc0fa07902480e006fe60e906c02f01700a90500274133fe0f907983801820be04f5e01f008003c81d80e804901c5e01f008003e81e40e205802480e2500a802480e00600290130092820b704001fc0f404f01f00dc04001f00d4001fe0f307002f813d4006002000fe04101e00dc04140060020008203c01b808003fe60f005f02e015e0a903800dbe41e60f106c02e2800c005d820008203c01d80838a0c005d80ef801be0da06b033813dd40da067032c115c80d406603201680ac054011004b901a80cc06401100480140060027202d01580a8022009002800c004ac81c80b405602a004a8e07202d01580a801284808802400a0030012fa0ea03d01b80d806b02500aafe0da03d01780b805b025006a820d603b01780b0057023005af207401e00e006402400a5f40e803c01c00c8048014a081d007803801900900294f045012805401a00700300174f043011804c016007002000f0c87ea0d00287e83cb0620113ca1cf82f817803e01e73c37305c02c80700328b843306c01624d11741d0068,0x16ab162e15d7158e154514fc14a61443139e133b12e51281124511d51165112910d210550ff20fa90f520eee0ea50e1b0ddf0d620cff0ca90c460bd50b650b0f0aab0a3a09d6094b0901089d083907d6079a0736070606bd0681061205a3053404ea04a0045603f2038e032a02d3027c022501c1015d012b00fa00af006400320000) else (0x7100675f002540060020008203e01d80dc06140060020008203e01d80e00615c06e03600f807803701800bc05a02a014f203501980c805a02a00dc04401f00bca015007103280e00600290137402ec1700ad054829014409204882180597c04001f40f206c03580f0077c407d037c17c0bc05802b41540a404f024812202cf307001a80cc0640306ec34c83681ac0d4be02000fa06c02d813407803bae036013407c03c01d80c005e02d013004401d7004001c40dc06b02680c00231c04e013407802000e80680297c04001f40e806c02e00f3fc1fa0f906682ec0f9c408f017808201f00d0067901680ac02200c805402400a0035e02741340990488232e015a0a90530290122088dc05e02741320910467602f015a0a904882300594103c8154078038019009003bc409b04780ae038013008003e01ae202b813803001780b403e01d008e682f015a0aa05482440595f81240900090042fc08003f81f40dc05e01d807e501180540260070030014809804001900b0047cc17c0bc05d82a80752e05701b806e03001780a403e00ec9054828812408a044d702400dc05001f00dc06002f01480800320110075701b807c03c01d80c005e02d01200380191807c83d81d00b804c01e00ea038010006402d7105d827810007d03a01b007c03b010007c02c00eae04801b80a003e01d80c005e02d010007402200ef106082f81780b805001027813005e02c00f804001f00c805801c008f805402000f207603a01a007002901300900115009001c00c005a029013008003a0110070022f808003e81d00e206b01e00efc81c80d4069014808802400a0030012a00d003c01c00c005a02a01480980195c0a803400f807603801800bc05a029013003bc419a0bc05682a812202cfc04001f40f407403600f807803b015006af012807c02a010007903b01c4070030014809a200900278124060029010004401dc80e206a03480a404401200500180095c07a01f00f007603001780a804c01a0074b015803c01800b405401d002c001fe0fd07a03341780bbe4071036819805a022009002800c004f005602000f207103601940a003c01800b4055c407c83241700b00548266580ac01e00c005a02a0088017cc1780b80520253341700b705802a4144092048823411007401e00e006402000e80680291e04f01fc09e03e017808003e01ae282ec08003bee05f02bc15a0a9051024811c084,0x1b771b611b491ae51a8119f7197b1917188d18291784173b16fc16981601159d153914e21499144213d3138a133412eb1295123111c0114f10f910ba10560fbe0f750f040ebb0e170d8d0cf50c500bac0b560acc0a35099e093a08be084107aa075406ca063205c1054504bb04570400038402ed0296023201f6011100a000700000))) else (if page < 20 then (0x7e03e01e60cc04e01e00bbe60ae04f026008202e010de02c015a0aa0520233f01e60dd06602738a0f306082f81780bb04f0273e01e60f107682b413c04d02080f8070030010007803be60ac0540278138098036017008203c00f0032000f307883841a00ce064831417e0b00570280112070f807983a41900a8f90798384182099ff07983b81c20c105f47813c05e01f00ec04001f00e803afc0fe07e03cc1e00ce057027810003e01d80bbcc17409e02080fc05ffa0f30708334183f80f8079827810204100f5702a00d003e01d80e006e03001780b405200ef307803bc19c0aefe07983bc19c0aefe07e03cc1300810208063cc16c09802080e7cc1580a802080c405f1804c016006e02000f80640114105402600d005801c00c005202000c80235783cc0fe05f02a013f4018a0b0050024410be20ec07403841a00c10587982b81580ab047f982e01600a9052026c11e084fd079834419a0c505e01f2e803cc13c01ebc03e01e60f004f02000fa058024810403dfe0f3077037818207ef307803b41980acf305702b015608afd07983701980bc05d82b00f9c0c2fc0f304001fc0fa06402f013c07601fbf03f810007f03e81c80dc06402f015007c037011004bcc1780bb046822c075e60cf066032418a0bc05d82c014009c04880eb8a0c105d80ee000fd079838018209c8003e41e60e005c02600f1740afa0f304e00738283cefe09804001e40ec06101b808003e019fe05b827810007f03e8184076037010007c03b0007e83cc1e00c505e02b25c0ae02780f806002f015009ae00f003c81c40d804f02080c00530007c83cc1e00b80547141e60c105f02ec15c0ac027f6b08083040f8078e046af079f9834419e0c504882133807a02de406a03200dc05e0270110048014004e086af08f03cc0bc05401f00dc03e01d00d803a000fd07983b01797e07f03f01e609003c81b809e03e01b807c021c506082dc06fc406082ffe01b40d606a02b80f002ee282dc080037,0x1697164115eb15a215661502145113ba130812cc1290124711d6113e10f510b910630fcc0f900f540efe0ec20e790e150d8a0d3e0cf50c9f0c630c000baa0b780aed0aa40a680a2c09c9093c088a084107aa077a073006d9069a06820604056d051604b2044103f703930354032f02e602c4024801ae017100d900a9008600300000) else (if page < 21 then (0x2fc0fe04001fc0f405701f00dc03f1e03f816c07c03b010007c02d7c08c026010007d03d0154078038010006402de60e105c02641200780380042fc17c08f03f81e60e006702dc10007f03e8138076037010007fcc17a0bb0160073811a641fc0f306002ec16e09e04001fc0c204f02080ec06e01fbf04a023c0fe07983381760b805b82000fe076038818408203b01b807efc11e07f03e01e60bb05b827813808003f81780a204f01d80dc04001fbf04781fc0b704f02000fe05e028813c07c037010007c0350007e83cc19a0bb03e4001f00f306682ec0f80780306af0bf03f81e608003f81f40ea04f01f00dc044012e203cc19a0b804f010404201e008f101fa0f306682e014009d04cc001e60ed07002e016207803801829e0fe05d82dc13c08003f81b80bc03b01b807c01dc0c1fc0f8079838010007f03c81d80e206102f01600a003e01c0083f01e60e006082f81760b704e826410006102f014007c02000ff102020f307082e014009d04c8073880f3067030409c02100f8047cc1820a103c81840ba0590087030b804041e60f006081c40dc04f02480c3880f30640314109c507f03cc19c09ecb8633079830415e0ad01d7983c019a0c506082c014807c03800b38185c01e608003e81c40dc06402801240617c08003cc1bc0d8067032414009d04001e40c005c0270134083c0c1e607f03881bc0c90007083781a00c906082640c16008803cc1920c506082e013c05e027813408a030010007b5785381e60ce03701900bc054028013c09a00eaa8084027804401e004d620f302a6af08f03cc13c07f02f015009e03e01b808003e01d008f9830415e0ad01d00427009e04d02080f006e02000f8074034019e060f303f81bc0c804ff306082e015e0ac05480d8059c0c38a0f307803300e17e01e60ac0165f807982a0051fc0f306702780fdc5079830417c0bb04f0273880f306e02e014009d04c8250039e60be05d82c414a0a004e8268128090eac703079d54088024010805002480c004001d00880380091e04f0178082037010007c03200eff07983b81bc0c1e283fc1e60ce064830413a06e030811408203000ff9833815c09000f803fcc1820919703cc1780b805802b813c08c04401b807c03701800b003c00ef907983a01b00c1e060f307801c00c9e609e04e0184082021f306602b00fa071036ff83e41e60c9060f141fe0f306082dc13c098bc03b01b807c03a0190067141e60c105f02f01760aafe079837c19c09e,0x1c361bc51b611ac91a66199a195e189017aa16c4160515bb155714b0143f13db136a12c511ea111f10ae104a0fe70f5a0f1d0ee00e870e0a0d7d0cb10c650c010b420aa80a5c0a370983093a08b00864080107b507830751071506be064d05d005ab051104a0046403bf037603540288024c020d01c4017b013f00e80093003c0000) else (0x38184041e60e1067030410007f038813809a03e01d80dc060011f307083381820a103f813809a03b01b808003ffc0f3067027809e040f3070024004201f00ecf02600bc04901f00ec06e02000f8074033fc0fa0790278134076037f306e02ec12007c0380042e008003f81c40d804f02680c3f01e60f00768333f81e60ce06002780810007983841800b804c81e0081c807903b01d00d806502c0134092038016c001c20de0648280132091f305e02dc15a0a904a7101e60e00600274100071037017809e04d020008403e018fe07903081780a003700f8066780bc05802780f803e01900b0044011fc0f3067033413d1e079838419a0c005e027813405e027810007c01f00e006402de60d805b81e00e0023a081f40e406a03301680ac05401e00e006402200c8048014006,0x95e089007f907b0076706dd0688063205ce0592054904e5045b040403bb02fc029a021d01e1011500cc0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1365 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<6499 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank) i else 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020008000200004002000000000000000180020000000060004881000000020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6500 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6500 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6500 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6500 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6500 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6500 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6500 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6500 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6500 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6500 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6500 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6500 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6500 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6500 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6500 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6500 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6500 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6500 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<6500 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<6500 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<6500 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 21, refAt (1344+i.val)<6500 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1365) : refAt i<6500 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he11_16 : i<1024
    · by_cases he11_13 : i<832
      · by_cases he11_12 : i<768
        · have h := seedPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
        · have h := seedPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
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
    · by_cases he16_19 : i<1216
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<6500, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1365) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6500, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1365
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40d84ca810361442040d831781036024e040d8385810360e12040d838381036049e040d830c8103604d2040d813c8103604ea040d8345810360d1a040d841f810360992040d830b81036148a040d810e81036057a040d843381036052208568127c14a4049f05b70127c1c34049f055d0127c25f4049f081f0127c21d4049f08230127c20a4049f082f0127c20d4049f062b0127c21ac049f01270127c269c049f07030127c1c04049f06ff0127c1314049f04cf0127c186c049f06170127c0a2c049f02370127c0a6c049f0a7f0127c259c049f01ef0127c218c10dd016182db805860e1a016182ae8058612fa0161840f8058610ea016184118058610520161841780586106a016183158058610d6016184ca80586144201618317805860cc6016183bb805860cb201618093805860e2601618388805860e1e01618206805860c2a01618254805860a46016183708058609560161816b805860eba01618288805860896016183ff8058602c2024f846c8093e0266024f816c8093e05c2024f841f8093e0c2e024f839e8093e090a024f823d8093e0bba024f80748172202c3057500b0c010402c3051900b0c16dc02c3070d00b0c157402c3097d00b0c207c02c3087500b0c208c02c3082900b0c20bc02c3083500b0c18ac02c3086b00b0c196402c3012700b0c269c02c3070300b0c1c0402c306ff00b0c04e402c3013d00b0c098c02c3004900b0c274c02c30a7d00b0c13ac02c3064300b0c191c02c3001100b0c218c02c3058d00b0c172402c3086f00b0c1bbc02c30a8f00b0c11ec02c3020700b0c09c402c3089700b0c177402c3061700b0c0584049f023b0127c03bc049f02e10127412a60c2a04a982db812a60e1a04a982ae812a612fa04a9840f812a610ea04a98411812a6105204a98417812a6106a04a98315812a610d604a984ca812a6144204a98317812a60cc604a9832c812a6024e04a98389812a60e1e04a9830c812a605ba04a98134812a6116e04a9809d812a6027a04a98140812a6055604a98164812a6095204cb813c8132e0cae04cb83458132e107e04cb839d8132e0a2604cb822a8132a095302dd0254c1854095305b70254c1c340953055d0254c25f40953081f0254c21d4095308230254c20a40953082f0254c20d40953062b0254c21ac095306630254c269c095307030254c1c04095306ff0254c1444095304a90268c080c09a302070268c218c09a3086f0268c19cc09a301cd0268c072c09a306770268c15d409a307ff0268c132c09a3036f05234132e1016058c8254c16dc0953070d0254c15740953097d0254c207c095308750254c208c095308290254c20bc095308350254c18ac0953086b0254c265409530a210254c18bc095306630254c269c095307130254c1c3c095307030254c1c04095306ff0254c1d8c095302bb0254c20fc095302930254c04440953073b0254c218c0953077f0254c11540953086f0254c16340953064b04b0410360b6e040d8386810360aba040d84be81036103e040d843a810361046040d841481036105e040d841a810360c56040d843581036132a040d8510810360c5e040d8331810360eee040d809381036134e040d8389810360e1e040d8381810360e02040d837f810360a2e040d81718103603fe040d845b81036027a040d810c810360556040d81648103614ee040d841f810360e76040d8289810360422040d82888103605ae040d830c8103604d2040d80df81036038e040d815d8103610de040d81498218a05af0711016bc1c3c05af0523016bc1b84095101b58543806d6149e01b58423806d6108a01b58421806d6108201b58514806d6152e01b5850a806d6130a01b5836d806d60dd601b58552806d60c1601b582d3806d60a8e01b5852b806d6154e01b5830a806d603fe01b580da80b5e081a02d7826580b5e05ae04d181b6813460aea04d185458134613560618816bc132c05af0aa5016bc28a405af0a4f016bc210405af0843016bc211405af0a97016bc261405af0847016bc1bac05af0a87016bc182c05af05a7016bc285405af0547016bc295c05af0aa7016bc185405af058d016bc26b405af061b016bc0b5c134504cb85148132e154a04cb82d38132e149e04cb84208132e108604cb84228132e152e04cb84c28132e108e04cb83758132e150e04cb83058132e142a04cb82a38132e14ae04cb85538132e0c2a04cb80ff8132e0b6e04cb83868132e0aba04cb84be8132e103e04cb843a8132e104604cb84148132e105e04cb841a8132e0c5604cb84358132e132a04cb85108132e0c5e04cb82948132e099604d1830c81346132e04d1826882aa60fa606168265c14a409970a290265c293c099708410265c211409970a970265c2614099708430265c1b6c099708470265c1bac09970aa50265c2a1c0997060b0265c169c09970a150265c151c09970a570265c2a9c099706150265c07fc0997040d0265c06d4099705b70265c1c340997055d0265c25f40997081f0265c21d4099708230265c20a40997082f0265c20d40997062b0265c21ac0997065f0265c2a2c09970a5d0265c15d4099706170265c0db4099704cb0554c1634155309a3030d41036142a040d82a3810360c2a040d80da810360b6e040d8386810360aba040d84be81036103e040d843a810361046040d841481036105e040d841a810360c56040d843581036132a040d8510810360c5e040d849881036081a0aa9830b82aa60a520aa983e982aa6132e0aa9832f829720fa7066903e9c0a2c0fa50a5d84ca82976024e0a5d84d3829760e060a5d8380829760dfe0a5d82918297604d20a5d852e82aa6038e0aa980df82aa610de0aa9843182aa603b20aa9814982aa60ea60aa9816580aea154f05b70553c1c34154f055d0553c25f4154f081f0553c21d4154f08230553c20a4154f082f0553c20d4154f062b0553c21ac154f09950553c2854154f05470553c1b6c154f01270553c1dec154f05030553c2a9c155309310554c1034155306170554c14a41551) (ReplayFast.packedGroup 3 0x7530254c06cc095306170254c1f8c095306190254c09a4095301bf0254c071c095302bb0254c21bc095302930431410360b6e040d8386810360aba040d84be81036103e040d843a810361046040d841481036105e040d841a810360c56040d843581036132a040d8510810360c5e040d841f810360c2a040d8294810360eee040d84d3810360e06040d8380810360dfe040d82898103603b2040d80f2810360f6e040d8431810360c2e040d826b8103610de040d83708103604e20a7080c1c14a40307040d00c1c1854030701ff00c1c1cc4030701830108410360a52040d82db810360e1a040d82ae8103612fa040d840f8103610ea040d8411810361052040d841781036106a040d83158103610d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x77700c1c14a4030708b700c1c08640307028100c1c0aac030702c900c1c060c081b05110206c04fc081b013d0206c16dc081b070d0206c1574081b097d0206c207c081b08750206c208c081b08290206c20bc081b08350206c18ac081b086b0206c049c081b09a70206c1c0c081b07010206c1bfc081b06150206c29dc081b01ff0206c10340953) (ReplayFast.packedGroup 0 0x307065900c1c198c0307))))
def a0 : List (Nat × Nat) := [(176,0x4001fc0f306f03381760b703f813809a04101d80dc04001f), (193,0x4041fc0f307003381760b703f813809a04101d80dc04001f), (218,0xfe079833813c040), (295,0x5f82f810107f03e41e60e106701fc09c04d01e00ec06e01f), (363,0x10007c83cc1b00b7), (1001,0x8003f81f40e206102f0134076020), (1326,0x35783f81e60e004001fc0f207103081780a004d01d80e006e020)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1270151c1c4c054707110151c1c3c0547044f0151c111c054704ab0151c1ffc054705190151c0684054702a3015ec15e4057b0241015ec1f34057b0259015ec15f4057b051b039e40a8e088e02a383ff80a8e0e1e02a3838880a8e0a4602a3837080a8e089e02a3825580a8e0e1a02a382b480a8e0aa602a384be80a8e10d202a3843b80a8e104a02a3841580a8e106202a3841b80a8e107602a384ca80a8e144202a3831780a8e0a6602a3828180a8e041202a3828b80a8e0cb202a3809380a8e08f602a3822080a8e0ad602a3823a80a8e01d202a3822a80a8e0ada02a3841f80a8e063202a383b180a8e136e02a3819980a8e020202a3827081eb2049f06e10127c148c049f02a10127c1ddc049f07110127c1c3c049f05290127c0b64049f02e10127c12ac049f02d70127c1d74049f05110127c112c049f07ff0127c093c054709d90151c18940547007d0151c274c0547047b0151c00440ba1024f82258093e0a22024f83898093e0e1e024f839d8093e0a26024f822a8093e08ce024f82358093e049e02a3803e80a8e00ee05648127c0a84049f02ab0127c198c049f06590127c049c049f01330127c140c049f024f0151c1644054705650151c11ec054709d30151c00440b05024f81048093e054a024f81518093e0cc6024f80268093e11d6024f84f48093e00ba024f83fd8093e0a66024f82738093e09ca033680c1c0a8c0307084500c1c198c0307084700c1c210c0307084100c1c1c4c0307070f00c1c1c34030701830127c1844049f08510127c16b4049f05bd0127c158c049f062f0127c25f4049f0a210127c207c049f08750127c208c049f08290127c20bc049f08350127c18ac049f02070127c187c049f024f015ec14a4057b02d9015ec0b84057b0629015ec188c057b073d015ec1cec057b0485015ec144c057b0455015ec178c057b0593015ec0084057b0077015ec013400b9024f81048093e05a2024f81558093e108a024f83318093e1086024f84208093e0eee024f832c8093e024e024f84238093e116e024f80988093e09ea024f80408093e00fa024f803b8093e0a06024f82a68093e0af6024f82c98093e0dbe024f83648093e0dde024f852c8093e144a024f84848093e11ea024f85488093e08aa024f847b8093e0c52024f83a28093e068e024f83e68093e128a024f81ed8093e08ce024f83118093e0a3a024f84778093e13de04a28103c1ddc040f02e305394060e056a018381688060e0556018384228060e0cc6018384218060e1082018383bb8060e0cb2018380938060e108e0183816e8060e04d20183845b8060e0262018384068060e09ea0183801e8060e0516018381488060e0306020781038093e0412024f80428093e00fa024f803b8093e056e024f82a48093e0c42024f82bb8093e0b1e024f81248093e0de2024f836f8093e0d92024f84b58093e1212024f847a8093e0d1a024f847b8093e04f2024f828880d1a040f04f50103c0ac4040f02d10103c1694040f05370103c16a4040f05af0103c068c040f0a0d0103c022c040f01fb0103c1c6c040f008f0103c1bc4040f05ab0103c159c040f07b70103c1b7c040f06c90103c144c040f09090103c23d4040f02130103c23dc040f051101a34060e0e16018384228060e05a2018384208060e04d2018380938060e05ba018384068060e05220183842b8060e0516018383318060e1086018383bb8060e05560183845b8060e0cb2018380988060e007a0183827a8060e056a018384238060e0e26018383878060e0306020782d28081e13860207829b8081e0b5e020784128081e0de2020784158081e10620207841b8081e1076020784ca8081e040e024f839d8093e08aa024f82bf8093e010e024f82b38093e1522024f83ff8093e1182024f83478093e0d1a024f84e78093e146602b68103c270c040f08250103c20ac040f08310103c20dc040f083b0103c2654040f02b50103c0acc040f07090103c1c1c040f04590103c1324040f07dd0103c16ac040f051b0103c0694040f02410103c1f6c040f02590103c087410cd018384228060e05a2018384208060e04d2018380938060e05ba018384068060e0516018383318060e1086018383bb8060e05560183845b8060e0cb2018380988060e007a018382818060e09ea0183815a8060e108e018381048060e00fa0183803b8060e056e0183828e8060e0482018381268060e0306020781018081e0afa020782ca8081e0dbe0a588101c210c040704590101c1324040705790101c1644040706df0101c1b2414490183828b8060e0e26018383878060e03060203839d8080e08aa0203829a8080e0b22020382208080e0946020382398080e0a320203828881cba0307054f00c1c15f40307059500c1c1894030705f500c1c1b7c030706c900c1c2a44030706ef00c1c1104030704a300c1c0ff4030708f500c1c23bc13dd0161852780586108a016180da805860cc601618420805860cb20161854380586108e0161842180586145201618500805860c16016182d38058602c20183827a8060e0102018380428060e00fa0183803b8060e0a8e0183830a8060e0aea018382c68060e0dbe018383648060e144a0183852c8060e0a260183822a8060e15220183830d8060e0ffe018383ef8060e05160183816c8060e0c32018383e08060e056a08c680b0c16dc02c3070d00b0c157402c3097d00b0c207c02c3087500b0c208c02c3082900b0c20bc02c3083500b0c18ac02c3086b00b0c198c02c3077700b0c196402c3012700b0c05840307052900c1c22dc0307028100c1c0aac030702c900c1c060c0407024f0101c1864040702690101c080c040f06170103c1324040f061b0103c0a2c040f068b0103c1034040f0185014f4080e132a020384d38080e0e16020383818080e0e02020383848080e0dfe020383838080e0fb6020385228080e056e0203815e8080e040602078103812a6052204a98431812a610ae04a98437812a610ce04a98347812a6043a027a8206c0a2c0f81) (ReplayFast.packedGroup 3 0x2a382d580a8e0b5e02a380d280a8e048202a3814580a8e14ce02a3811b81fc2049f08430127c060c049f06e10127c0a9c049f02b30127c0b44049f02ab0127c2114049f06630127c2104049f07770127c1964049f01270127c211c049f024f0151c22dc054701310151c13d4054700810151c01f4054700770151c0a8c057b044b015ec0b5c057b08b1015ec2964057b04c5015ec1644057b07cd02ca40a8e0dc202a3809380a8e0e1a02a382b980a8e0aa602a382b480a8e0aca02a384be80a8e10d202a3843b80a8e104a02a3841580a8e106202a3841b80a8e107602a384ca80a8e144202a3831780a8e054602bd816b80af6116202bd826280af60af202bd83e6820fa054706e10151c148c0547))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6e1015ec06d4057b070b015ec1c14057b0709015ec1c34057b051f015ec0394057b00ef015ec1e44057b099b015ec1674057b059b015ec2354057b03fd015ec1dbc120102a384e180a8e104a02a3841580a8e106202a3841b80a8e107602a382ab80a8e0b2e02a3837080a8e024e02a3816b80a8e0fc202a3845880a8e0a5202a3826280a8e0a32) (ReplayFast.packedGroup 0 0x57b0a4f015ec211c057b06ef015ec210c057b))))
def a1 : List (Nat × Nat) := [(176,0xfe079833813c04e), (193,0x7102fa0fe07c03cc1bc0cc04f01fc09e041), (257,0x1c408083f41e60e105001c0038018), (259,0xe0469907f03cc1760b704f01fc0c204f02080ec06e01f), (295,0xe205f41fc0f3070837819809e03f813c08201f), (337,0x5f81fc0f907983841b00b704f01fc09e04d01e00ec06e01e), (350,0x4001fc0f9079833813c09d04881c406201e), (518,0x5f00fe07d03c817007803b)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ad82a580ab60be602ad829280ab60de202ad84dc80ab607fa02ad81e380ab6073203bc8154c049c055306630154c1b84055306590154c1ddc055301410154c0af4055302c90154c08640553013d0154c0824055302bb0154c1d8c055302b70154c1c6c055301110154c14740553024d0154c1fec05530a6d0154c019c0553020f0154c1cc4055304e70154c144c055305110154c2a74055302d70154c22c4055304d90154c17cc055306f10154c26e4055303fd0154c0f1c0553039901de40016024e0005832c800160eee000580a0800160cc60005837080016057a0005809e800160592000580c180016027e00058104800160e0600058380800160dfe00058386800160b72000582af8001612fa0005840f8001610ea000584118001610520005841780016106a000583158001612d20005843880016049e000582e580016000a02a9808180aa6008202a9815d80aa6056e02a9815480ab60aee02ad808880ab6146602ad827080ab60ff602ad83d680ab60a9202ad818281ffa000b01270002c1964000b07770002c0504000b06630002c1b84000b02bd0002c04f4000b02c90002c093c000b05cb0002c1bfc000b07030002c1c04000b05b90002c1c34000b055f0002c25f4000b081f0002c21d4000b08230002c20a4000b082f0002c20d4000b062b0002c25a4000b08710002c060c000b01450002c04fc000b01390002c0824000b07150002c1c4c000b07830002c0194000b04f10002c0134000b01110002c00cc000b058f0002c0ae4000b05f10002c1bbc000b0a330002c0ff4000b00050156c0fc4055b00e90156c0e640bbd02a9809380aa60cb202a983bb80aa6028202a9833180aa60dc202a9815e80aa6027a02a9816480aa6030602a980a280aa6041202a9815d80aa60ec602a9815b80aa6021202a9808880aa60c4202a9812080aa609da02a9802080aa60ff602a9830e80aa60aee02a982a480aa611ba02a981b581ce2049f02090127c049c049f024f0154c040c055302bb0154c0adc055301110154c1474055302410154c0934055307fb0154c019c0553061d0154c17c4055305490154c139c055303d70154c0ff40553037f03cc4093e0412024f83c18093e00ca024f80888093e09ce024f80148093e0066024f815c8093e0a92024f82f88093e0a3a024f81fe8093e0796024f81bf81e62000b04fb0002c193c000b05cb0002c157c000b05b90002c0824000b05230002c1964000b01270002c1c44000b070f0002c1484000b08bd0002c0284000b00a30002c1ffc000b05190002c129c000b05110002c1134000b05770002c0104000b0a1d0002c0124000b00050127c29f4049f01090127c00b4049f027104ac4060e0412018380938060e01fe018380808060e0f060183808880aea028306e100a0c148c0283066300a0c1c4c0283071100a0c1c3c0283070700a0c1c340283052900a0c0b64028302e300a0c0b84028304ab00a0c26ac0283062100a0c18740283051900a0c1bc4028308e100a0c1cf40283047b00a0c1b240283051b00a0c29840283048500a0c12540283049f00a0c172c0283090900a0c177c0283064d00a0c03a40283037d00a0c1a74028306a300a0c060c0283013300a0c237c0283013f00a0c0504049f05f10127c0284049f00b70127c0ff4049f04f90127c13f4077d0183827a8060e0102018383c981522013b0161004ec293c013b0845004ec06d4013b0663004ec210c013b0841004ec1ddc013b0659004ec2a1c013b0a29004ec049c013b0847004ec2804013b0713004ec1c44013b070f004ec0aac013b02a7004ec0ac4013b02a9004ec060c013b0523004ec1b84013b024f004ec0ab4013b02bd004ec14a4013b02d9004ec0b8c013b02e1004ec12ac013b0621004ec1834013b061d004ec1464013b073d004ec11ec013b051b004ec2984013b0485004ec127c013b05cb004ec177c013b064d004ec03a4013b00b3004ec0274095301330254c13940953001d0254c1384095304f50254c1e4c0a9102bd83bb80af60cb202bd838280af60e1a02bd845b80af6026202bd827a80af6010202bd804280af600fa02bd803b80af60a9202bd82bb80af60b1e02bd836480af60dde02bd848480af611ea02bd847b80af60e7202bd81ed80af6068202bd847780af60e4602bd82e580af60da202bd80748177a055b08450156c198c055b08430156c2104055b07770156c211c055b05a50156c16a4055b02e30156c068c055b01fb0156c22dc055b04f50156c2834055b008b0156c0244055b008f0156c1bbc055b05370156c159c055b06c90156c2424055b08f50156c2894055b08f70156c144c055b03470156c14440425024f85278093e1086024f85008093e1452024f85438093e036a024f80b08093e0306024f83708093e0a46024f81688093e108a024f83318093e108e024f84208093e0e26024f83888093e0e1e024f812780ab60b4a02ad84e180ab6104a02ad841580ab6106202ad841b80ab6107602ad84ca80ab6144202ad831780ab6054602ad822780ab6089602ad825580ab6055a02bd816c80af605c202bd841f80af60b5602bd839e80af60e7602bd823d80af60a3602bd824280af60a2602bd822a80af60b3602bd84f980af60042057e8156c2a1c055b0a010156c28a4055b0a4f0156c06d4055b01610156c093c055b05a50156c060c055b08410156c210c055b08450156c198c055b02d10156c0a8c055b04470156c1ffc055b01a10156c1c3c055b07110156c148c055b06e10156c113c055b04ab0156c1464055b044b0156c159c055b05110156c270c055b08250156c20ac055b08310156c20dc055b083b0156c2654055b05570156c165c055b05170156c0ab4057b02ab015ec1ddc057b0659015ec049c057b0521015ec22dc057b0131015ec13d4057b008d015ec021c057b0537015ec15fc057b02bd0254c16ac0953047b0254c1104095305990254c11d4095300110254c1154095301650254c16bc095301470254c0524095309cf0254c28cc1369) (ReplayFast.packedGroup 4 0x22e0b52008b84228022e0cc6008b84218022e1082008b83bb8022e0cb2008b84238022e0e0a008b83868022e09ea008b85068022e0116008f80488023e011e01418377805060a6e014182b3805060d920141848480506144a0141847a805060a260141847b80506068e014181a7805060a22014181ed805060682014181098050611de01418391805060432014182cc805060da2014180988050601d2059a8002c1b84000b06630002c1ddc000b06590002c049c000b07050002c1c34000b02090002c0504000b02bd0002c04f4000b013f0002c0b24000b00050154c13d4055300810154c02140553007d0154c01dc055305490154c15dc0553058f0154c1b24055306ef0154c2424055308f50154c13dc055308f70154c0d1c0553034f0154c1134055304ed0154c0f6c055303dd0154c0d04055307ff0154c23bc055307230154c172c055306d10154c1a8c055305df0154c0d9c055300e90154c13c4055303eb0154c22f4055300630154c0404055300930154c139c055302b70154c17c40553051d01dd40016024e00058331800160dc20005832c800160eee000580a080016057a000581648001604320005809e8001604120005800280aa6055202ad808180ab60f0602ad803280ab6022202ad827380ab6005202ad801980ab6057202ad828e80ab6048202ad80c480ab6041e02ad839880ab60a2602ad828880ab605ae02ad845880ab609b2))
def a2 : List (Nat × Nat) := [(2,0x3f81f20f307003301760b704f01fc09e04101d80dc06401f), (69,0xe203cc1c00b804f02000bc05002080f804201e), (78,0x17d07f03cc19c09e), (193,0x17e08f03f81760b704001fc09e03b01b809c04001f), (295,0x17e08f03f81e60e005d82dc15209e04001fc0c004f01d80dc04001f), (350,0x14007983801760b805b82000fe04101f00f006e01f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e58262807960a3201e580f280dae09ea036b804080dae00ee036b823c80dae14b2036b821f814d203cb084300f2c210403cb077700f2c211403cb012700f2c211c03cb08d900f2c098c03cb02c900f2c079406d7028b01b5c1f3406d708bb01b5c013406d7059101b5c0dbc14b101e58309807960c4a01e582e880796034a01e581208079601ea025080b7c050402df06e100b7c148c02df077700b7c1c4402df070f00b7c05bc03cb07ff00f2c111c03cb075d00f2c1f8403cb08b100f2c131403cb051900f2c062403cb08d900f2c098c03cb018d00f2c184c03cb062500f2c174403cb01a500f2c090403cb00f50128406360592018d809e806360272018d8104806360cc6018d832c80636024e018d8290806360516018d845d806360ec6018d8407806360f9a018d853f806360c82018d802b8063600a6018d8137806360206018d8122806361506018d82bc8063600ca018d853d80636005e0a8080c4c145c031304f500c4c02040313007d00c4c11e40313043f0299405be0dc2016f8291805be0eee016f8389805be0e22016f8387805be0a16016f8156805be0a22016f8227805be03ca016f8255805be0f4e016f84cd805be0a32016f80b4805be09ea016f8040805be00fa016f80ec814ca02d3028b00b4c142c02d3020900b4c198c02d3077700b4c049c02d3052100b4c236402d3013d00b4c05bc02d302c900b4c22ec02d3076300b4c203c02d30a7f00b4c190402d3005700b4c014c02d3010300b4c019402d3002f00b4c062402d3018d00b4c059c02d3016901b5c18dc06d707e701b5c228c06d7056901b5c00440b6102ad837080ab60fc202ad845881fba03cb071300f2c144403cb044f00f2c1e9c03cb057d00f2c174403cb007d00f2c004403cb08d900f2c04e413a501418104805060dc201418291805060eee01418093805060e2601418388805060e1e014182948050605b2014181708050609560141816b805060eba01418288805060896014183ff80506028201e583d38079613b201e583128079600fa01e580208079608f601e58550807960ba201e582ca80796002201e5854480796153a01e581b8807620283044b00a0c14440283046b00a0c119c0283014100f2c0aa403cb047b00f240aa60c4a02a982bc80aa608aa02a9803e80aa61542059080a0c0a8c0283051900a0c14a40283071300a0c1c3c028301410154c11ec055306250154c26f40e7902a3830980a8e0ae602a3822a80a8e00fa02a385508162a03cb052900f2c061403cb09d900f2c27e403cb05d100f2c01f403cb004100f2c004403cb0a8900f2c24bc03cb054f00f2c139c03cb03d300f2c0c64066d01858389806160e1e0185824281cf20283014100c2c15b4030b05e500c2c01f4030b045500c2c2a840b0901418294805060cc60141832c805060166014184ec805060ba20141803e805060022014180748050613a201328059c144c016706630059c1964016707130059c1c3c0167073d0059c11540167051b0059c02cc0283056500a0c160c0283007d00a0c0044028300e900a0c2744026500b38331802ce00ee00b38026802ce004200b38550802ce00ba00b382b5802ce017600b38074802ce0c9a00b28047c28a4011f0a4f0047c2a1c011f01b50047c0584011f00050047c210c011f06e10047c148c011f08450047c198c011f08470047c1c4c011f07110047c1c3c011f05a50047c023c0283052900a0c0b64028302e100a0c12ac028302d700a0c16bc028305ab00a0c11ec0283044b00a0c1e9c0283073d00a0c11540283051300a0c146c0283048500a0c15fc0283059b00a0c008413e5008f85438023e0b4a008f85148023e149e008f80da8023e02c2008f80028023e013a008f84228023e0cc6008f84218023e1082008f83bb8023e0cb2008f80938023e108e008f85008023e030a008f827a8023e011e014181648050602620141801e805060a6e014180728050603b2014182898050201cb05030072c06d401cb0a4f0072c211c01cb08430072c1c2c01cb07090072c1e4401cb05ab0072c03d401cb00e500f2c03bc03cb059900f2c167403cb059b00f2c0dfc03cb03fd00f2c0e64077d01d9828b80766099e01d98220811d2028301b500a0c28a402830a4f00a0c21040283084300a0c21140283084700a0c05840283009d00a0c2a1c0283000500a0c16940283018500a0c198c0283012700a0c19640283077700a0c023c028302c900a0c04c40283003d00a0c14dc0283050300a0c050403b305af00ecc27e403b3028b00ecc0a6c03b306ef00ecc146c03b3023700ecc08fc03b305ab00ecc166c03b304cf00ecc110403b3031900ecc0ea403b304a500ecc0e6413b5014182628050608aa0141816b805060afe0141822580506010e05668047c0614011f06630047c1c4c011f02a30047c113c011f044b0047c023c0283056700a0c050403b3008700ecc1e9c03b3045502bf406160cc6018583bb806160cb201858093806160e260185846c8061602760185809c8061605920185815180616089e01858223806160896018583ff806160ace01858047806160282018583d38061608aa018582bf8061611d60185832180616022201858402806160206080c80a0c270c0283082500a0c20ac0283083100a0c20dc0283083b00a0c155c0283059700a0c049c028305af00a0c0a2c02830a67014e4023e1386008f84128023e1056008f84188023e106e008f841d8023e0aae008f82cb8023e024e008f83898023e0a26008f83d38023e0b5e008f81458023e14ce008f80c280a7a000b08430002c1b84000b08410002c1ddc000b08450002c049c000b097f0002c211c000b09a70002c1c0c000b07010002c1bfc000b00050047c1694011f09c30047c16a4011f01a30047c2094011f02e30047c07ec011f082b0047c20c4011f08370047c20ec011f008b0047c2364011f02190047c0b24011f07530047c1cc4011f01d90047c0794011f05110047c218c011f086f0047c22c4011f02710047c1c6c0b55) (ReplayFast.packedGroup 3 0x36b80b080dae000a036b804780dae0282036b837080dae05ae036b845880dae098a036b83f080dae0a32036b80f280dae11b2036b816480dae027a036b827780dae013a036b80b780dae08fe036b810480dae0a2e036b809380dae08f2036b828780dae0886036b818180dae0fbe036b81a480dae0db2036b827680dae0fb2036b803280dae006609e680f2c145c03cb084500f2c210403cb012700f2c13d403cb007700f2c11e403cb0a5900f2c143c03cb059100f2c162c03cb059500f2c090403cb023700f2c1f3403cb02cd012c405be1082016f8421805be108a016f8423805be000a016f80a0805be0a2e016f8370805be12fe016f80b780796089601e5816b807960fc201e5845880796055a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1e5804780796028201e58104807960eee01e580938079603ca036b846c80dae027a036b816480dae06d6044381ba8110e06de044381dd8110e0206044383b18110e056e04438120818920777006501ddc1e0c0777002901ddc01340a69036b852780dae108a036b842180dae1082036b80da80dae0eee036b850080dae1452036b842380dae150e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1e58421807960fc201e5828c80796145201e5854380796036a01e580b080796000a01e5816b80796098a01e5837080796116201e5850080796108201e5842280796108e) (ReplayFast.packedGroup 0 0x796149e))))))
def a3 : List (Nat × Nat) := [(2,0x3880fe07c83cc1c00cc04f01fc09e041), (71,0x1fc0f9079833813c01e), (89,0x4001fa0f307083741800bb05602a013c09803e01a00bc058026812408203e01d80dc05a01f), (114,0x3f81e60f0067027806201e), (160,0x7f03e41e60e106f03301760b704f02040fe04f02080ec06e01f), (180,0x17c07f03f01e60bb05b82a013c09804001fc0fa06802c013c09204101d80dc04001f), (183,0x38817c07f03e41e60de06e033015009e03f813c08201f), (194,0x4001fa0f307882ec15a07c), (196,0x1e60e106f03701b00c904c010404201f), (198,0xbe05041fc0f3078036016e09e04c02000fe07d03c013c08203b01b80c804001f), (236,0x3e41e20e106f0370140091), (242,0x7f03e41e60dc06c033813c099), (337,0x3cc1c20dd066027813007c02f013009204101f00ec06e01f), (340,0x3cc1e00e106e827813007c038017809204101f00ec06e01f), (342,0x1f20f306c032016e0a8), (477,0x8f03cc13c09c048017809e03e01d808003e016)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4768047c145c011f01610047c28a4011f02090047c0014011f009d0047c06d4011f0a870047c293c011f08450047c2104011f01270047c25fc011f08470047c210c011f0a010047c1c4c011f070f0047c1c2c011f07090047c1e44011f008f0059c1494016706f10059c02cc02df04ef00b7c1b7c02df016f00c6c12b4031b09b900c6c1f74031b051b00c6c0624031b04f500c6c0204031b007700c6c11e4031b0a5900c6c164c031b053500c6c080c031b050f00c6c10fc031b026900c6c0904031b07ff00c6c0adc031b022b00c6c0b3404b101898104806260eee018980938062611b20189809e806260592018980a0806260c46018981348062605760189815b80626022201898126806260ff601898033806260be6018982a58062609ce018981fe806260732018981e380ef202df052500b7c082402df084500b7c198c02df084300b7c210402df077700b7c196402df012700b7c211c02df071300b7c1c3c02df052100b7c144c02df045900b7c115402df073d00b7c146c02df016f00c4c23640313013b00c4c04f40313014500c4c0b240313018300c4c05040313062300c4c1584031305bb00c4c16440313026900c4c01340313080b00c4c27a4031302bb00c4c25340313064900c4c192c0313002d00c4c00bc031302930451405be0a2e016f8104805be09ea016f8040805be00ee016f8239805be0b26016f82c8805be0a6a016f8287805be087e016f8134805be0482016f83ff805be056e016f8115805be059a02588059c1bc4016701270059c05a40167007d0059c01dc016705650059c1154016704f50059c145c016707dd0059c146c016700b300b7c143c08f1016983bb805a60cb201698093805a611b20169809e805a6028a01698164805a60306016980a0805a60c46016982bc805a604d201698020804220283020900a0c049c0283024100a0c23c402830111015c402ce041200b3803e802ce031200b382bd802ce0af200b383ff802ce04d200b38120802ce045600b3812c802ce059a02b68047c145c011f08430047c2104011f07770047c211c011f08450047c136c011f008f0059c07940167018d0059c144c016704f5023b4023e0dfe008f83818023e0f52008f828b8023e0412008f83bb8023e024e008f8047802ce08ee00b3827a802ce06ea00b381b7802ce11b200b3809e802ce059200b381dd802ce020600b383b1802ce056e00b3812081892011f06df0047c13bc011f07150047c1c4c011f07050047c1c34011f09f90047c11b4011f04f30047c1bbc011f06c90047c2424011f034d0047c0d1c011f03db0047c0d04011f069d0047c1c8c011f03510047c0d9c011f06c301f840016013a000580b080016036a0005854380016149e0005842380016108a00058421800161082000585148001614020005837080016000a008f8047802ce028200b380b7802ce0a2600b38059805a605ae01698458805a6098a01698237805a613f2016980f2805a609e60a588059c05bc016705130059c280401670a290059c293c016708410059c210c016708450059c211c01670a870059c06d4016701610059c00140167008f0059c0504016702090059c1b84016705230059c0274016706630059c1ddc016701270059c1c440167070f0059c14440167044f0059c111c0167044b0059c11ac016704670059c12ac016707ff0059c1464016702a90059c11ec016700b300b4c27e402d306ef00b4c05a4054700810151c01f4054705730151c15f4054705330151c0a2c0547029b0151c146c0547023f0151c15b4054703d30151c0c64054708fb0151c0cdc054703a90151c0edc13b5016983bb805a611b2016980b480a8e027202a382be80a8e0ba202a380088274a016705250059c1154016701850059c0a8c016700b301b5c15b406d7058501b5c01f4154102a9828980aa6041202a9842280aa60cc602a9842180aa6108202a983bb80aa6024e02a9842380aa60e2602a9838780aa603ca02a9829280aa60e7a02a9822a80aa6054602a9815480dae0a36036b80d080dae0482036b812c80dae04c6036b845b80dae00fa036b803b8159203cb084500f2c198c03cb018d00f2c01f403cb057300f2c15e403cb057d00f2c08dc03cb028b014d406360412018d8421806361082018d83bb80636108a018d80938063612fe018d84238063611b2018d809e806360592018d81b5806360afa018d83128063612b6018d812080636022202b880b7c280402df0a2900b7c293c02df084100b7c210c02df084500b7c211c02df0a8700b7c06d402df016100b7c001402df008f00b7c050402df020900b7c1b8402df052300b7c027402df077700b7c049c02df097f00b7c1c4c02df071100b7c1c3c02df016f00c6c063403cb044f00f2c112c03cb04ab00f2c1e9c03cb051900f2c11ec03cb01e50221c23640887013d0221c0b240887036b0221c15f4088706250221c256c088702410221c04440571036b816480dae027a036b809c80dae0412036b833180dae0cb2036b809380dae0a42036b814580dae0f9a036b84a280dae0ec6036b853f80dae1176036b82b080dae0b76036b82bc80dae0492036b812280dae0206036b802b80dae00a6036b850e80dae14f6036b801782a0203cb051700f2c13d403cb007d00f2c11d403cb057300f2c15e403cb057d00f2c143c03cb024100f2c08dc03cb07cd00f2c0b3404b1018d8500806361452018d8527806361082018d842180636108a018d842380636150e018d80da8063602c2018d800280636011e018d80a0806360a2e018d8370806360a46018d804e80636024e018d816b806360fc2018d845880636098a018d828c8063603ca018d80c680dae09ea036b803e80dae08f2036b82b980dae0af2036b82be80dae0a1e036b812080dae046e036b83e680dae059a025880c6c0824031b084300c6c2104031b077700c6c2114031b012700c6c25fc031b084700c6c2364031b013d00c6c0b24031b018d01b5c15f406d7062501b5c256c06d7024101b5c04440571) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x10900bfc061402ff073d00bfc0a4c02ff011100bfc18fc02ff004100bfc011402ff004300bfc146c02ff07fb00bfc019c02ff002d00bfc062c02ff017f0101c0dd4040705390101c14d4040707cb0405405fe0ae6017f82b2805fe0ada017f8010805fa02df020900b7c1ddc02df012700b7c02cc02df04f500b7c236402df013d00b7c051402df02c900b7c060c02df018d00b7c1d8c02df07b700b74063609ea018d810480636024e018d8134806360206018d8032806360f06018d801480636009a018d82a68063606e2059280b7c13d402df020900b7c196402df012700b7c1d8c02df02bb00b7c042402df011100b7c010402df07fb00b7c15f402df037502a7402ce0a2e00b3823c802ce088a) (ReplayFast.packedGroup 2 0x2ff077700bfc236402ff013d00bfc0b2402ff018300bfc061c02ff014500bfc04ec02ff016f00bfc144c02ff020900bfc198c02ff065900bfc049c02ff071300bfc1c3c02ff070300bfc148402ff06ff00bfc11b402ff036900bfc11bc02ff018d00bfc1ea402ff0a6f00bfc1d8c02ff02bb00bfc0adc02ff))))
def a4 : List (Nat × Nat) := [(2,0xfe07c83cc19c09e), (71,0xfe07983c01c20d8067027810001f), (89,0x1e20e106f03701b00a0), (160,0x17e08f03f81760b704001fc0e204f01d80dc04001f), (180,0x7f03e01e60f005d82dc13008003f813c08203b01b80c804001f), (183,0x3f81f00f307883841bc0dc06c02ec16e09e04001fc09e04101d80dc06401f), (191,0xfe07c03cc1e20e106f03601980bb05b828413c08003f813c08203b01b80c804001f), (196,0xfe07c03cc1e00ee05d82dc15a09e04001fc09e04101d80dc04001f), (242,0x7102f80fe07e03cc1e00cc04f026010007f02e013c08201f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f80168023e0a22008f80b08023e1452008f81048023e000a008f804e8023e149e008f84228023e036a008f83318023e1086008f84208023e0eee008f832c8023e150e008f80938023e108e008f82898023e08d2008f82358023e08ce008f8047803a602fe00e9803e803a600ee00e980748061e030e018b822a8062e03ca018b82248062e0ffe018b80c68062e081a018b80c58080e0482062480c6c1844031b062300c6c18a4031b023700c6c0a2c0535018b80938062e04d2018b82068062e056e018b83128062e059e018b8115809d2030f046900c3c1c4c030f070f00c3c27e4030f059100c3c164c030f056500c3c162c030f052500c3c1cf4030f01a500c3c0904030f026900c3c1124030f051b00c3c0adc030f07ff00c3c0b34030f022b012c403a6036a00e98514803a6149e00e98543803a602c200e9804e803a6000a00e98016803a60a2200e98420803a6108a00e98423803a6108600e983bb803a608d200e98235803a608ce00e98047803a602fe00e9803b803a600fa00e98040803a6041200e98331803a60cb200e98093803a60e2600e98387803a60a4200e98383803a6030e00e98292803a608aa00e980c2803a60e7a00e982c9803a60aca00e982aa803a60b1600e982c0803a60a6a00e982c2803a60a3600e98134803a6089200e984be803a60ffe00e984d4803a6104a00e98415803a6106200e9841b803a6107600e984ca803a6031600e98101803a6146600e9815b803a6031a00e98164803a609ce00e98098803a6066a00e9807480916060605828101c1a341525018d80d08063604d2018d810480636024e018d815b8063614be018d816780636031e018d80c88063604f2018d80ad8063602ba018d80b98063602e2018d8347806360d1a08a680c5c140c031703cd00c5c25e40317058700c5c050c0317003300c5c0934031700a900614061e0a26018780028061e013a018785278061e108a018780da8061e0cc6018785438061e108e018784218061e1452018783828061e0e1a018784fc8061e0dde018780c38062e081a018b82a78062e0afa018b836f8062e0d92018b847a8062e1212018b847b8062e069e018b81a08062e0e46018b83518062e0676018b81998062e09ce018b81e680cb2030f06ef00c3c1844030f062900c3c1534030f057b00c3c0a2c030f029b00c3c1b7c030f06c900c3c08fc030f08f500c3c2424030f05e300c3c23dc030f03d300c3c0c640665017f8289805fe0412017f8422805fe0cc6017f8421805fe1082017f83bb805fe0cb2017f8093805fe12fe017f8423805fe0a42017f846c805fe027a017f80a2805fe0502017f8164805fe0306017f80b7805fe08aa017f80bf8061e0c22018782de8061e0ac6018783148061e0516018784a28061e05360187814e8061e14fe0187845d8061e0492018781228061e047a018783488061e00ae08a680bfc082402ff012700bfc148402ff026900bfc103402ff027900bfc0aec02ff02b700bfc042402ff05bf00bfc1a3c02ff068d00bfc0a4402ff029300bfc092412e9016f8420805be1086016f8422805be108e016f809e805be0592016f80c1805be0502016f80a2805be0412016f8093805be12fe016f8290805be02de017f82c9805fe0b02017f8134805fe04f2017f815d805fe056e017f8084805fe0d1e017f8346805fe0522017f8149805fe0492097480b7c0a0402df014500b7c04f402df013b00b7c082402df084500b7c210402df012700b7c210c02df052100b7c013402df080b00b7c017402df09e900b7c22ec02df078300b7c253402df063d00b7c195c02df064900b7c192c02df063900b7c00bc02df029300b7c040c02df027900b7c16f41145008f82898023e0412008f83318023e0cb2008f80938023e05b2008f81708023e05ba008f83088023e10a2008f83118023e0c52008f83178023e08aa008f80c28023e1442008f82c98023e0bc6008f84ca8023e00ee008f80268023e0042008f841d8023e146a008f802e8023e106e008f82bd8023e00e2008f809d8023e1062008f84f48023e0ff6008f80998023e1056008f82738023e0a9a008f82818023e01d2008f819a8023e06060a2a8016c145c005b00050016c0584005b0a4f0016c2114005b01b50016c198c005b0a870016c28a4005b08410016c049c005b08470016c2804005b002d0047c14a4011f02d90047c0b84011f02dd0047c1844011f06230047c18a4011f07b70047c1154011f01850047c144c011f05930047c178c011f00770047c0134011f00210047c28d4011f005d0047c15ec011f00710047c1fec011f054d0047c0dd4011f04410239400b60a2e002d8002800b6013a002d80b0800b6149e002d8422800b6036a002d8331800b6150e002d84bf800b6108e002d8421800b61082002d8514800b61402002d8047800b602de002d8016805fe09ea017f8040805fe00fa017f803b805fe02fe018782648061e08aa018782398061e0882053480bfc144c02ff084500bfc210c02ff070300bfc1bfc02ff09f900bfc05fc030f040d00c3c153c030f057d00c3c1104030f06df00c3c29640f51017f8421805fe0e06017f837f805fe0a9a017f82bd805fe0882017f836f805fe14b207a88016c05bc005b05130016c0824005b06630016c1ddc005b06590016c049c005b05210016c2364005b013b0016c04f4005b01450016c0b24005b01830016c05fc005b002d00c3c27e4030f018700c5c29f40317078300c5c04240317064100c5c04440317026900c5c09c40317026f00c5c0ae40317061100c5c16f40317062900c5c09140317029b00c5c0a740317023d00c5c1a44114d018780938061e09da018780818061e0082018783b18061e0afa0187836f8061e0d92034c8016c144c005b05170016c0824005b01270016c1484005b04c90016c1154005b04730016c1104005b03bb0016c18fc005b01030016c0114005b00430016c0aec005b02930016c0444005b07fb0016c019c005b05390016c14d4005b002d00c3c1f2c1015) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x18782be8061e0a66018780988061e1372018782818061e1192018780778061e0632018781d68061e0db203628017c1c4c005f070f0017c1484005f05bd0017c158c005f057b0017c00bc030f052900c3c0b64030f04ad0314400be1082002f8020800be00fa002f8104800be1086002f83bb800be0cb2002f8422800be024e002f8423800be11b2002f809c800be027a002f8164800be0092002f84ad800be143a002f853e800be0c8a002f8323800be00a6002f8088800be005e0187853f8228a02ff066300bfc049c02ff02dd00bfc09a402ff00e900bfc15cc02ff0a9f00bfc15e402ff07b702be403a60cb200e9803e803a60082079c804ec13cc013b0843004ec1b7c013b036f004ec1b241449) (ReplayFast.packedGroup 2 0xbe0412002f8422800be0cc6002f8421800be1082002f83bb800be0cb2002f8093800be12fe002f8423800be09e6002f8377800be013a002f80178061e05ba018781348061e02fe018780748061e0a3e018781208061e0ae6018780b48061e056e0187854f8061e09ea018780408061e0592))))
def a5 : List (Nat × Nat) := [(22,0x3f81e60e106c033813c01f), (23,0x3880fe07c03cc1c20dc066027813a07f02c013c08201f), (71,0x3f81e60e106e833813c01f), (78,0x3880f3070837013a099), (116,0x30010007903b016008203e01e00dc03e019), (183,0xe205041fc0f8079827813808003f81700b004f01e00e004001f), (191,0x3cc1b80cc06002ec13007f03c81c00b004f02080ec06e01f), (198,0xbe03f01f00f3078033010007f03c017007803b)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5af0072c1bc401cb01b50072c0b7401cb08430072c1ddc01cb06590072c049c01cb07b70072c1f7401cb05ab0072c039402df051b00b7c25e402df0263054d404260cc60109822a8042608b2010982bf80426011e0109846c80426027609608047c13d4011f00890047c2a440a6d005b85148016e149e005b80da8016e02c2005b80028016e005a005b85438016e0b4a005b80458016e1386005b84128016e1056005b84188016e106e005b841d8016e1082005b84228016e0b5a005b854f8016e0b5e005b81348016e05ba005b83318016e1086005b83bb8016e0cb2005b80938016e108e005b80848016e101a005b80478016e0222005b84e78016e0d1e005b813c8016e04fa005b81408016e0262005b80728016e0f6e005b82648016e0a26005b822a8016e030a005b82bf8016e0b36005b83258016e0042005a8084c28a402130a4f0084c06d4021301610084c00140213002d0084c2a1c021305a50084c022c021308410084c2114021305ad0084c2a7c021305af0084c09a4021302dd0084c198c021308430084c1ddc021306590084c049c021308470084c1c4c0213070f0084c0b04021302c90084c0b14021302cf0084c04c4021302790084c0394021306570084c1954021307b70084c1324021305130084c11540213073d0084c06140213057f0084c146c0213059b0084c00840213005b0084c04340169008f84e18023e104a008f84158023e1062008f841b8023e1076008f84ca8023e0b5e008f82d68023e0e26008f83878023e101a008f815b8023e021e008f81208023e1466008f82d58023e0d1a008f83db8023e0992008f813c8023e08aa008f839e8023e030a008f813f8023e0afe008f828d8023e0b36008f80108023e0ca200b48045c270c011708250045c20ac011708310045c20dc0117083b0045c2654011708410045c2114011705ad0045c2a7c011705af0045c09a4011702dd0045c210c011707770045c1964011701270045c211c011705a90045c00bc011701fb0045c068c011705130045c022c011f02130047c0b2c011f02850047c0adc011f02790047c1a341465008b82d48022e1386008b84128022e1056008b84188022e106e008b841d8022e1082008b81348022e05ba008b84218022e0eee008b84228022e024e008b84238022e134e008b83818022e0e02008b837f8022e03a6008b80df8022e038e008b82b38022e10de008b836f8022e10c6008b80458023e0526008f846c8023e059202ba8016c0014005b01610016c293c005b08450016c06d4005b06630016c210c005b08410016c1ddc005b0a870016c28a4005b01270016c25fc005b08470016c1c0c005b06ff0016c00b4011f008f0084c14440213017f0084c0b740213010900b7c183402df0a9f00b7c188402df002f00b7c144c02df045700b7c062402df08b700b7c01f402dd0189837f806260e0601898380806260b7201898386806260abe018984be80626103e0189843a8062610460189841480626105e0189841a806260c56018984b48062610e2018984208062610860189842280626108e018980bf8062604d20189816e8062604120189832c80626024e0189809e8062605020189816480626101a0189815b806260222018985198062612b601898346806260aee0189813d8062611820189836f806260d9201898114806260ffe018982e580626049e018981848062609ea03468084c05fc021302690084c0b740213008f0084c1444021302090084c1ddc021306590084c049c021300850084c074c021301cf0084c2364021307ff0084c04f4021301450084c0864021302c90084c1d8c021301410084c060c0213080d0084c04240313011100c4c13b4031307fb00c4c29b40313075300c4c144c0313002f00c4c2a740313057d00c4c184c0313030500c4c1b7c031301eb00c4c0d2c031306c902ca405fe0e1a017f8428805fe0b7a017f82b1805fe0c3e017f8317805fe12fa017f8510805fe103e017f8103805fe10ea017f8315805fe1046017f841a805fe105e08288047c0824011f07770047c023c02ff061100bfc187c02ff01a300bfc0b8c02ff008500bfc1cc402ff0219046c4023e0412008f83318023e0eee008f832c8023e024e008f816e8023e04d2008f80748023e02d2008f8047805fe005e017f8289805fe02de017f810c805fe0502017f8164805fe04f2017f8406805fe056e017f8346805fe0522017f8124805fe12d6017f80428084202df077700b7c0af402df08b700b7c1b7c02df008502bb405a605ba01698345805a60ec601698167809e2011f07770047c0b74011f02690047c03a4011f02090047c15f4011f06210047c184c011f06df0047c0214011f01a30047c0af4011f02190398400be0e26002f8387800be0a4a002f83db800be09ae073a8016c0584005b0a290016c0824005b00050016c293c005b08430016c2104005b01b50016c1ddc005b06590016c2a1c005b08450016c049c005b097f0016c211c005b070b0016c1c24005b002d0017c1444005f008f0017c00bc02d3016900b7c112402df07ff00b7c05bc02ff02dd00bfc09a402ff018700bfc05fc031306f100c4c1edc031309b900c4c1e440313018900c5c01dc0317059100c5c09040317022b00c5c0adc031702cf03974061e04d20187816e8061e0cb2018780938061e118e0187816781d8a02ff066300bfc184c02ff059500bfc01dc02ff004d00bfc236402ff013b00bfc0a0402ff096100bfc195c04f1016f8423805be0e26016f8387805be02de017f8294805fe05b2017f839d818a202df084500b7c164c02df004d00b7c01dc02df061100b7c198c02df084300b7c210402df077700b7c196402df012700b7c211c02df08d900b7c04f402df02c900b7c05bc02ff08f100bfc27fc02ff01f300bfc1edc0c4501698331805a602d2017f8308805fe0b26017f82bd805fe00ee017f8026828d202d3066300b4c1ddc02d3012700b4c0b7402d3026900b4c05fc02d300e900b4c147c02d3056500b4c01dc02d1) (ReplayFast.packedGroup 3 0x29300b7c22640575008f82bf8023e0cc6008f8047805be11b2016f809d805be00ba016f800d805be0a6e016f81ba82a4200a309c30028c209400a3082b0028c20c400a308370028c20ec00a302690028c0b7400a306630028c049c00a309a70028c1c0c00a307010028c1bfc00a3005100b7c044402df086300b7c0aec02df086f00b7c0b2402df01c500b7c070c02df08b700b7c159c02df008f03ff4042608aa010982bf8042608b20109816e80426039a010980e5804260cee010982b3804260ffe01098084805be0222016f8047805be101a016f81648236201cb0a4f0072c211c01cb002d0072c28a401cb08410072c211401cb01610072c001401cb05ad0072c2a1c01cb05a50072c2a7c01cb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d8016801460b4a005184e1801460b5a0051854f80146104a0051816e8014604d2005182d78014610560051841880146106e0051841d8014601160051802d8014601ca0051822a8014608b2005182bf8014602120051828980146139e005180288023e02de008f84318023e10de008f80e28023e0386008f82b38023e011e07fe80b7c05c402df) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x58381800160e020005837f8001614020005851480016149e000584208001610860005842280016108e0005809380016150e000580da800160eee000580b080016000a) (ReplayFast.packedGroup 0 0x16134e))))))
def a6 : List (Nat × Nat) := [(2,0x7f03cc19c09e), (23,0xfe07e83e01e60e006e0300176080), (180,0x7f03e00fe07d03c81d80bc05802080f8076038), (183,0xfe06d02000fe07602f01700b604f02680f807601a), (195,0x1fc0f803f81f40f205e0248104076037)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10983838042608420109820e804260e320109835e804260d760109828c804260d6e010981f180426066a0109836e80426093604808083c142c020f00050083c00b4020f045b0083c022c020f05150083c0054020f084d0083c210c020f03ff0083c1ecc020f051d0083c1174020f02d70083c2114020f08410083c046c020f045f0083c169c020f07150083c1c44020f07010083c1c24020f07070083c069c020f00e50083c1084020f041d0083c1424020f07190083c1af4020f06bb0083c1464020f018f0083c0f8c020f002b0083c1b74020f059d0083c123c090100e582d380396000a00e58380803960e1200e580728041e0f1e0107835881c6201cb04e10072c147401cb07090072c1c1c01cb05190072c0c4401cb05990072c120401cb00f30072c123c01cb059d0072c024c01cb002b0072c23f401cb00d10060400760a16001d842680076108a001d8331800761082001d808d800760cb2001d8421800760b4e001d8002800760e02001d8382800760e12001d8383800760e1a001d8349800760d2a001d838c8007601ca001d8210800760846001d8270800760602001d817f800760d3a001d834c80076127a001d828c800760ace001d829b800760b32001d824080076034e001d807980076011a001d83c5800760936001d824a80076003a010781d38166a01cb050b0072c147401cb07090072c1c1c01cb069f0072c1aa401cb06a70072c107c01cb09090072c146401cb06dd0072c1b7c01cb05990072c120401cb05670072c123c01cb049b0072c167401cb09cd0072c037401cb05370072c069c01cb008d0072c00ac1275009b80cf8026e032a009b83318026e0a26009b801e8026e13c2009b822a8026e0afe009b80448026e0036005c801ec25e4007b003d046c402560dfe00958383802560a5e06f8800ac270c002b0825000ac20ac002b0831000ac20dc002b083b000ac169c002b0557000ac165c002b0005000ac1c54002b0713000ac1c14002b070d000ac2854002b0727000ac1bac002b03f7000ac14dc002b0845000ac0fbc002b09f7000ac27ac002b0941000ac069c002b052b000ac14b4002b0717000ac0d44002b051d000ac13f4002b0157000ac0554002b0159000ac1ffc002b0a3b000ac1054002b083d000ac20e4002b0833000ac20b4002b0827000ac21e4002b0821000ac216c002b0a3d000ac2154002b0a3f000ac0054012b017504474022e005a008b822e8022e08be008b80028022e08b6008b82308022e0a2a008b82898022e0a1a008b84e18022e104a008b84158022e1062008b841b8022e1076008b82d38022e0aae008b82cb8022e0e2a008b83888022e0e0a008b83868022e108e008b82958022e0a5a008b84268022e0e2e008b80ab8022e02aa008b80ac8022e142a008b83e18022e0ffe008b851d8022e0a6e008b82d68022e082a008b841e8022e034e008b841c8022e1066008b84168022e104e008b843c8022e1042008b842d8022e147a008b802d8022e13d6008b828e8022e147e008b80c98022e0436008b80cc8022e0336008b80ce8022e0116009584c3802560db6009581f08025609f2009580478025608260095828180256076200958520802560b3a0095809680302011f06f70047c1bd413f1008b83308022e108e008b82968022e0a56008b820a8022e0b42008b83318022e1386008b84128022e1056008b84188022e106e008b841d8022e132a008b83858022e0e12008b83838022e0b3e008b83298022e0236008b80898022e022a008b83448022e10ae008b84338022e04d6008b80838022e09f2008b804c8022e012a008b804d8022e0b3a008b82cc8022e102a008b81e48022e0dc6008b817d8022e0f56008b836b8104a00b70847002dc213400b70a15002dc14dc00b70515002dc001400b70507002dc101c00b70405002dc0fec00b703f9002dc12bc00b7005b0045c02240117008d0045c15fc011708cd02b34016e0b3a005b82d38016e108e005b84268016e142a005b829b8016e0a56005b82968016e02b2005b838b8016e0ffe005b820a8016e0aae005b83828016e0b2e005b83868016e02aa005b851d8016e107a005b841c8016e1066005b84168016e104e005b843c8016e1042005b842d8016e147a005b83e18016e0b5a005b83308016e034e005b80ab8016e0b42005b83318016e0a1a005b84e18016e104a005b84158016e1062005b841b8016e1076005b84ca8016e00b6008b85178022e05da008b81218022e0f8a008b80cf828fa00b70a15002dc14dc00b7059d002dc038c00b7059f002dc1f0c00b705ad002dc198400b7051f002dc129400b704a3002dc146c00b70519002dc11f400b70599002dc277c00b7059b002dc27d400b70485002dc15fc00b705af002dc278400b708cd002dc1a2c00b7077d02b3400b60a2e002d82d3800b6000a002d8293800b60e26002d8388800b6005a005b84238016e0b42005b82968016e109a005b838b8016e0cc6005b850a8016e0986005b850d8016e0ffe005b829b8016e0966005b828e8016e034e005b82838016e080e005b82028016e0812005b81fd8016e07f2005b82ce8016e13ba005b82cf8016e0056005b80718016e0a3e005b821e8016e13e2005b82398016e1486005b820d8016e0ace005b84e58016e011a005b849d8016e0a36005b82cc8016e0726005b83a38016e09f2005b84b28166a005b00050016c149c005b07130016c1c44005b00510016c2134005b08430016c2114005b03ff0016c00b400b705290259401460a4e00518389801460e22005182618014607ee04b28016c144c005b050d0016c0014005b05270016c1c4c005b07110016c198c005b07270016c2134005b08410016c210c005b06590016c046c005b03ff0016c238c005b04b30016c16ac005b04b70016c12ec005b05af0016c27e4005b0a990016c16b4005b068b0016c08dc005b06ef0016c0a5c005b02ab0016c22bc005b01310016c00f4005b00f50016c03bc005b05370016c1664005b059b0016c0c6412a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1d50089c02340227000d03b54041e000a010780168041e08b6010780458041e0a2a0107800a8041e109a010784218041e07fe010783d98041e08ba0107816b8041e108a010784208041e02360107832c8041e08be010782308041e0a1a0107800e8041e012a010780848041e013601068084c142c021300050084c1ecc0213084d0084c210c021302d70084c2114021308410084c046c021306590084c1c04021307090084c1c1c021305370084c0424022704e10089c0bdc022703070089c1c64022705990089c108c022705190089c12040227048f0089c12540227059d0089c262c022700dd0089c024c022709e10089c23f40227013f04bc404260a160109838a804260e2201098380804260e12) (ReplayFast.packedGroup 2 0x45610820115832c8045612fe01158421804560e2a0115827d804560dba011584428045610320115840b8045610fa01158046804560ebe05668089c1ffc022702d70089c16b4022705190089c1f94022709ef0089c1254022706dd0089c262c022709f90089c2784022708c50089c159c0227))))
def a7 : List (Nat × Nat) := [(10,0x3cc1c20ce06082ec13c05e026810403c01a), (14,0x3e01e60ef06c034019c0c906002f014009e042813408201e), (22,0xf307083781ba0ce04f013408201e), (30,0x14006002ec10004101f00ec070011), (40,0x1fe0f307083781820bb), (45,0x100079837c1b00d006702fc17409e02e013408201e), (69,0x1e60e106e833817409e026810403c01a), (71,0xf306e83301820bd), (74,0x79833018a0bb05b8210076037), (77,0xa783e01e60e106e830017609e026810407c03b01c0078034011), (114,0x7c03cc1de0e106f837419c0c9062027811204101f00dc03c011), (131,0x3cc1c20dd067032417809e026810403c01a), (132,0x4001e60d806803381920c406002f81780a004f010403c010), (137,0x4001e60ef07483741b00cc06403001780b7050027808203e01e00e003c011), (138,0x1cf07101e60e806c02a414009e044010403c011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f88093c1c54024f07130093c1c9c024f03f701f74041e0b5e010783358041e09e2010782868041e0b4e010780028041e109a010784208041e1086010784228041e0cb20107808d8041e07fe0107816b8041e021a010780888041e0f66010782d68041e13c20107828e8041e0d160107814e8041e0556010780988041e007a010782818041e0a6e010780838049e0ffe0127800e8049e012a01088083c0ad4020f02af0083c0a84020f05ad0083c1a2c020f09c30083c2094020f082b0083c20c4020f08370083c20ec020f09950083c1c2c020f07090083c1c1c020f08c10083c09b4020f026b0083c040c020f01070093c049c025b02330096c08f4025b085704334049e0342012782868049e1386012784128049e1056012784188049e106e0127841d8049e134e012783818049e0e020127837f8049e0302012780be8049e02e2012782728049e10c6012784ab8049e0f26012784378049e0ace0127827081eba020f09950083c269c020f070b0083c1c0c020f07010083c1c24020f06ff0083c1c1c020f01470083c0524020f086f0083c219c020f08630083c215c020f01710083c08cc1135008f82858023e0a1a008f837f8023e0e0e008f80a681bea0117008f0045c2134011708470045c1bbc011706f104fc4003e0a1a000f80458003e001e010783778041e0de209f88007c1434001f06ff0007c1c1c001f01070007c1ffc001f01270007c003c025b014d037d4049e020e012783ff8049e005a0127822e8049e000a0127822d8049e0a2a012780458049e002a012784268049e10860127816b8049e0b5a012781ff8049e0f660127822f8049e08c2012782868049e0a6e012780968049e0a32012781158049e045e012782d58049e0b32012782478049e0dba012781eb8049e024e0173819a805ce0666017381c9805ce09ce0173835f805ce0706032c8096c14dc025b05a70096c041c025b07ff0096c0684025b00050096c00b4025b045b0096c022c025b05150096c0054025b084d0096c210c025b03ff0096c1ecc025b051d0096c1174025b02d70096c16b4025b08450096c198c025b08410096c046c025b07090096c1c1c025b012d00b9c123c02e705ab00b9c120c02e702ed00b9c058402e7059900b6c03d40e490161838a805860e2201618380805860e0a0161827d805860dba016181bf805860796016181f180586072601618276805860d5a0161818180d12025b05370096c0014025b002d0096c116c025b008b0096c1454025b00150096c2134025b08430096c0ffc025b07b30096c117c025b050d0096c1674025b09dd0096c04b402c3050300b0c037402c300d700b0c166402c3059b00b0c1b7402c30a8f00b0c1b3402c3016100b6c125402db012701c8405861316016184a88058606c209f88096c0014025b002d0096c116c025b008b0096c1454025b00150096c2134025b08430096c0ffc025b07b30096c2774025b01070096c1ffc025b051d0096c1174025b02d70096c16b4025b08450096c2104025b011b0096c1964025b045f0096c1184025b050d0096c0584025b06dd0096c04b402db049500b6c262c02db05af00b6c27e402db09e100b6c1a2c02db08c500b6c25e402db056700b6c0a0402db01d50139404b6000a012d8426804b61086012d81ff804b60f66012d84ee804b60a6e012d81eb804b60dba012d827d804b60a3a012d8422804b61082012d8096805b6066a016d8199805b60726016d8273805b60d7e016d81c180cb202c3059d00b0c16b402c3066300b0c046c02c3065900b0c144c02c3059900b0c024c02c3016100b6c16bc02db09e100b6c1a2c02db097900b6c050c02db02ab00b6c031c02db010f014e405860b32016182928058608aa016180c2805860afe016182cd8058600420161805482492025b059d0096c16b4025b06630096c046c025b06590096c1384025b009b0096c049c025b05990096c23f4025b013f0096c0344025b00c70096c02a4025b01310096c166c025b02e70096c061413c10127828f8049e0e2a012783898049e0e22012783858049e0e0a012783838049e0e1a0127836e8049e05fa0127817a8049e0606012781878049e0e46012782508049e0a36012780898049e07c6012781c58049e1212012784688049e08aa012781ad8049e0916012781cd80fc2022707010089c1c14022704ed01a24026e0e2a009b83888026e0e02009b83828026e09f2009b807f8026e0126009b82cc8026e0dba009b817a8026e0606009b81a280f8a001f05a70007c041c001f07ff0007c0684001f00050007c00b4001f045b0007c022c001f05150007c0054001f084d0007c210c001f03ff0007c1ecc001f051d0007c1174001f02d70007c16b4001f08450007c198c001f08410007c046c001f06590007c117c001f04610007c1434001f09c30007c2094001f082b0007c20c4001f08370007c20ec001f09950007c269c001f070b0007c1c0c001f07010007c1c24001f06ff0007c1c1c001f009b0007c044c001f01150007c123c001f059d0007c00ac001f00e30007c003c024f018f0093c0644024f04e10093c056c024f015d0093c05cc024f01710093c215c024f08630093c219c024f086f0093c1a34024f01490093c089c024f01cb0093c0594024f016d0093c0a0c024f00c10093c040404ed011582d58045605da0115807c804560456011584bc8045604c602508007c169c001f07ff0007c0684001f08450007c198c001f08410007c046c001f06590007c270c001f08250007c20ac001f08310007c20dc001f083b0007c2654001f09a70007c1c3c001f070b0007c1c0c001f07010007c1c24001f06ff0007c1c1c001f002b0007c038c001f018f0007c0644001f015b0007c0574001f01730007c05c4001f08570007c218c001f08670007c21bc001f068d0007c0524001f02270007c072c001f08730007c206c001f08810007c220c001f088b0007c2224001f08870007c0454001f05990007c193c001f000f0093c024c024f00a10093c05ac02c9) (ReplayFast.packedGroup 3 0x39f0084c2724021306c3019b403960a3a00e5827480396022a00e5804480396091e00e58242803960b3a00e582cd80396005600e58071824ca003b0005000ec00b4003b045b000ec1c4c003b070f000ec1184003b045f000ec1174003b000f000ec041c003b0525000ec1cf4003b04f1000ec1434003b008b000ec049c003b084d000ec210c003b03ff000ec1ecc003b02d7000ec2114003b0841000ec046c003b0715000ec1c44003b0701000ec1c24003b0707000ec1ffc003b001d0072c025401cb01090072c0394025b04210096c1074025b07190096c1af4025b06bb0096c1464025b04950096c0f8c025b06dd02404041e000a010782788041e0a1a010780458041e024e010782898041e020e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d838780076024e001d8426800761082001d842180076108a001d832c800760236001d81ff8007605ae001d8086800760f66001d81f8800760b5a001d8083800760a4a001d822a800760e7a001d82bf80076003a00e580d08039601ca0109829b804260212012d84ee804b6073209bc8084c1c2c0213070d0084c123c021304850084c12640213) (ReplayFast.packedGroup 1 0x3e0a1a000f80458003e001e001d827880076005a001d822e8007608be001d80028007608b6001d8230800760b4e001d838a800760e26))))
def a8 : List (Nat × Nat) := [(7,0xf3070837419c0bb04f013408201e), (69,0xf306e83381980bd), (71,0x79831409a049), (77,0x1e60be05b827812208901b80bc04e01e), (137,0xf304f026012e086), (138,0x1e60f006002780f206e028012408203e01d80e003c011), (147,0x3fc1e60c105e02ec134041), (176,0x7983a017c0b705782a413c091), (182,0x3c018008003881b80a004902080f8078029)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14984e180526104a014984158052610620149841b805261076014984d3805260e0601498380805260dfe014982d68052613c201498345805260262014980a1805260502014981558052602e6014980f78052603be014984318052610de0149813680526038a02788018c1674006305570018c165c006307110018c1c3c006305210018c148c006306e10018c12ac006302d70018c1d74006305190018c11ec006305110018c1ffc006305990018c024c006300110018c23f4006300d10018c05ac006300c70018c0304006307670018c0594006301670018c02bc0063003100a4c052c0293014900aec0574114901758292805d602360175832c805d60e2201758387805d603e601758043805d60272017580a1805d60556017580b9805d60a4601758370805d609560175816b805d60eba017580b8805d608f601758288805d60ffe017582b3805d60b320175800881ec202e7052500b9c167402e7066300b9c046c02e709c300b9c209402e7082b00b9c20c402e7083700b9c20ec02e7099500b9c1c2c02e7070900b9c1c1c02e705ad00b9c278402e7068b00b9c257c02e7029d00b9c08cc02e7023d00b9c043c02e7085700b9c267c02e700990433405c6089602d68043c198c010f09790043c04cc010f09e10043c021c02e302d700b8c112c0acd014d827f8053609f6014d836e805360d9a014d85478053611de014d8468805360d36014d8350805360722014d824a80e9a028f084500a3c210c028f071300a3c1c14028f070d00a3c140c028f00e300a3c0374028f00d700a3c14dc028f059900a3c166c028f06dd00a3c1b34028f06ed00a3c2424028f096d00a3c0fac028f039b00a3c23bc028f012d00a3c2344028f069300a3c0c5c028f097100a3c125412a1012d836e804b606e208d28084c0aac0213013b0084c1494021306630084c13cc021301f30084c021c0213029b0084c044412c1008d800a80236109a008d8422802360cc6008d800280236003a008d84218023607fe008d8420802360236008d832c80236001e008d82d3802360a4e008d8389802360e22008d8385802360e0e008d82d580236034a008d8046804260a520109825b8042608b6010982d78042609620109811b804260a3a010984ee80426020e010982818042601ea01098077804260b32010982cd804260d9a01098376804260732071e8046c169c011b05ab0046c0694011b084d0046c2114011b06630046c0014011b08430046c0ffc011b08410046c046c011b06590046c1ecc011b051d0046c2774011b008d0084c1bb4021306f10084c166c021305af0084c08fc021300ef0084c0ba4020d008d82d5802360e16008d838380236011a0109829280426046e0109817480426020e010982818042601ea01098077804260b32010982cd804260d9a010981cc81c7a020f01310083c098c04a500e5807c80396007a00e581318094a011b070f0046c1cd40b5d000782748001e011a0007800381e2a015b06930056c1a5410a5008b842a8022e0d2e0814800ac0074002b0005000ac1bac002b0051000ac049c002b0515000ac13c40029001d8286800761386001d8412800761056001d841880076106e001d841d80076132a001d82d3800760aae001d82cb80076000a001d8293800760e0a001d838680076108e001d8295800760a5a001d8426800760e2e001d80aa8007602ae001d80ac80076142a001d83ff800761476001d829b800761412001d820a80076107a001d80d3800760b5a001d841c800761066001d841680076104e001d843c800761042001d842d80076147a001d804580076145e001d80568007607f6001d82ce8007613ba001d812180076137e001d800e803960a2a00e58132828fa015b01a70056c2134015b04c30056c14ac015b052d0056c055c015b01550056c2654015b05270056c1c4c015b07110056c27ac015b04b30056c1474015b05150056c28fc015b0265000e4022e0b4e008b84238022e109a008b850a8022e0a6e008b82958022e0a5a008b80ac8022e0e2e008b83ff8022e082a008b82ab8022e0e0a008b82cb8022e0e1a008b80aa8022e1476008b841e8022e1072008b84198022e105a008b84138022e10f2008b84108022e10b6008b851e8022e034e008b80028022e0986008b80ab8022e0b42008b80078022e1386008b84128022e1056008b84188022e106e008b841d8022e0a4e008b83df8022e087a008b82ce8022e13ca008b80718022e00b6008b828a8022e011600ad84f5802b60a3a00ad8016802b603320a3e8045c10f40117051f0045c130c011705170045c101c011704090045c12bc011704710045c106c0945005b82618016e0a2e005b82938016e0e26005b83888016e0966005b8204811d2005b05270016c130c005b07bf0016c1674005b05570016c165c005b05210016c0304005b00c30016c02bc005b00a90016c02b4005b059b0016c263c005b06f30016c167c005b03f900724003e0a1a000f84e18003e104a000f84158003e1062000f841b8003e1076000f84ca8003e0b4e000f82ab8003e0b2e000f80028003e0e0a000f83868003e0a26000f80168003e0a2a000f822d8003e08be000f822e8003e0116000f80078016e108e005b82d08016e00b6010782958041e0a5a010784268041e0e2e010784f58041e02aa010780ab8041e02b20107850a8041e0f86010783ff8041e0a3a0107851d8041e0a6e010782d68041e082a0107841e8041e034e0107841c8041e1066010784168041e104e0107843c8041e10420107842d8041e147a0107851f8041e04ca010780cc8041e003a010782478041e0b3a010780718041e13ca00e584f580396091e00e582ce803960a3a00e582ab803960b2e00e5829080396018200e5806180396015e00e5805480396015a00e582cd80396131e00e581e8803960b3e00e583dd8281a003b052b000ec14b4003b0157000ec1434003b070b000ec1c24003b0707000ec28bc003b02ed000ec03e4003b0251000ec258c003b021d000ec215c10cd) (ReplayFast.packedGroup 3 0x1d8291800760dc2001d8255800760eba001d828c8007608f6001d83ff800760b32001d8049800760022001d847e80076027e001d8068800760266001d804380076018e001d8532800760afe001d827e800760152001d829b800760dde001d84908166a002b07b702d74003e0b4e000f80028003e001e0015800e80056002a00318426800c61086003181ff800c6011a00318471800c6097e003183d9800c60a3a00318247800c60b3a003180a3800c60062014983db816ba006308450018c21040063011b0018c210c006307110018c1c3c006301750018c15fc0063009d0018c159c006301490018c148c006306e10018c1d740063003100a5c06840ffd01498292805260cc60149808d805260cb2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8d8490802360a6e008d8015802360182008d804c802360202008d8433802360d02027a8018c1c2c006307090018c1c1c006308c10018c07540063026b0018c0404006302730018c031c006302270018c02bc006308570433400760b3a001d8422800760cc6001d8420800761086001d83bb800760236001d832c80076108e001d8388800760e1e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8d8415802361062008d841b802361076008d84ca802360e16008d8384802360e0e008d827e80236021e008d8057802360152008d814f8023610ae008d82cd802360dda) (ReplayFast.packedGroup 0 0x8d82d6802360d16008d8292802360b3a008d84e180236104a))))))
def a9 : List (Nat × Nat) := [(3,0x3000a004101f00f007003000c8044018005), (7,0x3cc1c20ce04f013408201e), (10,0x3cc1e20dc05d82780f801e), (14,0x7102000fc07c83cc1e20e106682b813c06e02080c003c019), (22,0xe284b81fe0f3078838418209e037019007c03b018007801c004), (24,0x1c0c2f012e07c03cc16e0ae04001e40e806e02480f807603801b80c005e019), (45,0x7f83cc1c20de06e0340182041), (67,0x5002000fc07983841800b704f010407c03b01c00c003c01d), (69,0x554042002800c004), (70,0x5f02f012e07c03cc1e20cd05d82dc15c09e04001f40dc04f01f00f007603801b80c005601e), (86,0x2aa0214014006), (114,0xf006002ec10007103701b00a004101f00ec070011), (131,0x78030010007103701b00a004101f00f0070030), (132,0x50417608003e81b009a04101d8074032014), (150,0x1e60e106e02f016e0ab0548274134091), (163,0x3880f307883bc1c20df06e02f817609e02080c405e01e), (166,0x3cc1e20ef05f02f016e0b005682a413808a), (184,0x2000f9079838416e099)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x161002dc14dc00b70091002dc082c00b70789002dc1e1400b701c7002dc07d400b708630437400b6045a002d807a800b60eaa002d8131804c2003b05ab000ec270c003b0825000ec20ac003b0831000ec20dc003b083b000ec2654003b070b000ec1c24003b0707000ec16bc003b001d0016c1664005b00f50016c04c4005b01070016c098c005b02350016c08c4005b07550016c215c005b021f0433400760b5e001d82d580076005a001d828d800760472001d82cd800760dda001d81cc800760786001d836680eaa002b05ab000ac0ffc002b08b9000ac14a4002b0663000ac05b4002b0599000ac0074002b08ed000ac16bc002b002d000ac08dc002b0235000ac00540b49002d82d5800b60e16002d8383800b6020e002d8281800b601de002d82cd800b60dda002d81cc800b60d9a071e800ec142c003b05ad000ec1f94003b0115000ec05840a6d001584e180056104a001584158005610620015841b800561076001584ca8005614420015831780056003a001580988005604c600158524800560eaa001582d7800560456001584ae82142001f05270007c1c4c001f07110007c26fc001f04b10007c2134001f08430007c0ffc108d000384e18000e104a000384158000e10620003841b8000e1076000384ca8000e0b4e000380028000e0e16000383848000e0e0e000380078000e0b4a0003800a8000e0a56000382968000e109a000383b88000e0ffe000380a88000e0006002d828e800b613d6002d81fd800b60b3a002d8125800b6048e002d842b8219a000705a70001c00540007084d0001c2854000705370001c14ac0007000f0001c16940007052d0001c105c000707710001c1ffc000701530001c155c000707050001c165c0007070d0001c053c00070a3b0001c20f4000708390001c20cc0007082d0001c209c000708790001c20840007085b0001c28f4000701ab0001c0544000709e30001c16bc000700050001c130c000709c30001c20940007082b0001c20c4000708370001c20ec000705270001c1c4c000707110001c000c005b059f0016c021c005b00af0016c1454005b0a1b0016c12cc005b00510016c141c005b03fb0016c1684005b059d0016c1f1c005b09dd0016c038c005b005b0016c00b4011304530044c032c0113057f0044c0224143d0087850a8021e0a6e008784e18021e104a008784158021e10620087841b8021e1076008784ca8021e0a4e008783858021e0e12008783838021e04ca008780cc8021e011a00878043802660b56009983df802660b3a0099807180266023e0099804c802c6012e00b18061802c610ce00b18045802c6016208568057c269c015f07030057c1c04015f06ff0057c0644015f018f0057c056c015f086f0057c057c015f08630057c05dc0115008d850a802360a6e008d84e180236104a008d8415802361062008d841b802361076008d84ca802360a4e008d8132802360332008d8043802360b56008d83df802360b3a008d807180236023e00c08043c03e4010f02e905244000e0b4e000384268000e142a0003829b8000e0a56000382d28000e0a5a0003820b8000e0ee2000383ff8000e02a6000382ab8000e0e0a000382cb8000e0e1a000380a78000e14760003841e8000e1072000384198000e105a000384138000e10f2000384108000e10b60003851e8000e0356000380028000e0a4e0003838a8000e0e26000383888000e130e0003836d8000e07f2000384678000e07be000381f08000e0966000382718000e0d2e000382768000e09f20003828a8000e0116000380af8000e0006008784468063a002b000f000ac1694002b05a7000ac0014002b0841000ac210c002b0845000ac211c002b03ff000ac0054010f05ab0043c0234010f009b0043c1474010f09dd0043c0074010d009b82938026e0e26009b83888026e0962009b822d81eca011b05af0046c12dc14d5008782d58021e0cc6008783bb8021e02360087832c8021e0e22008783878021e05d2008780988021e04c6008781408021e055600878043802360a46008d825d802360dc2008d8255802360eba008d828c802360ffe008d80d481d52010f05ab0043c270c010f08250043c20ac010f08310043c20dc010f083b0043c2654010f070b0043c1c24010f07070043c16b4010f068b0043c24a4010f08570043c00c4010f02230043c087410cd00318345800c60e1200318383800c604ae0031813d800c6046a003181358219a003b00f9000ec03d4003b00ef000ec14dc003b0599000ec166c003b06ed000ec0e64129100158423800561086001581ff80056097e00158471800560f660015828e80056091e001582ce80056002a001d82288007608a6001d82308007608ba001d82bf8007605ae001d800e800c601c60031806e800c601ae0031829b800c60b32003182cd800c60dda00318243800c6063a0950800ec2784003b05af000ec1674003b0439000ec2114003b0663000ec2104003b0843000ec1ddc003b011b000ec1964003b0847000ec021c003b0143000ec0a04003b02ab000ec0234003b00c3000ec267c003b04e7000ec00ac003b0093000ec14dc003b08e502cc400560b3a0015828e80056087200158422800560cc600158420800561086001583bb8005602360015832c80056108e001580a380056002a001d829280076003a003182b3800c6013a003180b8800c60afe003184f0800c6010e003180a1800c6050200318155800c6011a00318061800c6133e00318273800c6005600318049800c60a6e003182cc800c606ea08e4800ec1494003b059d000ec2114003b0663000ec2104003b0843000ec1ddc003b011b000ec1964003b0847000ec270c003b0825000ec20ac003b0831000ec20dc003b083b000ec2654003b001d0018c16b4006309e10018c1a2c006301310018c050c006302810018c0aac00630031004dc1ffc0137008d004dc030c0137099f004dc00ac013704f9004dc024c01370537004dc16640137009b0057c0f5c015f047d0057c1b740725) (ReplayFast.packedGroup 3 0x15800180056115600158007800560a3a001582d4800560b4e001584268005610820015842180056108a00158423800560cb200158331800560236001581ff80056117200158471800560a52001582d58005613ba001580d680056002a001d83ff80076003a005b83788016e096a005b82d68016e005a005b82cc8016e0dba005b81bf8016e00b6008782818021e01f2008780778021e0a6e008782cd8021e060e0087836681eaa00b705ab002dc16a400b701ad002dc00b400b70599002dc270c00b70825002dc20ac00b70831002dc20dc00b7083b002dc269c00b70703002dc1c0400b706ff002dc04c400b70107002dc086400b70263002dc146c00b70755002dc1f7400b70519002dc144c00b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x51d000ec16a4003b09c3000ec2094003b082b000ec20c4003b0837000ec20ec003b0995000ec169c003b05ab000ec2774003b02f1000ec03e4003b03fb000ec230c003b08b9000ec16b4003b04b9000ec16bc003b066b000ec1a2c003b07d7000ec1694003b0771000ec1ffc003b0a53000ec073c003b028704e040056000a00158381800560e02) (ReplayFast.packedGroup 1 0xec0054003b0a15000ec14dc003b0005000ec1c0c003b0701000ec000c003b08ab000ec003c003b))))
def a10 : List (Nat × Nat) := [(1,0x1e60e1067027808201e), (7,0xff07983b81bc0ce), (10,0x1e60ce060027808201e), (14,0x7141e60f0067027808201e), (22,0x30010007903881b80a004101f00f0070029), (24,0x3971c0c2f017007c03cc1e008003e81e40e206e03400e006e030), (77,0xff07983b81c20be)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d830a80236010a008d845a802360272008d8131802360556008d8046802460b920091836e8024606fe00918366802460782009184fd80246066209548046c0214011b06170046c16dc011b070d0046c1574011b097d0046c207c011b08750046c208c011b08290046c20bc011b08350046c18ac011b086b0046c2654011b06590046c198c011b051b0046c1c44011b070f0046c1c2c011b07090046c1c1c011b00f50046c094c011b02570046c06cc011b01b90046c1464011b022d0046c0894011b021f0046c182c011b07ff0046c1864011b08670046c1224011b06e10046c129c011b08570046c186c011b044d0046c24a4011b05750046c0104126d0087830b8021e109a008784208021e0bfe0087832c8021e0a520087828d8021e096e0087825d8021e15320087830c8021e1292008782e48021e01ea008781168021e0262008781318095a005706170015c2134005708410015c17fc005706590015c14a40057051b0015c1bb40057003d0015c098c005700e50015c03e4005701b70015c06ec005702570015c182c005706150015c0c9c005704bb0015c0eb4005706190015c1b340057022d02e440076000a001d8293800760e26001d8388800760e06001d8380800760962001d804d822aa002b0715000ac1c4c002b06ed000ac0fc4002b04f1000ac2504002b0003000ac0014002b070b000ac1c0c002b0701000ac1c1c002b0a15000ac280c002b0727000ac2104002b0843000ac1dec002b06db000ac22ac002b08c3000ac232c002b08b9000ac1044002b000f000ac14a4002b04b9000ac13d4002b051d000ac2774002b071f000ac1404002b04f7000ac1b34002b0015000ec151c003b0615000ec1864003b0617000ec186c003b05c9000ec06ec003b065f000ec03dc003b022d000ec0074005702530015c139c0057025f0015c0f04005704f900504005609ea0015850a80056002a002b82a6800ae0a92002b82a5800ae0a9e002b829d800ae0cbe002b8345800ae03fa002b80d6800ae045a002b838e800ae04b2002b852a800ae04ce020e800ac0054005701af0015c06c40c390015801480056024a0015801580056002a0087830f8021e0c46008782e78021e03fa0087807b8021e00ce0087812e8094a005700290015c1884005706250015c1744005701fd0015c03dc005700670015c097404a50015801480056024a0015800a800ae003a002b830e800ae03fa002b8033800ae0f46002b810a800ae03a6002b83a9800ae0af2002b80f6800ae14b60590800ec1a2c003b065f000ec0494003b00f7000ec08b4003b0253000ec0a1c003b0935000ec040c04f5001584d3800560e0600158380800560dfe001582e5800561456001580fe80056105600158033800560f460015841880056042a001580df80056038e0015841b800560ea60015841d8005603b600158431821ba000700050001c1c2c000707030001c1c04000707070001c169c00070003000ac213c002b05a3000ac2104002b0843000ac2114002b0847000ac2614002b0a15000ac1b6c002b06eb000ac14dc002b0015000ec16ac003b01b1000ec0074005708ab0015c230c005708b90015c003c005705ad0015c14a4005704b90015c1474005709dd0015c16bc0057068b0015c00ac010f04110043c13d4010f00870046c03dc011b00f10046c1664011b059b0046c1b34011b03990046c0eac011b051b038f4021e0b5e008783348021e0b5a008783458021e0cbe008782d48021e0b56008780d88021e1386008784128021e1056008784188021e106e0087841d8021e132a0087838a8021e0e26008783eb8021e0b4a0087802d8021e0b36008781cc8021e07e2008780448021e07520087828d8021e04a6008781598021a011303210044c0c540ff1008782d78021e0cd2008782d68021e0d16008782d48021e0b56008784e18021e104a008784158021e10620087841b8021e1076008784d38021e0e16008783818021e0e020087837f8021e0e0e0087838f8021e053e008784af8021e0d9a008781478021e03ce008782cc8021e10c6008784378021e045a008780fc8021e037e071c802dc19a400b7068b002dc197c00b7070b002dc1c2400b70707002dc13fc00b70239002dc204400b70253002dc043c00b7028d002dc0a1c00b7090f002dc215c00b70867002dc09ac00b7021d013d400ae0b5e002b8334800ae0b56002b850a800ae0a6e002b8281800ae078a002b81e4800ae0b36002b82cc800ae0472002b8326800ae1022002b8129800ae021e002b8130802da003b0005000ec169c003b0003000ec213c003b0841000ec210c003b0847000ec168c003b0985000ec0054003b06eb000ec1b6c003b0715000ec1c4c003b0711000ec130c003b09eb000ec1dec003b074d000ec1d0c003b09dd000ec0ec4003b03af000ec0f8c003b03f1000ec044c003b069703fc400560b460015850a800560a6e00158375800560db60015829380056119600158260800561262001583df800560ef6001583a6800560e860015827a800560b3a001582818005607aa001581e8800560afe001582b3800560056001582cc800560b360015832e80056012600158005824aa000700050001c000c002b0015000ec016c003b0841000ec167c003b001d0043c0fe41195005b80018016e0b52005b800a8016e142a005b829b8016e0122005b82d38016e035e005b80028016e0e06005b83808016e1156005b80078016e0a3a005b84e18016e104a005b84158016e1062005b841b8016e1076005b84ca8016e1442005b83178016e0a4e005b83888016e0e1e005b832c8016e0eee005b84218016e003a005b84658016e0982005b83df8016e0a0e005b82038016e080a005b82018016e07ee005b82ce8016e0b42005b80158016e01c6005b83318016e00b60087809a8021e05de008781758021e10a2008782d78021e09560087824a8262a00b7059d002dc14dc00b70137002dc050c00b70037002dc00e400b700c3002dc138400b704e5002dc02a41425) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x670050c00a4014300990050c152c014305910050c23fc0143050f0050c1d4c014301eb0050c07b40143060f0050c12240c490099807a80266035a02528048c1714012305cb0048c1734012305830048c198c012300850048c07f4012301ad0048c22d4012302190048c1ef4012307530048c171c012301ed0048c12240ba1008d84848023613f6008d81ac802360d8207f88043c1404010f06dd0043c0dfc010f06cd0043c2a3c010f03c10043c27ec010f06a104e3400ae003a002b8002800ae0926002b84ee800ae0a02002b8294800ae0dda002b84a0800ae0006002b828d800ae002a002b8426800ae1082002b8092800ae1086002b828e800ae0bfe002b8331800ae0056008782a38021e010e) (ReplayFast.packedGroup 2 0x50c0494014306630050c0284015f08b50057c25ec015f00850057c03d40c3900a1828d8028604c600a18050802be0c3a00af82c7802be01ea00af803b802be04a600af8287802be036200af847f81522014302630050c08640143013d0050c146c014300850050c07f40143))))
def a11 : List (Nat × Nat) := [(1,0x79833813c01e), (10,0x1e60ce06082f81760b005682a813c06c), (14,0xf3077033817c09e), (21,0x8083cc1da0ce05f02ec1600ad055027809c02c), (45,0x70307e03e01e60f005d82000fa07903881b80a003b01b80c005a011), (67,0x1e60be05e02dc1600af05682a815209b), (68,0x1e60cd056827813608d), (70,0xf305e02e01600ad055029013c09b), (72,0x1e60f007683801800ad054027010004f01d80dc05001f), (76,0x2e00f004001c40dc06c030813c082029), (80,0x7983c01da0e006002c015a09e04e0238118080037013c08203b01b80a403e01a)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x115827880456003a0115828e8045600660115805380456022a011b845a8046e007a011b827a8046e00fa011b803b8046e0a76011b82b58046e0b06011b819b8046e06a2011b840180cb2022b013d008ac0aac022b095b008ac019c022b095f008ac15ac022b04f5008ac01dc022b0513008ac28940b0500ef8421803be108200ef8278803be0bda00ef807780456116a0115815580456027a011584038045612be011582b7804560a26011580f980456013a05868077c1c1401df070d0077c13d401df00770077c27f401df05870077c200c01df035103914029e0cb200a780198029e01ba00a780988029e0286093e804fc2134013f0841004fc1964013f061b004fc1744013f05f5004fc00cc013f00dd004fc04c4013f0143049f40046003a0011836a800460d9a0011804880046000a0011845c800460a360011800a800460dda001184a08004600b200108048c1c440123070f0048c148c012304ab0048c1254133500598389801660e1e00598333801660cd2005982c4801660c0e0059822a81cea0023051b0008c0054002306050008c1b34002305c50008c17fc002306d10008c13dc002306d90008c1b54002300050008c149c002307110008c1c4c002304b30008c1454002308b90008c1bb4002309410008c000c0023084d0008c2104002301250008c210c002307150008c0fc4002304f10008c00740023051d0008c1c140023070d0008c004400b30603002cc123c00b30487002cc121400b305eb002cc17f400b30607002cc00cc00b30093002cc1a2c00b300590048c0d44012307230048c0244013f0067004fc018c013f04f5004fc0104013f080302b840246019e0091815280246017e0091808780a7a00b304f1002cc1c5400b30711002cc1c2400b3070d002cc1fe400b30589002cc1a5c00b301f3002cc0e2400b3095f002cc0f8c00b302a5002cc13b400c50011830280046109a00118420800460b8a0011832d800460bfe001184bf80046108600118278800460a3a00118389800460e1e00118380800460e0a00118384800460e0e00118386800460a3e001181168004613ba00118240800460a02001180508004607820011827c8004607ba001181c2800460e32001183918004606a2001182c48004600b2001183038004614d60011839d80046012a001182fe8004608ba00118230800460f1e001180d2800460ffe0011812c8004604be0011804f8004609c20011800880246068e0570802cc181400b305b5002cc1c3400b3055b002cc25f400b3081f002cc21d400b30823002cc20a400b3087b002cc20dc00b3083b002cc171400b3065b002cc049400b309a7002cc1c0c00b30701002cc1bfc00b3068b002cc0164012308930048c22540123095f0048c1e040123027b0048c07c4012308630048c09b410dd002b8376800ae1282002b8001800ae0a36002b800a800ae109a002b8420800ae024a002b84bf800ae1086002b838a800ae0e26002b81f8800ae09e2002b800e800ae0a3a002b8002800ae134e002b8385800ae0e06002b8380800ae0e0a002b837f800ae0e0e002b8386800ae0a52002b8249800ae13ba002b8280800ae00560091804380246012200a7825b8029e097600a7854c8029e0e3e00a781938029e0daa00a7836c8029e09ee00a783688029e014200a781e08029e09f200a781ee8029e070a00a783918029e09c600a781a88029e01ae00a782da8029e0ab600a783018029e0b8a00a782c48029e0c0a00a783038029e12fa00a7832d8029e0cce00a783458029e045a00a7840f8029e10ea00a784118029e105200a7843d8029e106e00a7841d8029e00b200a784498029e112a00a784af8029e0f0200a7813d8029e03e200a784318029e04da086e802cc181400b3068b002cc171400b3065b002cc190c00b30571002cc1d2c00b304e1002cc027c00b3092d002cc029c00b302a7002cc040c00b3095f002cc01640f0500d784208035e024a00d784bf8035e0a4200d783318035e0cb200d7806b803be019600ef82d8803be0ab200ef82c1803be0b9e00ef82e8803be00ee00ef8345803be116a00ef8448803be027a00ef80a2803be055600ef84a7803be0c9200ef83c1803be129a00ef83c0803be008608a2806bc210401af0659006bc198c01af0125006bc25fc01af0521006bc158401af05bb006bc164401af0623006bc189401af0077006bc1a2c01af08b5006bc224401af013d006bc051401af02ab006bc253c01af0649006bc1e0c01af094d006bc1e0401af004304514032e01ea00cb80988032e020e00cb809f8032e04c600cb82878032e036200cb80518032e133a00cb82708032e0672054c8050c1c54014307110050c1c140143070d0050c0ee4014306c50050c0f8c014306b30391402460dda0091838a802460e26009181f880246010e00918280802461282009180928024609e200918048802860daa00a18282802860dc200a181ec802860dbe00a184fd80286078200a1836080286011200a18273802860ff200a1818c80286014200cb83318032e016200cb830e8032e0c3e00cb83068032e0a9200cb80d38032e005a05ca8058c0214016301fd0058c22d40163013d0033402860c0600a18300802860c0a00a182b880286035a00a180fe8028600fe00a180e981e8a012306ed0048c1c54012307130048c0fc4012300870048c1404012309410048c1c44012307050048c1c340123008d0048c1b64012304f70048c1b44012303a50048c0244014303510050c1c8c014303850050c0f8c014306b301e0402460a0200918092802460a3600918278802460e2200918387802460ff2009183628024607820091827c8024607ba0091804880286014200b18301802c60c0200b182c4802c6035a00b180fe802c600f200b18057802c60a3200b18052802c6045a00b18129802c60c0a00b18133802c6094e00b1828881cc2015f06030057c196c015f02590057c0974015f025f0057c099c015f08070057c027c015f07310057c15c4015f04e10057c14440695) (ReplayFast.packedGroup 3 0x115807280456066e053a8077c1b6401df06d50077c164401df060f0077c01dc01df0a350077c0d340af100c784268031e108200c7832c8031e0b9200c7830b8031e01ea00c781168031e026200c781318095a013f051b004fc0054013f084d004fc2104013f0659004fc1bb4013f0941004fc198c013f03a5004fc1b44013f06cd004fc1b64013f06d5004fc000c013f0125004fc1c54013f0713004fc0fc4013f001d004fc1474013f0005004fc123c013f0487004fc125c013f0485004fc027c018f068b0063c03bc018f01150063c1724018f00dd0063c024c018f01310063c050c018f02ab0063c031c0237010f014f40456109a01158420804560cb20115833180456000601158092804561086))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9f80928027e1086009f838a8027e07e2009f82788027e0a3a009f83878027e0e0a009f83868027e013e00c784ee8031e0a0200c780508031e078200c7827c8031e07ba00c781c28031e0e4600c782718031e06a200c780638035e01ae011582928045614d60115839d8045608be0115822e8045608c201158077804560196011582e380456034a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9f83318027e003a009f836a8027e0d9a009f80488027e074a009f83688027e09ee009f80028027e0a4e009f83888027e0e26009f82598027e0a2a009f845c8027e0006) (ReplayFast.packedGroup 0 0x9f828d8027e002a009f84268027e1082009f80088027e0cb2009f83768027e1282))))))
def a12 : List (Nat × Nat) := [(8,0x10007983b419c0be05d82c015a0aa0528278100040), (21,0x4041e60ed06702f81760b005682a813c02c), (44,0x8003cc1c20c005d810007a03b), (72,0x4001f20f307783b41700a8), (79,0x10007983b419c0be05d82c015a0aa0528278100079), (80,0xf307782f81700b7057826c11e084), (83,0x6002b810006e027810407c03c01b80bc05201f), (87,0x7983c01800b8054027812c09404001b80d806803081780a004001f00dc052026012008003e01a), (88,0x600278100061027810407c03c01b807c03400e), (101,0x7c03cc1e00c005802a011c08c04001c40dc06c027810407c03c01c00a404c024), (119,0x3cc1e00d8066029414009c04b01c009e04101e00dc03e01a)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15800a80166009a005982c4801660076005982b88016600820059803d8250a007706df001dc0dbc007706c9001dc0d9c007703a10484400560e0a001583868005600c6001580338005600820015827a8005600ea001582b8800560b120015836f800561006001583648005606ce0015818f81c8a002306ed0008c000c002307150008c1c4c002307050008c1c34002309410008c0fc4002304f10008c0044002b03a9000ac0eac002b04e5000ac1b04002b0089000ac1b54002b06d9000ac1b34002b06d1000ac1fe4002b0723000ac13cc002b0319000ac0d54002b035d000ac1f74002b0015001dc213c00770411001dc171400770543001dc17f400770841001dc210c00770a25001dc17fc007700cb001dc069c00770125001dc15c400770029001dc01040077000b001dc1e0c0077006d001d4005609e60015827880056003a0015800180056000a0015839380056023a0015833180056109a001584208005610860015851280056002a0059801580166027a00598048801660a2a005984718016613ba00598280801660142005981c280f02005700810015c1964005708b50015c04cc005700fb0015c038c005700f30015c17340057048f02e140056109a00158420800560cb20015800180056000a001582a3800560a7600158299800560a9e0015803e8005611ae0015809e80056116a001580998005605d20015806e800560a9600158247814fa002307150008c1c4c002306ed0008c0fc4002304f10008c2504002300030008c0014002305270008c1c44002307050008c146c002300150008c2134002308410008c210c002301250008c00ac002304b30008c145400230011002cc25b400b309fb002cc023400b304e5002cc1b0400b30089002cc141400b306dd002cc1b8400b306df002cc1fe400b3035d002cc0164013f0663004fc027c018f054d0063c14cc018f007d0063c256c018f013d0063c22d4018f02ed0063c0b9c1539009f84268027e1082009f80018027e0102009f80488027e027a009f845a8027e0266009f80798028a012300030048c02040123095b0048c019c0123002902ba40166109a00598420801660006005982ff801660b8a005982a1801660bfa005982b8801660052005980d38016600820059803d8016600160059801d8016600da00628008c0014002305270008c1c44002307130008c12cc002305150008c22e40023051b0008c00540023084d0008c210c002308410008c1c54002306ed0008c0fc4002309410008c0074002300030008c1c3c002307010008c1c24002307070008c1b54002304f70008c1b34002306d10008c0e94002300910008c004400b3009f002cc171400b300590063c1814018f065b0063c031c01df09dd0077c180c01df05010077c028401df022d0077c0b9401df03c10077c120401df06070077c0e1401df0a6b0077c1cec01df07190077c025401df05fd0077c117c01df04610077c115401df078f0077c162401df07ff0077c035c01df04e90077c03dc01df00750077c006c0f1900d7819b8150a018f051b0063c0054018f05ff0063c1bb4018f09410063c000c018f084d0063c2104018f01250063c1c54018f07130063c0fc4018f04f10063c0074018f051d0063c0014018f048f0063c121c018f04970063c1214018f05eb0063c17f4018f06070063c00cc018f00930063c1a2c018f00c7006bc13d401af0067006bc033c01af02a5006bc24fc01af00bf006bc037c01af010f006bc150c01af0299006bc0dc401af01f302c44031e000600c782ff8031e0bd600c780198031e109a00c784218031e108200c782788031e003a00c7828e8031e018e00d7806f8035e127e00d780678035e00ce00cb83828032e0e1a00cb803d8032e00ea00cb82b88032e0b1200cb81a88032e100607228063c000c018f05ff0063c17ac018f00330063c150c018f03370063c0ccc018f06c50063c1aac0659009f80088027e003a009f836a8027e0d9a009f80488027e0146009f804f8031e0c3200c781768031e05ce00c7830b8031e090a061a8051c173c014702ed0051c0b9c014705cd0051c12140ba1009f828d8027e002a009f84268027e1082009f832c8027e0dda009f84a08027e0cc6009f80088027e074a009f83688027e0d9a009f827b8027e0db2009f836a8027e000a009f82938027e0e22009f83898027e0966009f828a8027e1172009f84218027e0e2a009f81f88027e003a009f828e8027e0006009f804f8028e05da00a381738028e018e00a382478028e092e00a382428028e0bea00a380198028e01ba00a380498028e127e00a384098028e01a200a3827a8028e010200a380518032e0a9e00cb827080cca018f06d50063c13c4018f07130063c1c3c018f09dd0063c1894018f05010063c0284018f0a6b0063c1cec018f03c10063c1174018f04610063c1154018f03dd00774027e003a009f80488027e000a009f82938027e0e22009f83898027e0966009f828a8027e1172009f828b8027e09e2009f80018027e0e1e009f804f8031e13ba00c783118031e0a0200c780508031e05d200c781e08031e14d200c783148031e07ba00c783088031e0e7600c7822e8031e08c200c7822a8031e0b2600c7803b8031e146a00c781a6815ea013f0659004fc1474013f0703004fc1c04013f06ff004fc123c013f0497004fc260c013f0033004fc0374013f0093004fc24fc013f0813004fc0344013f04f5004fc0204013f00a3004fc1534013f04e1019940046003a0011836a800460d9a0011804880046074a001183688004609ee0011837680046128200118001800460a360011800a80046109a0011842080046024a0011838a800460e26001181f8800460a3a00118002800460e0600118380800460dfe001180088027e0cc6009f804f8031e0c3200c782e78031e018e00cb82478032e014e09828063c173c018f06190063c2134018f08410063c1964018f08430063c1474018f09dd0063c188c018f05010063c0284018f03c10063c13e40195) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x843000ac2114002b0125000ac1dec002b03eb000ac17fc002b05eb000ac00cc002b0059000ac1714002b0015004fc024c013f0543004fc02fc013f0441004fc033c013f009f0050c16240143004d0050c27a4014300630050c13d4014300730050c13b4014305710050c1b7c014303e30050c0e24014306b50050c1abc0669009f82a18027e0006009f82ff8027e0bd6009f80198027e0632009f81b88027e01ae009f81998027e0d56032c802cc1c5400b30711002cc1c1400b3070d002cc1b7400b306cd002cc2a3c00b3014d002cc1b2c00b30723002cc0e0c00b303e3002cc1ab40f55001582f580056024a001582e2800560cb6001580498005601be0015806080056019a001580678005601a2) (ReplayFast.packedGroup 2 0x9f803b8027e140a009f84008027e0ad6009f806e8204a002b0703000ac1c04002b0005000ac0074002b0399000ac2774002b08e3000ac22ac002b0515000ac0e6c002b04fd000ac1bb4002b051d000ac000c002b0715000ac1c44002b0709000ac1c34002b084f000ac2104002b))))
def a13 : List (Nat × Nat) := [(8,0xf306702f81760b005682a813c02c), (10,0xf306702f81760b005682ac13c040), (21,0xa003fc1e60ef06002a008203e01e00dc03e011), (29,0x1e60e105e02dc15a0ab04e826813201c), (44,0x1e60f107782f81780b705802b415208a), (72,0x71023c0f3067027813005e02080f8034011), (79,0xf305d82dc15c0ab054027813005e02080ec06e02c00f807401c00c), (81,0x7c03cc1da0ad0540204082028), (101,0xf306002f81760b805b8280136084020008403e011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ed004fc1b7c07c50059833180166023a005980998016612f6005980428016600fa005982948016605da005982a4801660a66005980b881532005706ed0015c0074005700030015c0014005707150015c1c4c005700810015c0054005703990015c0f14005703c30015c2504005703f10015c21340057011d0015c198c005704f10015c21040057002b002cc04f400cd00158281800560dda0015800e80056000600158002800560e2a001583898005613ba0015824e8005607a2001581e7800561172001584268005610820015842180056108a00158092800560cb200158409800560cc6001580998005601420015809e8005600ce001584f48005609e2001582c380056007603f08008c1bb40023001d0008c1474002300030008c0014002307030008c1c0400230011000ac13f4002b0399000ac2774002b08e3000ac124c002b0515000ac22ac002b0015002cc0164013f0a15004fc1c9c013f07a1004fc049c013f0a17004fc2114013f07f5004fc281c013f04f1004fc0dcc013f0413004fc1b8c013f06e5004fc027c018f00810063c031c01af05e9006bc048c01af00c1006bc033c00cd00c780018031e010200c784eb8031e0e0600c783808031e0dfe00c780908031e00ce00c780678031e018200c782e18031e0bde00c782b78031e130600c780798031e001607fc8060c038c0185009f829d8027e0a7e009f82998027e0a82009f806e8027e0246009f803e8027e143a009f80678030a00b30011002cc005400b30703002cc1c0400b30005002cc007400b30399002cc277400b308e3002cc22ac00b30515002cc0e6c00b304fd002cc1bb400b30003002cc213400b30843002cc211400b30059004fc0fac013f009f0060c13cc0183003b0060c0304018f04e70063c285c018f04e90063c1104018f03190063c0dc4066d00c1842680306108a00c1833180306000600c1842080306024a00c184218030613ba00c1800280306018200c782748031e088200c7818c8031e06e200c781998031e066e00c7835580cb2018300a10060c028c0183053b0060c14cc018300dd0060c01f4102500a3804081e1a0143053f0050c27f40143056f0050c00ac0143013d050e4027e0022009f800a8027e109a009f84228027e0cc6009f800e8027e0dda009f81cd8027e0732009f84ee8027e1086009f802c8027e0006009f84208027e024a009f80028027e11c6009f828a8027e09fa009f804f8028609d200a1804080286005600a1850b802860f0e00a1809e8028613d20586804fc2134013f0011004fc0054013f0703004fc1c04013f0005004fc0074013f0399004fc2774013f08e3004fc22ac013f0515004fc000c013f009f0050c285c014304410050c02840147058d0051c00cc0b0d00a181cc80286000600a1850b8028609ce00a1842280286108200a181cd802860e0a00a183868028600ee00a180508028e0e4600a3805180306066a00c1819c8030606ea00c1827280306140a00c182ba80306006608008051c2114014700030051c2104014701250051c0bdc014702f30051c1ffc01470aa10051c15d401470033040040286073200a1800180286142e00a1827380286108a00a1842080286024a00a1818b80286066e00a1819c8028606ea00a1817f802860ffe00a18550802860aea00a1801982002013f0011004fc0054013f084d004fc2114013f0663004fc0074013f06ed004fc0e6c013f0399004fc2774013f0843004fc0164013f0841004fc1964013f0003004fc0494013f0703004fc1c04013f0005004fc238c013f08ab004fc1454013f0493004fc1c14013f070d004fc0304013f0441004fc027c014307230050c0cb4014303170050c0cdc014303390050c13d4014304650050c0dd4014304e10050c0bfc014302d70050c1ffc014300a10051c27a401470aa10051c04f4014708010051c15ac014700dd00994027e0e06009f83808027e000a009f800e8027e0022009f81cc8027e13ba009f84718027e1156009f80018027e0a2a009f800a8027e109a009f84208027e1086009f83768027e0736009f802c8027e0182009f82208027e108a009f83318027e0cb2009f80928027e0926009f828f8027e0e2a009f83888027e013e00a382708028e05ee00a383558028e0d5a00a383578028e05e600a383ff8028e07c600a383708028e13de00a382508028e074600a3819b8028e09ea00a380508028e13d200a385508028e027a00a384008028e0ad600a3806e804ca014308450050c2104014301250050c164c014305650050c0104014301d504974027e0006009f80088027e0732009f80028027e003a009f84ee8027e11c6009f828a8027e002a009f84268027e1082009f84218027e0dda009f81cd8027e00b2009f80608027e0142009f827a8027e013e00a382c18028e0b0e00a3806e8204a013f084d004fc210c013f0005004fc0074013f0011004fc0e64013f09dd004fc124c013f0703004fc1c04013f08e3004fc22ac013f0003004fc1454013f0015004fc2104013f06ed004fc0e6c013f0059004fc0304013f00a1004fc1194013f02d7004fc0dd4013f04f5004fc1104013f0845004fc198c013f0659004fc0494013f0715004fc1c44013f004d004fc27a4013f009f0051c04f4014704e50051c04cc014708b50051c0ce4014706b30051c1ad4014703e30051c1b54014703a70051c121c014700a30063c0374018f056f0063c17bc018f0a3502f6403060a6a00c1829d803060a7e00c1803b8030601ba08128050c0044014300150050c2134014308450050c198c0143001d0050c1bb40143039b0050c0e64014309dd0050c210c014300590050c000c014308410050c0494014307030050c1c04014300050050c238c014308ab0050c1454014304930050c1474014307150050c1c44014304410050c0cd4014303330050c1acc014306b50050c1394014303a30050c0f8c0143098b0050c1b84014306df0050c027c0143058d0050c164c014305950050c160c014305870050c0b9c014d) (ReplayFast.packedGroup 3 0xca8015c0f14005703d104ee400560dda0015800e800560a3a0015800180056000a00158015800560a8e0015802c8005613ba0015800a801ae0a7e006b828f801ae093a006b81e8801ae079e006b824c801ae00d6009f803e8027e1172009f84268027e0a76009f84c58027e0a66009f84208027e1086009f84228027e0a9e009f836f8027e14f2009f83318027e05ce00a6802cc00ac00b30503002cc1bb400b3001d002cc000c00b30005002cc1c5400b30713002cc1c4400b3048f002cc0e6400b303b1002cc0f1400b303c3002cc152c00b30941002cc0fc400b3084d002cc14ec00b3011d002cc13c400b30841002cc210c00b3065b002cc0164013f013d004fc256c013f0063004fc14cc013f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b845c800ee0b8a003b832d800ee0126003b849f800ee019a003b8067800ee01a2003b801d801ae0ae2006b8020801ae00f60942801dc1bb400770715001dc1c4c00770059001dc019c007709e9001dc13c400770589001dc00ec07e10059836f801660a86005983768016609ea0059803a801660b120059836480166121200598511801660da2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3b800e800ee0056003b82a1800ee109e003b8422800ee0006003b8420800ee024a003b8421800ee0a06003b828e800ee000a003b84ee800ee0bd6003b824e800ee079e) (ReplayFast.packedGroup 0 0xee002a))))))
def a14 : List (Nat × Nat) := [(8,0x79833817c0bb05802b413c02c), (10,0x3cc19c0be05d82c415a09e048017808200e), (21,0x1e60ef06703041620ad), (29,0x3cc19c0be05d82c415c0ad04f02400bc00e), (44,0x79830017c0bb05b82c415a099048010004201f), (81,0xc005b82b813c05e02080f807803701780a803e011), (96,0x12e05701b808203e01780a802200e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8430012c0044004b05030012c149c004b07150012c1c4c004b07110012c0ec4004b03b30012c0ebc004b03f10012c13c4004b00150012c13d4004b00810012c0214004b007d0012c01dc004b053d0012c177c004b056d0012c1614004b06df0012c1b24004b009d0012c2964004b03510012c2424004b035d0012c12cc004b08f70012c117c06750015832c800560e2a001583888005602660015809e800560f060015846b8005609da001582b6800560dbe03e28008c1bac002307270008c2114002309410008c0ebc133100098281800260002000982ee80026003a0009828e80026000600098002800260a4e00098427800260bb2000984208002610860009842280026142a00098375800260db600098092800260a7a000980148002600160009800480046093a00118471800460f7e001181ea8004611960011828a800460baa001182e0800460e9a0011849f800460b0a00118067827a2001300050004c000c001300010004c213c001308430004c1764001306eb0004c002c001308450004c2104001301250004c1b6c001305030004c17740013001d0004c1474001307150004c1c4c001307110004c1784001309dd0004c1fb4001303b10004c0f24001303f10004c0f8c001305c10004c13c4001304ed00044002e0bb2000b850a8002e0a7a000b827a8002e0106000b83cb8002e098605de8004c176400130a150004c14f4001301b10004c00a4001300690004c01b40013025d0004c246c001300370004c1ffc0013000b0004c28240013056d0004c178c0013022d0004c1d540013075b0004c14a40013074302ef40006003a0001800180006002200018281800060056000180048000600020015850b800560762001581e180056002a002582ff8009600520542800ac1c54002b0713000ac1bb4002b0003000ac285c002b0399000ac0fc4002b04f1000ac2134002b0845000ac2104002b0125000ac210c002b0005000ac149c002b0711000ac1964002b0663000ac0054004b04b30012c1454004b00250013c04cc004f013d0013c256c004f07570013c13b4004f03e30013c1b7c004f00910299400960dda00258382800960e1a0025827a8009601020025803e8009600ee00258299800960a6a0025836f800961006002583648009606a200258484800960da20722800ac2134002b0845000ac198c002b0841000ac1964002b0005000ac0074002b0003000ac285c002b048f000ac0494002b0843000ac1474002b0529000ac04c4002b0139000ac04f4002b013f000ac098c002b0281000ac0aac002b003b000ac0054004b00250013c0204004f007d0299400960cb20025800180096024a00258002800960a42002583c1800960eae002582ae800960b6e002582e4800960a8e002582ba800960062002580128009e004e00598005801660096005984e9801660c2a00598323801660c8a005980e08016603ee08a2800ac2134002b0845000ac198c002b0003000ac2104002b0125000ac1964002b0529000ac04c4002b02ab000ac0a04002b0263000ac04f4002b0843000ac0014002b0711000ac1c3c002b06df000ac005400b30783002cc172400b30547002cc185c00b30031002cc185400b301bb002cc05b400b30251002cc00b400b307ff002cc146400b30619002cc1134094d003182db800c60e1a003182ae800c612fa0031840f800c610ea00318411800c6105200318417800c6106a00318315800c610d6003184ca800c6144200318317800c60c2e00318294800c60cc60031832c800c60e160031825b800c609760031841f800c60c3200318345800c6125200318116800c610ae0030800ac210c002b06df000ac13d4002b0081000ac0214002b0077000ac1524002b0a59029a40006003a0001801580006109a000184228000600060001842080006024a0001800480006108600018281800060dda0001828e80006000a00018293800060e2a00018389800060e2200018000800560a2a001582598005611c6001582948005613ba001583f6800560762001581e18005607e20015827880056002a0059832c801660cc60059809880166027a0059809f8016605020059801d8016600d20059827a801660102005980428016600fa0059803b801660a9200598299801660a6a0059836f8296200770715001dc1c44007704ed001dc040c00770041001dc03fc007703e3001dc1b84007706df001dc15ec0077056b001dc24740af10015829480056109a001584228005610860015842080056000600158002800560e1600158384800560e0e00158386800560b6a001582ad800560bfe001582a1800560c06001582e28005612fa001580fe8005603620015832d80056103e001583008005610ea0015825b80056097600158411800560c0e0015830280056105200158334800560d16001581168005610f6001583aa80056106e0015812f80056050e001581598005610760015813d800561252001584ca8005604d6001580808005610ae001584b98219a001303c70004c0f4c13b90001800e80006005600018281800060dda0001828e80006000600018002800060e2a00018389800060e2200018380800060a420001838480006002a000184278000610820001842180006108a00018092800060b6a000182ad800060bfe000182a180006007600018247800060732000181d8800060786000183018000607e2000182e2800060362000182788000600d6000182b8800060dbe0001802c8000607c6000180338000606820001803680006032e0001812e800060e320001801c80006006e0001848d80006032200018270800060002000980048027e0c76009f804f80286117200a182948028604a200a18129802860d0e0918804fc1714013f0603004fc027c014305290050c12ec014302510050c08b40c09009f83ff8027e0892009f82e28027e0c06009f83848027e0e0e009f84cd8027e152a009f81168027e0902009f812a8027e0e5a009f80bc817f200d7007b0035c002c00d708070035c01b4006d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5dd0004c00740013051d0004c000c001305030004c002400230011000ac2134002b0841000ac210c002b0845000ac0494002b0659000ac198c002b0025000ac29d4002b0077000ac0134002b0133000ac0054004f013d0013c050c004f03b10013c1754004f003303e440096003a00258000800960bba002580048009600220025842680096108600258420800960a060025800180096000a002580128009e0baa002784ee8009e00660027824e8009e11c60027845c8009e0a2a002784098009e09ea002780408009e00fa0027803b8009e0a7a002782b68009e0b0a0027836f8009e0d920027804e8009e11ea002784848009e08ba0027847b80d1a004b08450012c198c004b08410012c0494004b) (ReplayFast.packedGroup 2 0x960dba0025838a800960e22002581c18009605ea002581f1800960d660334800ac1b74002b06c9000ac23d411dd001184218004609ea001180408004600fa0011803b800460a7a001182b68004614ea001182c2800460dbe0011836480046013a001184848004611ea0011822e8004611ee03468004c00040013))))
def a15 : List (Nat × Nat) := [(0,0x3cc19c0be05d82b413c02c), (4,0x3cc19c0be05d82c413c02c), (5,0x1fe0f305f02f016e0ac02000b004201f), (8,0x3880f3070837c1760ac02080b004201f), (10,0x3cc17c0bc05d82dc1520a004e826412201c), (18,0x1e60d005f02dc1600a9050024410e010)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20d001ac1e6c006b0215001ac040c00c9001582f2800560cd2001585168005610560015841880056106e0015841d80056134e00158381800560e020015837f80056038e001580df8005603a600158437800560ada001584318005606da001581478005600ae001580ed800560b0a001583bc81d4a002300090008c000400230a2d0008c20ac002308310008c20dc0023083b0008c2654002305dd0008c00740023051d0008c000c002300050008c00540023048f0008c178400230011001ac22e4006b05df001ac14a4006b01fd001ac06b4006b0035001dc14ac0077084d001dc289c00770a15001dc230c007704b9001dc14f4007705e3001dc1794007700f9001dc198400770a19001dc1ffc00770a53001dc073c00770287045f400d60bbe00358042800d6117200358294800d60bc200358516800d6105600358418800d6106e0035841d800d6134e00358388800d60e1e00358381800d60e020035837f800d6108200358421800d6108a00358092800d60cb2003583bb800d60cc600358097800d6043200358131800d60e62003583a9800d60a2200358289800d60ce60035801a800ee0bca003b826a800ee03b6003b8291800ee0dc2003b8253800ee10c6003b828c800ee10de003b83aa800ee0382003b80de800ee01ea003b82b6800ee0ffe003b848681702006b0663001ac14a4006b05e1001ac1bc4006b04b5001ac1f74006b05e3001ac146c006b002d001ac0394006b0259001ac1704006b053d001ac146402c10011800080046000a0011800e80046002a00118247800460bc2001185168004610560011841880046106e0011841d80046132a00118510800460c5e001182ee800460a3a00118001800460a4e00118389800460e220011838780046007600118420800461086001184228004600b20011801a8004600520011829e8004600d6001182598004600220077803b801f6107e007d8535801f6137a073c803bc049400ef0659003bc1ddc00ef0663003bc014400ef02ab003bc0a0400ef0263003bc04f400ef0715003bc1c4400ef02e9003bc01dc00fb08d7003ec1e0c00fb056d003ec13b400fb0103003ec1b7c00fb0171003ec0f8c00fb05e3003ec0dfc00fb068b003ec170400fb022d013d401de05d200778292801de0cc60077838a801de0e2600778278801de009a00778088801de14ea007782c2801de07e2007781b8801de0fd600778505801de0bb60077814d801de0e5600778289801de01ea007780968170200d708450035c198c00d708410035c210c00d707770035c196400d701250035c28b400d7082b0035c20c400d708370035c20ec00d705290035c12dc00d704bb0035c179400d705e30035c1a2c00d7006b003bc29d400ef0585003bc024400ef0371003bc15b400ef007d003bc014400ef013d003bc0aac00ef095b003bc13c400ef0111003bc1fac00ef0a0b014f401ae108a006b8331801ae1082006b8421801ae0eee006b832c801ae024a006b84d3801ae0e06006b8380801ae0dfe006b803b801ae009a006b8028801ae0276006b809e801ae0556006b804f801ae0f06006b83c0801ae008a006b8431821ba00b30527002cc1c4c00b30711002cc016400d704b30035c12dc00d705e50035c01ac0143007d0050c01dc0143009102b6401ae0a52006b8422801ae0cc6006b8420801ae1086006b83bb801ae0cb2006b8092801ae145a006b8415801ae1062006b841b801ae1076006b84d3801ae0e06006b8380801ae0dfe006b8028801ae0276006b809c801ae027a006b8155801ae00d600a1810280286040200a184318028610de00a1804f80286012200a182b680286008200a1846b8028602220a7a804fc13cc013f004d004fc07c4013f064b002f4024610860091836f802460b0a008181b78296200d708450035c210400d701250035c210c00d70a1d0035c27a400d7056d0035c161400d706df0035c0dbc14b100598422801660cc600598420801661086005983bb801660cb200598092801660a2a005980088016600a20059809e80166143a005980328016613d2005982b68016609da005982c2801660dbe0059836480166013a005981b78016608ba034c8028c04cc00a300fb0097400ee0002003b8002800ee003a003b800a800ee091e003b82f0800ee0012003b82ee800ee0006003b8296800ee109a003b850a800ee0dd6003b8261800ee00a2003b829e800ee0f76003b84d0800ee0a2a003b8040800ee0052003b8503800ee13ae003b82b6800ee0bca003b82eb800ee143a003b8335800ee05d2003b8090800ee027a07c4800ac0024002b0001000ac1774002b001d000ac1474002b0003000ac0014002b0703000ac1c04002b05d5000ac2774002b0033000ac238c002b0493000ac22ac002b0015001dc266410990015828a800560baa00158091800560e22001583878005610820015842180056108a0015832c800560eee00158331800560022001584098005613aa0015836e80056002a003b8378800ee14ea003b82f2800ee13d2003b809e800ee025e003b8173800ee0bc6003b823d812aa002b05d5000ac210c002b0841000ac1454002b0011000ac204c002b00e3000ac14f4002b0441000ac2754002b06dd000ac2114002b0663000ac1ddc002b0659000ac048c002b0a2d000ac20ac002b0831000ac20dc002b083b000ac2654002b0a21000ac18bc002b0015001dc13cc007709e9001dc04f40077012f001dc00c40077002b001dc118400770465001dc22c4007705e3001dc0b9c007707b7041f400c60e2a00318389800c61376003183fc80fc2005707150015c1c4c005700270015c0fc4005706c70015c1b0c066d002783608009e0d8a0336800ac1754002b0813000ac2754002b06dd000ac038c002b053d000ac048c002b0715000ac1c4c002b0711000ac1c14002b070d000ac1614002b0371000ac2354002b00150013c15b4004f0a1d0013c033c004f00250013c044c004f07230013c0f8c004f03510013c13e4004f03f10013c13f4017d) (ReplayFast.packedGroup 3 0xb82948002e108a000b80928002e1086000b80028002e0a42000b80148002e0106000b81068002e0f46000b810a8002e0436000b81428002e0c82000b802b8002e00ca000b80c78002e0206000b80228002e0086000b82848002e0f36000b813a8002e0d16000b83478002e0d06000b844f8002e0ce2000b81158002e0c06000b825c81892001300030004c0014001300010004c1774001300090005c00440017084f0005c1764001708410005c210c001708450005c2854001706eb0005c04940017077b0005c1b6c0017053d0005c002c002b08b9000ac177c002b08c3000ac1044002b0029000ac06bc002b0529000ac12e4002b01fd000ac178c002b05e5000ac197c002b068b000ac0054006b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x529001ac0494006b020d001ac0854006b0267001ac0a14006b02b1001ac0054006b0a15001ac12e4006b054b001ac153c006b068b001ac1d64006b0737001ac0444006b010303c1400560c06001582a1800560022001583aa80056017202588008c14640023022d0008c05840b89000b80018002e03fa000b84278002e1082000b832f8002e0a46) (ReplayFast.packedGroup 0 0x1ac07f4006b065f001ac22e4006b))))
def a16 : List (Nat × Nat) := [(4,0x1e60ce05f02ec13c02c), (5,0x2020f3078038019c09e03c81b80c2058028013c080011), (8,0x3cc1800be05b82bc13c09103c81c40d2040), (10,0x5c01e60f006002f816e0af04f02000f206e028010005a010), (19,0x3401600a004d8244116010), (21,0x1e60d005f02f01760b00500244116010), (24,0xf305f02f01760ae056027813808a), (26,0x3fc1e60f007002f81760b705782780f206e03081600a004f02000f0076037016808003e010), (40,0xa003000e204101f00f0070020), (64,0xe204041e60e105c027413201c), (79,0x8e01f40aa03c01d808003e01d)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57828e8015e04a60057812c8015e014a0057828c8015e02c205c48029c145c00a707310029c084c00a700790029c144c00a701e90029c162400a705fd0029c1bbc00a7031b04a9400d600ee00358301800d60c0e0035811c800d60c0a00358386800d60b6a0035843a800d6104600358414800d610f60035841b800d61076003580d6800d6134e00358388800d60e1e00358381800d60e020035837f800d60a2200358253800d60a320035812c800d604ba00358130800d605660035801d800d610c60035801a8014e10de005380f38014e0d220296801ac1444006b0571001ac13fc006b0125001ac0114006b01bd001ac1ffc006b047f001ac0c14006b05c5001ac00d400a700ed0029c193400a707830029c0434016d003b8147800ee03b6029a8005c00e4001705ff0005c00140017084f0005c210c001708470005c0ffc0017001d0005c124c001706030005c06b4001700030005c07f4001700370005c145c001709dd0005c1474001700090005c2644001708450005c2104001701250005c002c00770511001dc071c007701bf001dc074c007701cf001dc00ec0ffd0039801b800e60a2e00398002800e6109e00398421800e6108e003981ff800e6003a00398249800e613ba0039828e800e60012003984c8800e6108a00398001800e6108200398092800e6142a00398461800e60a96003982a3800e60a9a003980d6800e603fa00398005800e60a22003980e3800e6037e003980e9800e6039e0039801d81ffa006f0077001bc145c006f0005001bc213c006f0843001bc211c006f03ff001bc0074006f0493001bc14a4006f051d001bc0024006f0845001bc2104006f070d001bc00dc007305ff001cc16dc00730617001cc230c007304b9001cc21d4007300f1001cc06ec00730619001cc186c00730823001cc016c00730829001cc26540073082f001cc21ac0073062b041a400de000600378041800de000a00378427800de108600378423800de07fe0037800e800de0926003784ee800de0a520037828e800de0012003784c8800de09fe00378422800de108200378092800de0a42003780fe800de0052003780d7800de006e003983a9800e6042a00398133800e6042e0039810d800e600ca00398033800e6031e0039831f800e609da00398021800e609e200398029800e6021a0039801c8015e0b6a005783018015e01e2005781298015e04a2005784858015e0d060910801cc1c5400730713001cc1c44007306eb001cc1b6c007303f1001cc0ed407c5003780d7800de000600378014800de03fa00378041800de0a2e00378002800de109e00378421800de108e003781ff800de003a00378249800de0a520037828e800de001200378422800de108200378092800de00720037802c800de006e005784618015e0c46005783148015e0472005780788015e03da005781298015e0b260057812e8015e14b6005780328015e0082057a801bc0014006f0039001bc0164006f0003001bc213c006f0843001bc211c006f03ff001bc0074006f051d001bc14a4006f01af001bc020c006f0029001bc015c006f01fd001bc13a4006f0493001bc0024006f0845001bc2104006f0125001bc1484006f055b001bc180c006f0607001bc08e4006f00f1001bc079c006f0253001bc0974006f025b001bc0994006f0267001bc0194006f00370036c063c00db07310036c010400db00450036c058c00db05110036c228403ad0059825c80166096a0604801cc01dc007309a7001cc1c0c00730003001cc00140073084f001cc210c00730847001cc0ffc0073001d001cc147400730529001cc06bc00730083001cc00a400730057001cc218c00730517001cc124c00730009001cc1c04007306ff001cc1c3400730523001cc002c007301c7001cc06fc007301d3001cc21bc0073083b001cc20dc00730831001cc20ac00730825001cc00e400b304b9002cc16d400b3087b002cc21d400b308290411400e600d6003980d7800e60052003980fe800e601060039828b800e60a5200398422800e6108200398092800e6108e0039826a800e600b2003984f4800e600da0038803bc207c00d7081d0035c25f400d706330035c18d400d706310035c02b401150059842280166108200598092801661086005983868016613520059852d8016610d2005982b4821da007304e9001cc0064007301ed001cc00e400b300f103124015e03fa005784228015e1082005780928015e00ae0059803380166032e0059810a8016603220059833c81d4a00770529001dc269c0077070b001dc1c0c00770701001dc1c1400770709001dc1bfc00770707001dc1c340077003b002cc285400b304b9002cc14c400b30539002cc152c00b3054f002cc251c00b30239002cc1a2c00b30821002cc21dc00b30825002cc20ac00b30831002cc20dc00b3083b002cc265400b3086f002cc218c00b3028f002cc015c00b307f1002cc247c00b30223002cc087400b300ab002cc215c10cd003b84d3800ee0e06003b8380800ee0dfe003b8386800ee0b6a003b82ad800ee0a86003b800a800ee0ae2003b84be800ee060a003b812e800ee04ce003b836f800ee103e003b843a800ee1046003b8414800ee10f6003b841b800ee1076003b8437800ee10c6003b801a800ee0ea6003b83ba800ee03ba003b8276800ee0b12003b836480d2a006b0571001ac13d4006b0079001ac0d1c006b06c902c44002e0006000b80fe8002e0a46000b800e8002e000a000b83818002e0e02000b84558002e11c6000b84ee8002e1172000b82948002e109e000b84228002e1086000b84208002e0012000b84c88002e0a3a000b8005800d6006a003b827a800ee00fe003b803c800ee00760059825c801660c06005982b8801660b120059836f80166151a00598531817f200770529001dc210c007704d5001dc2854007706eb001dc1b6c0077054b001dc153c00770533001dc14d400770411001dc08e4007706c9001dc140c00770a25001dc094c00770513001dc099c0425) (ReplayFast.packedGroup 3 0xb828e8002e0012000b84c88002e108a000b84208002e0006000b84d38002e0e06000b83808002e0dfe000b83868002e006e000b801c8002e0b6a000b82ff8002e0c06000b82a18002e10ea000b80fe8002e035a000b84118002e1052000b843d8002e106e000b841d8002e00160035802c800d60c0a00358303800d60dc20035811c800d600ae00358133800d605660035801d800d610c600358029800d6006a006d80e4801b60382086e8029c014c00db07310036c01fc0ae1005780028015e109e005784218015e108e005781ff8015e00120057800e8015e09260057801c8015e0c06005780058015e00b2005783038015e0472005782ff8015e035a0057801b8015e0a86005784ee8015e0a52))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x378385800de0e0600378384800de0e0e00378143800de0566003784b7800de052e0037814f800de10ae00378147800de10c60037801a800de04460037810e8219a006b065f001ac1c04006b06ff001ac09ec006b0273001ac09b4006b067304374002e00ee000b80028002e109e000b84218002e108e000b81ff8002e003a000b82498002e0a52) (ReplayFast.packedGroup 0 0xde132a00378345800de134e))))
def a17 : List (Nat × Nat) := [(5,0x2020f306702780c2040), (26,0x1b68d5e17807c03cc10007903a01a00ba037), (27,0x6af0b883f01f00f304001f40f207103600f0076037), (29,0x17c07e02000fa06c030816c07803b), (44,0x2020ff07e83cc0f0040), (53,0x57c), (59,0x5a4)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5000bc24e4002f0977000bc13c4002f004d000bc033c002f0023000bc2a140bf90013828f8004e002a001380028004e109e001384218004e108e001381ff8004e0a4e001383888004e0e26001380058004e09660013845c8004e00120013827f8004e0e16001383838004e0e1a001380098005e0dde0017800b8007e09de001f804e8007e06de001f83648007e08aa001f82298007e08ba001f822f8007e1212001f83038007e0bfa001f81a38007e09ee001f811f8007e0d3a001f82458007e06fa001f81c78007e118a04a0800bc213c002f0845000bc0014002f0843000bc211c002f03ff000bc0024002f0015000bc0074002f048f000bc17ac002f00a9000bc000c002f05ff000bc00cc002f0527000bc1c44002f0713000bc002c002f04b3000bc1454002f051d000bc2104002f0125000bc15c4002f0041000bc005c003f00d9000fc01ec003f00c3000fc033c00c9001784278005e1082001780018005e002a001782b88005e0082001784238005e0026001783778005e09e6001782ff8005e000a001784218005e07fe0017800e8005e091e001782f58005e0066001782938005e0e22001783898005e0016001782598005e0a2a0017845c8005e00120017827f8005e108a001780928005e0e2a001783808005e0e12001782a18005e0882001781b88005e002e001f80678007e00c6001f82788007e07e2001f83f58007e1376001f84e48007e0d86001f834a8007e0d2e001f80158007e0676001f81b28007e012a001f838c8007e0936001f81eb8007e09c2001f83c780c2a002f0015000bc150c002f084f000bc2104002f0003000bc15c4002f0041000bc2114002f0005000bc210c002f0847000bc0ffc002f0009000bc17ac002f00a9000bc17fc002f0033000bc0074002f051d000bc0494002f0715000bc1c44002f0701000bc1c14002f00c3000bc02fc002f0503000bc0354002f04f9000bc1714002f03e3000bc00940689001384278004e108a001380028004e1086001384238004e07fe001380048004e002a0013800e8004e091e001382f58004e0152001380018004e0bfe001380198004e0ab6001382da8004e0a4e001383888004e0e26001380058004e09660013828a8004e0a3a001384208004e024a001382c48004e009a001380368004e0062001382b88004e00820013832e8004e00e6001384038004e0c86001385028004e1542001380378004e019e001380258004e003e0013800b8004e01860013805f8004e09c20013806a8004e012e0013844e8004a006300050018c213c006308430018c211c006303ff0018c002c006308b90018c0054006300030018c00240063001d0018c123c006305eb0018c16240063006d0018c150c006304410018c00c400b70845002dc013400b705ff002dc00cc00b7051d002dc264400b70841002dc049400b70a95002dc0dd400b70057002dc009400b5006d806c8252a00b70003002dc005400b705ff002dc001400b7084f002dc210c00b70847002dc0ffc00b7001d002dc123c00b705eb002dc00cc00b7000b002dc22e400b70543002dc110400b70375002dc0c0c00b70335002dc0ccc00b706bf01964015e00ee0057832f8015e0bd6005780548015e0e1a005782da8015e10ea005784118015e10520057843d8015e106e0057841d8015e132a005783858015e0e12005783838015e0b8a005780498015e01aa005784bb8015e12460057848b8015e0d02005783428015e04420057842b8219a006300030018c213c006308450018c0054006305890018c0134006300050018c210c006308470018c0ffc006300090018c00740063048f0018c17ac006300a90018c17fc006300330018c156c006305b50018c149c006307110018c1c4c0063000b0018c12cc006305150018c22e40063051d0018c2644006304ff0018c2104006301250018c1484006305030018c252c006300c30018c150c006300cf0018c034c006301190018c0f5c006300670018c018c006309150018c1e7c006305c50018c01cc006300fd0018c010c006300ff0018c25dc006309230018c1ca4006305710018c1a14006300170018c249c15290015800280056109e0015842180056108e001581ff8005600160015845c8005600120015827f800560a4e00158420800560e1e00158383800560e1a00158375800560db6001583a1800560e9a001583bd80056002a003183df800c607aa003180188015e0d2a005784688015e0ed20057827b80df2002b0005000ac0ffc002b001d000ac1c54002b0713000ac1c44002b0701000ac1c14002b09dd000ac1fb4002b03b1000ac0fc4002b03e3000ac1fe4002b04ed000ac1a5c0689000b803b8002e000a000b84278002e1086000b84238002e07fe000b800e8002e0a3a000b80048002e108a000b84208002e0e06000b83808002e0dfe000b83868002e0a52000b82498002e00160015800a8015e142a0057825c8015e097a005782618015e0c420057830a8015e0b720057830e8015e0a920057830f8015e10ea005780298015e1046005784388015e1052005784b48015e105e00578315820d2002b0077000ac002c002b0005000ac213c002b0843000ac211c002b03ff000ac0074002b0493000ac2774002b0529000ac1474002b0009000ac2644002b097f000ac2114002b0841000ac000c002b0705000ac1c34002b05b5000ac17fc002b0601000ac180c002b0875000ac12dc002b04bb000ac208c002b0607000ac1814002b0829000ac1a2c002b0239000ac197c002b087b000ac20dc002b083b000ac2654002b0037000ac014c002b0543000ac005400af0011002bc143c00af01a5002bc06a400af07e9002bc17f400af07ff002bc140c00af00ed002bc171400af06dd002bc0dfc00af0307002bc1f6400af076d002bc1b5c00af06cf002bc162400af076f002bc202400af004d002bc0cd400af0339002bc23bc00af04f5002bc241c00af064302b84014e0362005380788016a00730709001cc1c1c00730223001cc087410cd) (ReplayFast.packedGroup 3 0x607000fc08e4003f02e5000fc00dc0fd10017803b8005e0c0a001783018005e0e1a001782da8005e10ea001784118005e10520017843d8005e106e0017841d8005e09fe001784de8005e0bfa001784c58005e0476001780d28005e0c0e0017812a8005e05ca00368009c0054002705ff0009c00140027084f0009c210c002708470009c0ffc002705270009c1c44002707130009c002c002704b30009c1454002708b90009c00740027051d0009c0024002709910009c2114002700030009c2104002701250009c123c002705eb0009c00cc002700a90009c004c002f06d3000bc1b74002f06e1000bc1b7c002f05c5000bc1814002f0571000bc1934002f0093000bc0354002f0057000bc0104002f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f84118007e1052001f843d8007e106e001f841d8007e09f6001f84cd8007e0c0a001f81168007e05ca001f801b81fa2002f0077000bc180c002f070d000bc16d4002f0875000bc208c002f0829000bc21ec002f0837000bc20ec002f070f000bc1b4c002f06dd000bc1b84002f05c5000bc1814002f00ed000bc08b4002f0017000fc244c003f) (ReplayFast.packedGroup 0 0x1f803b8007e0c0e001f83018007e0e1a001f82da8007e10ea))))
def a18 : List (Nat × Nat) := [(5,0x101079833813c040), (9,0xf3078833813c040), (10,0xf3067030413c040), (11,0x4001fe0f307803001760b905b81b809e04001e00ec06e02d), (15,0x2000fc07983c01800b8036013c08003c01d80dc060029), (28,0xe5c70307981e40e2069), (41,0x38183f01f00f307802ec10007d03c81c40dc04f01d80dc05a011), (54,0xe202b813802f016807c03a011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a3000bc17ac002f0019000bc04ac002f000b000bc150c002f0329000bc1814002f06e9000bc19b4002f04ff000bc1c54002f0711000bc1c04002f0705000bc2604002f037f000bc2114002f03e3000bc0f04002f028b000bc13b4002f04fd000bc0f94002f039d000bc23bc002f09ab000bc0d14002f0437000bc1ab4002f0025000bc1f64002f0339000bc0dc4002f04f7000bc1394002f0589000bc02d4002f004d000bc045c0f3d0015850a80056002a001782a58005e01b2001780758005e0be6001782e68005e07ea0017837181d3a002b0a15000ac036c002b00f1000ac03b4002b053f000ac14ec002b03f5000ac1b8c0e9d0011803b800460a4600118386800460c12001182d1800460b6a00118301800460c0e001181698004610ea0011806d8004601e20011805c8004601da00118345800460cda00118411800460bd6001182a1800460b8a001184148004610f60011841b800461076001184ca80046002a0011800c800460cbe0011813480046002e0011842480046108600118422800460022001f81458007e04f6001f815a80a7a00330715000cc1c44003305f9000cc1b740033037f01f04005e0482001781048005e0d16001781698005e0a46001783858005e02560017832f8005e04d20017815b8005e059e001781688005e04f60017814f8005e0072001781448215a002b0077000ac1c34002b05b5000ac21d4002b0823000ac20a4002b087b000ac20dc002b083b000ac2654002b0607000ac1a2c002b0609000ac0b4c002b0523000ac1c2c002b0507000ac0ff4002b0843000ac17e4002b0849000ac197c002b0269000ac0824002b0241000ac0adc002b02cf000ac0b44002b027b000ac0a7c002b0039000ac0a2410ad001382938004e0f9e001381fb8004e0802001383018004e01b605ea8005c213c001700050005c2104001708430005c2114001708470005c0ffc001700090005c0074001704ff0005c26440017051d0005c002c002708b90009c0054002705ff0009c004c002f0603000bc005c00330019000fc2a54003f0021000fc008c003f00f1000fc03b4003f001f02e2400860e1e0021837880086131600218489826f2003f000b000fc213c003f0843000fc0014003f0847000fc0ffc003f08b9000fc0064003f0171000fc2104003f0845000fc0024003f0991000fc0074003f051d000fc0054003f05ff000fc004c003f0017000fc2774003f0543000fc0c0c003f0375000fc0f2c003f0161000fc1f64003f07e5000fc1b5c003f043f000fc00ac11dd0019800280066109e001984208006610860019842280066108e001981ff800660012001984c880066003a0019828e8006600160019800a800660bfe0019800980066002e001983018006613ba00198293800660e22001983898006609660019828a80066000600198092800660ae200198020800660cba0019800f800660dae00198377800660de2001982c480066009a00198039800660c860019850280066100e0019800c80086004200318037800c60a86003182fe800c60096003180188014e09c2005380768014e0fb205c4800fc213c003f0841000fc000c003f0015000fc15c4003f0041000fc0014003f0843000fc2114003f0847000fc0ffc003f0009000fc2644003f001d000fc1474003f000b000fc17fc003f0013000fc005c003f0603000fc2774003f0527000fc1c44003f0713000fc12cc003f0515000fc22e4003f04ff000fc0494003f0715000fc1c3c003f0701000fc1c14003f0053000fc26f4003f05fd000fc262c003f023b000fc016c003f001f0031c008c00c705c50031c181400c7037f0031c0b5c00c7075d0031c0f8c00c705110031c118c00c704650031c1ffc00c703450031c009400c7000d0544400960a86002581e58009200b7084f002dc210400b70003002dc005400b70571002dc010400b70005002dc210c00b70845002dc211c00b703ff002dc002400b70991002dc007400b7051d002dc002c00b705ff002dc004c00b70017002dc180c00b709dd002dc149c00b70711002dc1c4c00b704b3002dc22e400b704ff002dc1c5400b70701002dc1c1400b70503002dc03c400b700ed002dc150c00b705c5002dc058400b7037f002dc0f8c00b70345002dc1acc00b706ad002dc015c00b70463002dc10fc00b702d703f24015e0d2e005783498015e004a0057819c8015e06e20057827280c8a00a7084f0029c210400a700030029c005400a705710029c010400a700050029c210c00a708450029c211c00a703ff0029c002400a709910029c007400a7051d0029c002c00a705ff0029c004c00a700170029c180c00a709dd0029c149c00a707110029c1c4c00a704b30029c145400a708b90029c1c5400a7070f0029c1c0400a707050029c244c00a700310029c140c00a700f10029c03b400a705430029c171400a7043b0029c0dfc00a703e30029c0d1400a706b30029c1ab400a7076d0029c0ce400a705890029c1394140900318009800c60e0e00318385800c6000a00318427800c6108600318423800c607fe00318004800c609fe0031800a800c60c0600318303800c6047200318246800c60a1a00318420800c60006003182b8800c6008200318422800c613220031800e800c60a3a00318005800c60bfe0031800b800c613ba00318293800c60e2200318389800c609660031845c800c60e2a00318387800c60e0600318380800c60e0a0031800f800c60b8a003181bf800c607c6003181a2800c60d260031834b800c6115200318011800c60c0a0031816b800c60eba00318231800c608ba003185288109a004700770011c00140047084f0011c210c004708470011c0ffc004700090011c0054004700130011c180c004706070011c08e40047001d0011c27740047070d0011c16d4004708750011c208c004708290011c21ec004708370011c20ec004709950011c17fc0047051d0011c2644004708450011c2104004705230011c0b94004700370011c014c004707e90011c00440a85) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5b5000bc156c002f0603000bc181c002f0011000bc036c002f00f1000bc02e4002f00ed000bc0b54002f0605000bc17ac002f05c5000bc1ba4002f04ab000bc1d74002f0519000bc1ffc002f0017000fc141c003f03fd000fc210c003f05f9000fc14ac003f052d000fc2124003f0151000fc053c003f0209000fc0904003f01a9000fc26d4003f02cd012c4005e0e22001783878005e0c0a001783748005e0eba001783ff8005e09560017828c8005e0bd6001783018005e0c120017816a8005e0ab6001782da8005e0b46001782908005e0032001780958005e002e001f84218007e0a56001f82968007e1092001f80a88007e029e001f81048007e0482001f80d48007e136a001f816680962002f) (ReplayFast.packedGroup 2 0x7e0c06001f82ad8007e0b6a001f83048007e0a42001f82838007e07fa001f84218007e0bf2001f82958007e0a5a001f84248007e02a2001f80a78007e0412001f81208007e0352001f84da8007e059a0258800bc140c002f000b000bc1c44002f070f000bc1484002f0013000bc0054002f0609000bc168c002f))))
def a19 : List (Nat × Nat) := [(5,0x79833813c040), (8,0x3f81f80f3078030017609e03c810006202d), (9,0x10007f83cc1e00cf05d810006202d), (10,0x8003cc1e00c105d810006202d), (11,0x10007e03cc1e00bb04f010006202d), (12,0x3cc1800be05782a4080036), (15,0x1fc0f3078030017e0bb05782000fa06c034012408001f), (16,0x4001fe0fd07983c01760ac), (18,0x3cc1a00c005f02dc15e0a9050021c080010), (43,0x1e60e1068033017c0b705802b0152091047022010e010)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23832182012003f052d000fc1494003f0435000fc2714003f07ff000fc1c5c0bf9001780058005e0a86001782f58005e0652001783018005e0b46001783788005e09fe0017838a8005e0e220017800b8007e1086001f84228007e0dba001f81bf8007e02c2001f80088007e07c6001f81e08007e0a32001f828e8007e09fa001f81ce8007e11de001f82b88007e0226001f817a8007e003e0023819e8008e06720023827a8008e0a1e0023821a8008e086e002383ff8008e0c02002380e88008e03fe0023816f8008e041a0023813380962003f0543000fc1b74003f02f5000fc1f64003f04f7000fc1a4c003f08ef000fc15c4003f0665000fc0ca4003f0603000fc13fc003f04e5000fc02d4003f00bb000fc0984003f001f0011c26f4004703230011c262c004703250011c14a4004700250011c143c04b1001f82728007e0a86001f83828007e0e1a001f82198007e0ec2001f818d8007e09ea001f82c48007e009a001f832181cfa002f0329000bc1bc4002f0705000bc1c34002f052b000bc14b4002f08ad000bc2504002f07b9000bc1fd4002f039d000bc005c003f0993000fc1c8c003f02f5000fc0ce4003f0355019a4005e0de2001782928005e05fa001783528005e082e0017819e8005e06ae09b88009c140c002707130009c1c44002707050009c1c34002705270009c004c002f04b9000bc180c002f00db000bc03c4002f00ed000bc17ac002f0543000bc1714002f0329000bc1244002f0401000bc1e64002f03bd000bc12c4002f0381000bc0dfc002f039d000bc210c002f0723000bc14b4002f0849000bc0bf4002f06a5000bc10a40671000d8281800360016000d8389800360e22000d8382800360e1a000d80068005e0a4e0017800b8007e0c06001f806d8007e01e2001f80768007e0bd6001f82a18007e0b8a001f81948007e0922001f82008007e0f32001f81de8007e0962001f81c08007e06fe001f81ce8007e1086001f83918007e0a5a001f84248007e05fa001f83528007e08520338800bc0034002f0527000bc005c003f0529000fc13fc003f0503000fc002c003f070b000fc1c1c003f0a15000fc1bac003f04bd000fc0fdc003f04c3000fc007c004700db0011c03c4004700b90011c03b40047054f0011c14fc0047054d0011c15240047048d0011c14ec0047066d0011c12440047068b0011c1b8c004709bf0011c1044004700110011c1454004704f50011c210c004707d50011c240c00470a270011c212c004705450011c1ee40047042d0011c10a4004703570011c0d540849001f81fb8007e0dd6001f850a8007e0a4e001f82818007e0016001f83828007e0e1a001f82a58007e01b2001f80758007e0be6001f82e68007e0922001f83718007e137e001f80088007e1086001f85138007e1096001f85018007e11aa001f82188007e073a001f83cc8007e070207228008c1c54002307110008c0dfc002303e30008c0efc002307b50008c0e740023032b0008c23bc0225000d800b800360a52000d8281800360016000d838a800360e22000d8380800360e0a000d8386800360022000d850a800360dd6000d800f800360c4e000d82d5800360a96000d83128003601b2000d8075800360be6000d82e68003607ea000d8371800361166000d83a4800360822000d8095800360c3a000d826e8003609ea000d80ff800360046000d842180036108a000d81bf800361346000d81f1800360b22000d82768003611aa000d81b6800360eca000d82bc80036068a000d83cc800360cba000d8356800360a3a000d81c9800360fa2000d823f80036057e000d83ff80036001a003180e88011a004704f50011c0fd4004706e30011c1d240047061d0011c28540047054b0011c16ac004706eb0011c240c00470a270011c212c004707b90011c0db4004700290011c06bc004704f10011c15e4004707a30011c1444004701d10011c28440047047f03ff4007e0022001f83758007e142a001f800b8007e0a52001f827f8007e0a06001f80058007e0e16001f83828007e0e0e001f83868007e01b6001f80788007e0172001f80768007e0aa2001f829b8007e0a9e001f829f8007e091a001f829d8007e0cda001f81fa8007e0dc6001f83a48007e0822001f82a48007e09ba001f827a8007e03fe001f800f8008e1086002382a08008e0a56002384818008e144e002384258008e1406002380958008e0f720023846a8008e06da002380d68008e09fa002381ce8008e09e2002381a98008e06ae002381aa8008e0eca002382998008e0e46002384038008e1212002381c08008e017a0023810a8008e09ee002383cc8008e016a002383a98008e0856002382178008e02f60023821281512003f0a15000fc1544003f0537000fc07fc003f04f5000fc14ec003f06e3000fc1c54003f0711000fc1c04003f0705000fc1c34003f037f000fc0f8c003f03e1000fc13b4003f012b000fc261c003f0845000fc268c003f0535000fc2354003f036d000fc1d94003f0345000fc1e64003f06ad000fc1474003f0393000fc1f44003f0519000fc11fc003f02cd000fc1ffc003f01b9012c40046002e001182948004609fe001182818004600160011838a800460e2200118387800460e0200118382800460a4200118304800460b46001182da800460ab6001183018004609b200118303800460022001f826d8007e01b6001f80788007e0172001f80768007e0cda001f82278007e0bd6001f82a18007e0b8a001f81948007e086e001f83748007e094e001f828c8007e08fe001f83ff8007e003e0023800c8008e025600238011800c6108600318422800c606fe00318145800c607c6003181e0800c609da0031827e800c607ca003181ce800c611de003181a2800c60d5a0031802b800c60fb20031819c800c60eda0031827b800c609ca003182c4800c6016a00318026800c6022e079e8011c04ac0047052b0011c14b4004708490011c05440047014f0011c0824004702410011c06a4004709b50011c0b3404b1) (ReplayFast.packedGroup 3 0x1f82a08007e144e001f84258007e06da001f80d68007e15160532800bc002c002f000d000bc004c002f06f1000bc140c002f0705000bc1c34002f0609000bc168c002f0603000bc036c002f00f1000bc02e4002f00ed000bc17ac002f0543000bc1714002f0329000bc005c003f0507000fc0ff4003f0843000fc17e4003f052d000fc22b4003f0849000fc1ee4003f0209000fc007c004700230012c26cc004b06a50012c1fe4004b07230012c0c94004b02f5019a4008e09e2002382a18008e0e0a002383868008e06720023817e8008e05ea002381838008e0e46002383ff8008e06a2002382c48008e066e002382d18008e09ea002381868008e0ae2002380208008e0cba002384038008e00de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x711000fc1544003f0537000fc152c003f054d000fc1524003f00db000fc03b4003f01ff000fc14fc003f053b000fc0fd4003f06e3000fc1044003f04f5000fc007c0047037f0011c0044004703e10011c14740047032f0011c04ac004702690011c1d04004702b70011c0e74004708ef0011c26940a65001f850a8007e0a6e001f80ff8007e1086) (ReplayFast.packedGroup 1 0x3f0017000fc0034003f0015000fc1334003f0529000fc131c003f0a15000fc002c003f0013000fc1bc4003f0503000fc1c54003f))))
def a20 : List (Nat × Nat) := [(6,0x7e03cc1e00bb04f010006202d), (8,0xf3077033c17c0bc05d82e016e0b005782a413c02e), (9,0xff07e83cc1e00cf05d810006202d), (11,0x7983c01800bb04f010006202d), (15,0x7983c017609e02000c405a010)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4890014c29740b8d0023838a8008e0e26002382cd8008e0b3a002382cc8008e0732002383668008e011a03f08009c1bac0027000d0009c210c002700130011c16ac0047059b0011c039c0047059d0011c0fd40047039905014004e00ee001384218004e1096001382968004e0dd6001380068004e0a06001383818004e0e020013837f8004e0e1a001380098008e0a0e002381fb8008e07ea0023800b8008e0dc60023800f8008e0d9a002384848008e09d6002383538008e00a600238011800a60c4e002982dd800a60bf6002982f9800a604120029843a800a6049a00298411800a6105200298417800a6106a00298315800a600620029842f800a600ae0029802a800a60052004580388011600de00458085801160586004580228013e00be004f83648013e009e006184308018610da0061813880186056e00618399801860a520061814a801860816006183128018606ee09ac802fc17ec00bf0579002fc197400bf004b002fc201400bf04e1002fc1ffc00bf07ab002fc11fc00bf04f9002fc188c00bf026900824013e0b22004f80278017e0086005f83078017e1496005f83378017e03c6005e8022c0154008b00570022c13ac008b07030022c1c04008b00410022c011400c305790030c21b400c306c90030c218400c305910030c013c00c300430030c183c00c30a4b0030c19bc00c301e3002f4010e0036004380f080182005300770014c015c0053070d0014c16ec005308750014c208c005308290014c20bc005308350014c18ac005306ff0014c210c005300310014c217c0053084b0014c0824005305fb0014c00a4008707030021c1c04008700430031c019400c708610031c011410d90055803a8015600f6005582c8801560d9205788021c1584008707050021c1c34008705bb0021c015c008709950021c20ec008708370021c20c40087082b0021c2094008708770021c20840087085b0021c210c0087084b0021c0824008705f30021c17ec008706e30021c1b34008700530021c00a40087052d0021c14ac008700630021c1ffc008707e50021c054c008700790021c2414008700650021c0154008700430045401e609ea00798041801e60fe6007982698187200c700770031c158400c707050031c1c3400c705bb0031c015c00c709950031c20ec00c708370031c20c400c7082b0031c209400c708770031c208400c7085b0031c21d400c708230031c20a400c7082f0031c20d400c700530031c210c00c7052d0031c14ac00c707090031c1dc400c7041b0031c0c4400c7085d0031c1eac00c701590031c13e400c703870031c1ae400c704df0031c022c00c700550031c019c00c704f50031c01ec00c7034902bc4016e0a5a005b82958016e02a2005b80ab8016e0ffe005b83b88183a00af070b002bc1c2400af062d002bc283c00af067d002bc19fc00af08590432400c60a5a00318295800c6029e003180aa800c60ffe003183b88183a004700770011c140c004706e30011c014c004708430011c14b4004706eb0011c2424004706a70011c13ac004700290011c1c34004700e70011c17dc004705b30011c17a4004700470011c0824004708750011c008c006308230018c1b240063087f0018c161c006308310018c01d4006308370018c00c400af0a39041d4014e09f6005383848014e0e1a005381ca8014e07220053827c8014e0d5e03868023c14b4008f052b0023c053c008f01550023c1ffc008f077102f6400c600ee00318386800c60b660031843a800c610460031843f800c610620031841b800c61076003184ca800c6144200318317800c60bee00318120800c60dfe00318383800c6042a00318161800c6004a00318428800c613da0031823f800c60be20031837e800c605be003183fb800c611e6083e8012c0b6c004b0269015b4008e00ee002383868008e0b660023843a8008e10460023843f8008e10620023841b8008e1076002384ca8008e1442002383178008e0bd20023827d8008e0ade002380208008e0cba0023803d8008e00ca002380378008e0216002384028008e0096002383ff8008e09c2002381c88008e0f560023823f8008e09f2002384288008e04d20104800fc1784003f00e702ea4004e1086001384258004e1206001383758004e001a001382818004e00160013838a8004e0e26001383828004e0e1a001385138004e1406001381f78004e06a20013800f8004e0732001382f08004e0bae001380098008e0bce0023807b8008e0922002382e08008e137e002383718008e08620023846a8008e0f32002381c081c8a00270a270009c007c0027012b00094007e0e26001f84818007e0e2a001f83758007e07de001f84258007e0a06001f84cc8007e002a0017800b8007e01be001f807b817ca002f05cd000bc039c0b8500158371800560d9a001582088005606a609088009c212c002702090009c149c002707130009c240c002707150009c1bac002703ef0009c13c400270a030009c289c002700290009c14ac0027000d0009c140c002709a70009c1c0c002707010009c1bfc002703990009c28b4002705e10009c20ac002701b10009c03dc002702410009c20c4002705c10009c20dc002706e30009c1d240027083b0009c1044002707950009c177c002704f50009c0db4002707a30009c019c0027056d0009c19d4002701c10009c0854002702c30009c21bc002707530009c0ae40027067b0431400360a06000d800580036001a001383788004e00260015800b80056002a001f82638007e0a52001f82668007e003e002380788008e01b2002380758008e0c4e002382d58008e0c460023830e8008e0be6002382e68008e03fe002380418008e07ea002383718008e1166002382088008e00460025842180096144e002584258009606da002580d780096151605788011c189c004706e30011c17cc004703f50011c22cc004702690011c16ac0047012b0011c07fc004700110011c14740047032f0011c0adc004707410011c0e74004708ef0011c26940af1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4582f3801160e8200458422801161076004580ff80116073a004584ca8011611de00458510801160ada00458089801160c5e00458545801160d5a004582f180116132e004584738011608fe004584a2801160ffe004581658011603a207308014c1bac005303f30014c1b6c005300230014c1c54005307130014c1c140053070d0014c0e6400530a030014c2504005303f10014c21040053008d0014c021c005306d10014c28ac005305cb0014c1d940053082b0014c1e94005303c10014c20c4005304910014c0e14005308370014c174c005307230014c20ec005301ff0014c0d44005306c10014c2654005305830014c0ea400530a210014c268c0053062f0014c265c005305d10014c197c0053) (ReplayFast.packedGroup 2 0x4707150011c1c44004703830011c0f8c004706ad01cb400460dd6001181f9800460db600118011800460e2a0011838880046005200118516800460bbe001182e0800461056001181bf80046002200458518801161062004581f1801160a3a0045824880116065e004584c380116106e))))
def a21 : List (Nat × Nat) := [(6,0x3cc1e00bb04f010006202d), (8,0x101079838019e0c105d82dc1600af04f02000e205001700b0050020), (9,0xf307803041760b604f0100062011), (10,0x1e60c105f02f01600ad0548274136040), (11,0x1e60f005702a0062011), (15,0x3cc1e00ae05600c4058011), (17,0xf305f02e016e0b0054829010e028), (18,0x17e07f01fc0f2071037017807c037), (24,0x1c507983c00e0055), (33,0x11c04e016c09a02000e8068028011), (35,0x1c507982b80aa02e), (41,0x7983a01700b605802b81520a4), (43,0x38183cc1e0070), (45,0x1c507983c00e0065)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ff0014c1c1c0053070d0014c0c74005303170014c0c64005305fd0014c1bf4005309b10014c23e4005307230014c264c005305890014c1fe4005307f50014c1c5c005303070014c1064005304f50014c137c005306430014c1ee4005303ed0014c141c005307510014c17ac005304fd0014c13e40053038d0014c0324005300330014c107c005300bf0014c1444005300cd00244006e0a06001b82ec8006e0d9a001b82a18006e002a001b83768006e0e0a001b837f8006e1212001b82758006e003600298014800fe062e003f818c80cfa0053000b0014c140c005305d90014c150c005306cd0014c0054005306ed0014c24240053001b0014c007c0053052d0014c2104005305a30014c2114005301250014c15c4005300410014c210c005304fb0014c1c54005307110014c1c04005307050014c1c34005303ad0014c13f4005303e90014c0e64005300230014c17ac005307230014c0d14005300c90014c0bf4005306cb0014c0f8c005305890014c13e4005300730014c013400530029001fc139c007f00bf001fc033c00d10029819e800a606720029821b80de2003f0705000fc1c34003f06a7000fc23a4003f0993000fc23e4003f0723000fc0c64003f02f5019c4006e00ee001b83768006e0d9a001b84848006e0a86001b83868006e0b6a001b843a8006e1046001b84148006e10f6001b841b8006e1076001b82d18006e0a06001b80058006e134e001b838a8006e0e26001b83828006e0606001b846d8006e0d92001b84aa8006e11f2001b83918006e0b12001b83fc8006e09f2001b81c18006e0702001b84218006e0bf2001b82f58006e0a56001b82968006e115a001b84248006e0252001b80648006e1326001b81f68006e0066001b819c8006e066a001b827e8006e063a001b827a8006e06ea001b805f8006e0bfa001b83008006e019e001b80aa8006e03fa001b84c68019a002b06ed000ac0c4c002b039b01d64004e09d6001383828004e0dfe0013817e8004e0606033e8008c0034002305030008c269c002307150008c1c4c002307050008c1bfc0023070d0008c2854002306eb0008c0044002705370009c14f4002705310009c14e40027054b0009c251c002708210009c21dc002708250009c20ac002708310009c20dc0027083b0009c265400270a210009c18bc00270013000ac210c002b0541000ac14ac002b052d000ac240c002b084b000ac28dc002b053f000ac00cc002b0243000ac04a4002b00e1000ac14ec002b06e3000ac1b34002b0909000ac014c002b04eb000ac1a9c002b0519000ac0054003703f7000dc154400370209000dc006c003f03ed000fc13f4003f039b000fc1c8c003f001f0014c14d40053033f0014c0be4005307ab0014c13e4005300bf0014c033c005302c70014c0094005308510014c11fc005309ed0014c1ffc00530aa30014c053c0053098d04824007e142a001f829b8007e0aa2001f81048007e09d6001f829e8007e0d9a001f83718007e0a7e001f80948007e0a96001f81218007e0066001f83868007e0a72001f82988007e0e0a001f84a38007e1042001f843b8007e104a001f84158007e1062001f841b8007e1076001f84ca8007e1442001f83178007e0d92001f82998007e0082001f832e8007e003e002983f9800a60a5200298014800fe00fe003f82a4800fe09a6003f8266800fe10a2003f82a7800fe1312003f8134800fe0d16003f8167809ea005300650014c01bc005300cf0014c012c005300bf0014c1384005304f903d54007e142a001f829b8007e0412001f82a58007e0a7a001f827a8007e06e6001f81af8007e00ca001f82a48007e0ee6001f812e8007e05be001f80d68007e0a360258800dc0f9c011900158481800560dd60015838a800560e260015851380056002a03ee8009c1c3400270a150009c14e4002705310009c1c14002709470009c2084002708770009c20940027082b0009c20c4002708370009c20ec002709950009c28840027062f0009c14f4002705370009c1bac002705030009c002c002707150009c1c4c002703f30009c1b6c0027001f0009c1c840027040f0009c1044002707950009c14ec002705490009c13d4002700e10009c14fc00270a370009c0e64002709af0009c0fc4002708410009c02340027065b0009c1b44002707650009c1e94002703c10009c1244002703850009c1544002707230009c07fc002703510009c1b04002705350009c0ea4002709a30009c20fc002709970009c1224002705450009c06cc14b90011803b800460dd600118006800460a0600118005800460e2a00118389800460e0a00118386800460026001181f9800460db60011839080046081e00118208800460f2a0011827a800460022001b82d58006e0b76001b82f08006e00ae001b830e8006e10ea001b84ca8006e1046001b841d8006e1052001b841b8006e105e001b841a8006e003e001b800b8006e0a02001b81cc8006e149a001b85018006e07e2001b84208006e09e2001b80468006e024a001b83688006e0eca001b83d28006e0782001b828e8006e0922001b81c28006e0c4e001b83918006e03fe001b81a88006e0d82001b82c88006e0752001b83338006e1346001b83128006e0912001b82638006e10ba001b83118006e0036002980f5800a604d20029802e800a6058202b6800fc0fcc003f06eb000fc1b6c003f0411000fc13d4003f0721000fc2854003f0715000fc1c4c003f04fb000fc1b34003f0023000fc00a4003f037b000fc23bc003f039b000fc023407e100118281800460026001181f9800460dd60011836d8004608220011827a800460f2a00118207800460e420011850a80046001a00118005800460e2a001183898004601ce0011807b80046007e001180088007e002e001f800f801160d9a00458011801160052004581bd8011611de004581cd80116011a03f08014c1b6c005303f30014c1bac005307150014c1c4c005307050014c1c34005308d50014c0054005307230014c0e6c07e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x29837f800a60e0e00298386800a60eca00298391800a609be002981c0800a60782002981fe800a6108600298296800a6115a0029837e800a60f720029817d800a6011a002983a8800a60dce0029827680d0a003705d9000dc1b3400370503000dc002c00370705000dc1c3400370543000dc00540037001b0014c1b74005308430014c14b400530029001fc00cc007f08f9001fc1c8c007f0993001fc0bd4067100338296800ce0a560033820a800ce082e003383ff800ce0e2e05fc8014c1c04005307050014c1b74005306e70014c15c4005305a30014c17e4005300410014c0d0c005308430014c2124005308ad0014c14b4005305050014c1bb4005305030014c002c005307150014c1c4c0053) (ReplayFast.packedGroup 1 0x4181fe8210a007f06a1001fc00cc007f0a8f0421400a6073200298366800a60dda00298380800a60e0a))))
def a22 : List (Nat × Nat) := [(8,0x3cc1e00c105d8278080031), (9,0x1e60a904e0254122089), (10,0x2ec1600ad052024411602c), (13,0x1e60c005d82a413c07102000c4058010), (15,0x3cc19e0c505802b415209804a8244114010), (20,0xf306783301800bb05802bc15a0a904f022810802e), (25,0x1c5079830010a040), (31,0x7983001780ad054823410a040), (32,0xe202fc1760af)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1365 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 15, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1365 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<79) : outRef i%2≠0 → outRef i/2<1365 ∧ newAt (outRef i/2)=i := by
  by_cases he0_1 : i<64
  · have h := routePg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := routePg1 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<79 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<79 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<79 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<79 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<79 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<79 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<79 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<79 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<79 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<79 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<79 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<79 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<79 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<79 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<79 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<79 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<79 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<79 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<79 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<79 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<79 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 21, newAt (1344+i.val)<79 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1365) : newAt i<79 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he11_16 : i<1024
    · by_cases he11_13 : i<832
      · by_cases he11_12 : i<768
        · have h := newPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
        · have h := newPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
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
    · by_cases he16_19 : i<1216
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<6500 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 15, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<6500 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<79) : outRef i%2=0 → outRef i/2<6500 ∧ wantedMask i=rootMask (outRef i/2) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R2_H1_R2_H2_R2_H2_R2.H1 := by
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
